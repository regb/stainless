/* Copyright 2009-2026 EPFL, Lausanne */

package stainless

import inox.collections.*
import org.scalatest.funsuite.AnyFunSuite

import java.nio.file.{Files, Path}

/** Verification with `--allow-unsupported`. Stainless does not support the `var` of a class that is not a parameter:
  * such classes are verified against contracts only. */
class AllowUnsupportedSuite extends AnyFunSuite {

  private def verify(files: Seq[String], options: inox.OptionValue[?]*): AbstractReport[?] = verifyWith("nativez3", files, options*)

  private def verifyWith(solver: String, files: Seq[String], options: inox.OptionValue[?]*): AbstractReport[?] = {
    val ctx = TestContext(inox.Options(Seq(
      frontend.optAllowUnsupported(true), inox.optSelectedSolvers(OrderedSet(solver))) ++ options))
    val compiler = frontend.build(ctx, files, Main.factory)
    compiler.run()
    compiler.join()
    compiler.getReport.get
  }

  private def verify(program: String): AbstractReport[?] = {
    val file = Files.createTempFile("stainless-unsupported", ".scala")
    try {
      Files.writeString(file, program.stripMargin)
      verify(Seq(file.toString))
    } finally Files.delete(file)
  }

  test("the classes that are supported are verified as usual, along with the others") {
    val stats = verify("""
      |object Supported { def increase(n: Int): Int = n + 1 }
      |class Unsupported { private var n = 0; def increase(): Unit = n += 1; def wrong(): Unit = assert(n == 0) }
      |""").stats
    assert(stats.invalid == 2) // the overflow of the first one, and the assertion of the second one
  }

  test("a class that depends on an unsupported one is verified against contracts only") {
    val stats = verify("""
      |class Unsupported { var n = 0 }
      |class User { def use(u: Unsupported): Unit = { u.n = 3; assert(u.n * 0 == 0); assert(u.n == 4) } }
      |""").stats
    assert(stats.total == 2 && stats.invalid == 1)
  }

  test("a class that is rejected after the extraction is verified against contracts only") {
    val stats = verify("""
      |case class Box(var n: Int)
      |object Rejected { def alias(a: Box): Unit = { val b = Array(a, a); val c = b; c(0) = Box(1); b(1).n = 2; assert(a.n == 3) } }
      |object Supported { def f(n: Int): Unit = { require(n > 1); assert(n > 0) } }
      |""").stats
    assert(stats.invalid == 1 && stats.valid >= 1)
  }

  test("unsupported classes are rejected without the option") {
    val file = Files.createTempFile("stainless-unsupported", ".scala")
    try {
      Files.writeString(file, "class Unsupported { var n = 0 }")
      val compiler = frontend.build(TestContext.empty, Seq(file.toString), Main.factory)
      compiler.run()
      assertThrows[extraction.ExtractionFailed](compiler.join())
    } finally Files.delete(file)
  }

  test("the valid conditions are proved, and the others are not") {
    val stats = verify(Seq("frontends/benchmarks/allow-unsupported/Contracts.scala")).stats
    // Some of the classes are supported, and verified as usual
    assert(stats.total == 66 && stats.valid == 43 && stats.invalid == 23)
  }

  test("what depends on the state is proved, except in the methods whose name starts with `bad`") {
    // The native Z3 may have been built without floating-point numbers
    val stats = verifyWith("smt-z3", Seq("frontends/benchmarks/allow-unsupported/State.scala")).stats
    assert(stats.total == 271 && stats.valid == 177 && stats.invalid == 94)
  }

  test("an unknown call may change what is shared with a closure") {
    val stats = verify("""import stainless.annotation.contracts.*
      |class Test(later: (() => Unit) => Unit) {
      |  private var unsupported = 0; def kept(): Unit = { var i = 0; later(() => println("run")); i += 1; assert(i == 1) }
      |  def shared(): Unit = { var i = 0; later(() => i = 5); later(() => ()); assert(i == 0) }
      |}""").stats
    assert(stats.valid == 1 && stats.invalid == 1)
  }

  test("a division is checked in a method that has no contract") {
    val stats = verify("class Test(use: Int => Unit) { private var unsupported = 0; def half(n: Int, by: Int): Unit = use(n % by) }").stats
    assert(stats.total == 1 && stats.invalid == 1)
  }

  test("a class nested in a class of a method is checked") {
    val stats = verify("""class Test {
      |  private var unsupported = 0; trait Shape
      |  def anonymous(): Shape = new Shape { class Inner { def f(n: Int): Unit = assert(n > 1) } }
      |  def local(): Unit = { class Outer { class Inner { def f(n: Int): Unit = assert(n > 2) } }; new Outer }
      |}""").stats
    assert(stats.total == 2 && stats.invalid == 2)
  }

  test("the implementations of the methods with the body AbstractMethodBody are required, and checked") {
    val stats = verify("""import stainless.lang.*
      |trait Window {
      |  def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
      |  def resize(width: Int): Unit = { require(width >= 0); AbstractMethodBody[Unit]() }
      |  def title: String = ""
      |}
      |class Complete extends Window { private var unsupported = 0; def f(w: Window): Unit = assert(w.width >= 0); override val width: Int = 3; override def resize(n: Int): Unit = assert(n >= 0) }
      |class Missing extends Window { private var unsupported = 0; override def width: Int = 3 }
      |trait Partial extends Window { private var unsupported = 0; override def width: Int = 3 }
      |object Mixed extends Partial { private var unsupported = 0; override def resize(n: Int): Unit = () }
      |class Local { private var unsupported = 0; def f: Window = new Window { override def resize(n: Int): Unit = () } }
      |class Wrong extends Partial { private var unsupported = 0; override def width: Int = -1; override def resize(n: Int): Unit = () }
      |""").stats
    assert(stats.invalid == 3 && stats.unknown == 0)
  }

  test("an assumption is trusted, and the elements of a constant sequence are known") {
    val stats = verify("""import stainless.lang.StaticChecks.{assert, assume}
      |class Test(read: () => Int) {
      |  private var unsupported = 0; def trusted(): Unit = { val n = read(); assume(n > 0); assert(n > 0) }
      |  def elements(): Unit = for(n <- Vector(1, 2, 3)) assert(n > 0)
      |  def others(): Unit = for(n <- Vector(0, 1, 2)) assert(n > 0)
      |}""").stats
    assert(stats.valid == 2 && stats.invalid == 1)
  }

  test("with --vacuity, contradictory contracts are found") {
    val file = Files.createTempFile("stainless-unsupported", ".scala")
    try {
      Files.writeString(file, """import stainless.annotation.contracts.*
        |class Test {
        |  private var unsupported = 0; 
        |  def never(n: Int): Unit = { require(n > 0 && n < 0); assert(n == 7) }
        |  def possible(n: Int): Unit = { require(n > 0); assert(n >= 1) }
        |}""".stripMargin)
      val stats = verify(Seq(file.toString), frontend.optVacuity(true)).stats
      assert(stats.valid == 3 && stats.invalid >= 1)
    } finally Files.delete(file)
  }
}
