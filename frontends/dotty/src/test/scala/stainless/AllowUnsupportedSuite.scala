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
    assert(stats.total == 68 && stats.valid == 44 && stats.invalid == 24)
  }

  test("what depends on the state is proved, except in the methods whose name starts with `bad`") {
    // The native Z3 may have been built without floating-point numbers
    val stats = verifyWith("smt-z3", Seq("frontends/benchmarks/allow-unsupported/State.scala")).stats
    assert(stats.total == 291 && stats.valid == 192 && stats.invalid == 99)
  }

  test("an unknown call may change what is shared with a closure") {
    val stats = verify("""import stainless.annotation.contracts.*
      |class Test(later: (() => Unit) => Unit) {
      |  private var unsupported = 0; def kept(): Unit = { var i = 0; later(() => println("run")); i += 1; assert(i == 1) }
      |  def shared(): Unit = { var i = 0; later(() => i = 5); later(() => ()); assert(i == 0) }
      |}""").stats
    assert(stats.valid == 1 && stats.invalid == 1)
  }

  test("the contracts of the models of a library are used, and the implementations of the stable methods are checked") {
    val stats = verify(Seq("frontends/benchmarks/allow-unsupported/Models.scala")).stats
    assert(stats.total == 49 && stats.valid == 32 && stats.invalid == 17)
  }

  test("a model may be about fields, and about the methods of an object that is its first parameter") {
    val stats = verifyWith("smt-z3", Seq("frontends/benchmarks/allow-unsupported/FieldModels.scala")).stats
    assert(stats.total == 34 && stats.valid == 21 && stats.invalid == 13)
  }

  test("the contracts of a model have to be about methods that exist") {
    def program(member: String, companion: String) = s"""import stainless.annotation.contracts.*
      |import stainless.lang.*
      |@model trait FileModel extends java.io.File { $member }
      |object FileModel { $companion }
      |class Test { private var unsupported = 0; def f(n: Int): Unit = assert(n > 0) }
      |"""
    assert(verify(program("override def length(): Long = AbstractMethodBody[Long]()", "def apply(path: String): java.io.File = AbstractMethodBody[java.io.File]()")).stats.total == 1)
    // Without `override`, a constructor and a static method that do not exist, and a body
    assertThrows[inox.FatalError](verify(program("def size(): Long = AbstractMethodBody[Long]()", "")))
    assertThrows[inox.FatalError](verify(program("", "def apply(path: Int): java.io.File = AbstractMethodBody[java.io.File]()")))
    assertThrows[inox.FatalError](verify(program("", "def open(path: String): java.io.File = AbstractMethodBody[java.io.File]()")))
    assertThrows[inox.FatalError](verify(program("override def length(): Long = 3L", "")))
    // A method and a field of the object that do not exist
    assertThrows[inox.FatalError](verify(program("", "def size(self: java.io.File): Long = AbstractMethodBody[Long]()")))
    assertThrows[inox.FatalError](verify(program("", "def size_=(self: java.io.File, value: Long): Unit = AbstractMethodBody[Unit]()")))
  }

  test("a function that is not known may keep the functions it takes, and return another array") {
    val stats = verify("""class Test(later: (() => Unit) => Unit) {
      |  private var n = 0; def run(): Unit = { n = 1; later(() => assert(n == 1)) }
      |  def other(xs: Array[Int]): Array[Int] = Array(1)
      |  def lengths(xs: Array[Int]): Unit = { assert(other(xs).length == xs.length); assert(xs.map(_ + 1).length == xs.length) }
      |}""").stats
    assert(stats.valid == 1 && stats.invalid == 2)
  }

  test("an invariant may mention a fact that never changes: a final method that is pure and extern") {
    def program(annotations: String) = s"""import stainless.annotation.*
      |import stainless.lang.*
      |import stainless.lang.StaticChecks.*
      |object Store { $annotations def wasPut(name: String, value: Int): Boolean = true }
      |trait Store { def put(name: String, value: Int): Unit = { AbstractMethodBody[Unit]() }.ensuring(_ => Store.wasPut(name, value)) }
      |class Test(store: Store) {
      |  private var best = 0
      |  require(best == 0 || Store.wasPut("best", best))
      |  def saved(n: Int): Unit = { store.put("best", n); best = n }
      |  def notSaved(n: Int): Unit = { best = n }
      |  def otherName(n: Int): Unit = { store.put("other", n); best = n }
      |  def otherValue(n: Int): Unit = { store.put("best", 7); best = n }
      |}"""
    val stats = verify(program("@pure @extern")).stats
    assert(stats.total == 9 && stats.invalid == 3)
    // It may change if it is not pure: no invariant can mention it
    val changing = verify(program("@extern")).stats
    assert(changing.total == 9 && changing.invalid == 5)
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

  test("the fields that implement a method satisfy its contract") {
    val stats = verify("""import stainless.lang.*
      |import stainless.annotation.pure
      |trait Window { private var unsupported = 0
      |  @pure def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
      |  def height: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
      |}
      |class Good(override val width: Int) extends Window { private var unsupported = 0; StaticChecks.require(width >= 0); override val height: Int = width / 2 }
      |class BadParameter(override val width: Int) extends Window { private var unsupported = 0; override val height: Int = 3 }
      |class BadValue extends Window { private var unsupported = 0; override val width: Int = -5; override lazy val height: Int = -3 }
      |case class Known(override val width: Int) extends Window { private var unsupported = 0; StaticChecks.require(width > 7); override val height: Int = 3 }
      |object Uses { private var unsupported = 0; def f(): Unit = { val w: Window = new Known(9); assert(w.width > 7) }; def bad(w: Window): Unit = assert(w.width > 7) }
      |""").stats
    assert(stats.invalid == 4 && stats.unknown == 0)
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
        |  def effects(d: java.util.Date): Unit = { val s = d.after(d) || (!d.before(d) && (d.after(d) || d.before(d))); unsupported = 1; assert(unsupported == 1) }
        |}""".stripMargin)
      val stats = verify(Seq(file.toString), frontend.optVacuity(true)).stats
      assert(stats.valid == 4 && stats.invalid >= 1)
    } finally Files.delete(file)
  }
}
