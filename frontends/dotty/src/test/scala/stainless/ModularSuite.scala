/* Copyright 2009-2026 EPFL, Lausanne */

package stainless

import inox.collections.*
import org.scalatest.funsuite.AnyFunSuite

import java.nio.file.{Files, Path}

/** Verification with `--modular`: each method on its own, against the contracts of the others. */
class ModularSuite extends AnyFunSuite {

  private def verify(files: Seq[String], options: inox.OptionValue[?]*): AbstractReport[?] = {
    val ctx = TestContext(inox.Options(Seq(
      frontend.optModular(true), inox.optSelectedSolvers(OrderedSet("nativez3"))) ++ options))
    val compiler = frontend.build(ctx, files, Main.factory)
    compiler.run()
    compiler.join()
    compiler.getReport.get
  }

  private def verify(program: String): AbstractReport[?] = {
    val file = Files.createTempFile("stainless-modular", ".scala")
    try {
      Files.writeString(file, program.stripMargin)
      verify(Seq(file.toString))
    } finally Files.delete(file)
  }

  test("the valid conditions are proved, and the others are not") {
    val stats = verify(Seq("frontends/benchmarks/modular/Contracts.scala")).stats
    assert(stats.total == 51 && stats.valid == 27 && stats.invalid == 24)
  }

  test("an unknown call may change what is shared with a closure") {
    val stats = verify("""import stainless.annotation.contracts.*
      |class Test(later: (() => Unit) => Unit) {
      |  def kept(): Unit = { var i = 0; later(() => println("run")); i += 1; assert(i == 1) }
      |  def shared(): Unit = { var i = 0; later(() => i = 5); later(() => ()); assert(i == 0) }
      |}""").stats
    assert(stats.valid == 1 && stats.invalid == 1)
  }

  test("a division is checked in a method that has no contract") {
    val stats = verify("class Test(use: Int => Unit) { def half(n: Int, by: Int): Unit = use(n % by) }").stats
    assert(stats.total == 1 && stats.invalid == 1)
  }

  test("an assumption is trusted, and the elements of a constant sequence are known") {
    val stats = verify("""import stainless.lang.StaticChecks.{assert, assume}
      |class Test(read: () => Int) {
      |  def trusted(): Unit = { val n = read(); assume(n > 0); assert(n > 0) }
      |  def elements(): Unit = for(n <- Vector(1, 2, 3)) assert(n > 0)
      |  def others(): Unit = for(n <- Vector(0, 1, 2)) assert(n > 0)
      |}""").stats
    assert(stats.valid == 2 && stats.invalid == 1)
  }

  test("with --modular-vacuity, contradictory contracts are found") {
    val file = Files.createTempFile("stainless-modular", ".scala")
    try {
      Files.writeString(file, """import stainless.annotation.contracts.*
        |class Test {
        |  @requires((n: Int) => n > 0 && n < 0) def never(n: Int): Unit = assert(n == 7)
        |  @requires((n: Int) => n > 0) def possible(n: Int): Unit = assert(n >= 1)
        |}""".stripMargin)
      val stats = verify(Seq(file.toString), frontend.optModularVacuity(true)).stats
      assert(stats.valid == 3 && stats.invalid >= 1)
    } finally Files.delete(file)
  }
}
