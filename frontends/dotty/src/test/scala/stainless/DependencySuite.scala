/* Copyright 2009-2026 EPFL, Lausanne */

package stainless

import inox.collections.*
import org.scalatest.funsuite.AnyFunSuite

import java.nio.file.{Files, Path}

/** Verification against compiled dependencies, which may use what Stainless does not support. */
class DependencySuite extends AnyFunSuite {

  private val library = """package lib
    |import scala.collection.mutable
    |trait Clock {
    |  private val log = mutable.ListBuffer.empty[String]
    |  def now: Long
    |  def history: Seq[String] = log.synchronized { log.toList }
    |}
    |final case class Size(width: Int, height: Int) { def half: Int = width / 2 }
    |class Counter { private var n = 0; def next(): Int = { n += 1; n }; def skip(): Int = next() / 2 }
    |trait Screen { this: Clock =>
    |  type Window <: AbstractWindow
    |  abstract class AbstractWindow {
    |    def size: Size
    |    def title: Option[String] = None
    |    def find(names: Map[String, Int]): Option[Int] = names.get("window")
    |  }
    |  val Window: Window
    |}""".stripMargin

  private def compile(source: Path, out: Path): Unit = {
    val scalaLibrary = Seq(classOf[scala.Option[?]], scala.util.NotGiven.getClass)
      .map(c => Path.of(c.getProtectionDomain.getCodeSource.getLocation.toURI).toString).distinct
    val reporter = dotty.tools.dotc.Main.process(Array("-classpath", scalaLibrary.mkString(java.io.File.pathSeparator),
      "-d", out.toString, source.toString))
    assert(!reporter.hasErrors)
  }

  private def verify(game: String): Option[AbstractReport[?]] = {
    val dir = Files.createTempDirectory("stainless-dependency")
    try {
      val (source, out, user) = (dir.resolve("Lib.scala"), Files.createDirectory(dir.resolve("out")), dir.resolve("Game.scala"))
      Files.writeString(source, library)
      Files.writeString(user, game.stripMargin)
      compile(source, out)
      val ctx = TestContext(inox.Options(Seq(
        frontend.optClasspath(Some(out.toString)), inox.optSelectedSolvers(OrderedSet("princess")))))
      try {
        val compiler = frontend.build(ctx, Seq(user.toString), Main.factory)
        compiler.run()
        compiler.join()
        compiler.getReport
      } catch { case _: inox.FatalError | _: extraction.ExtractionFailed => None }
    } finally {
      val files = Files.walk(dir)
      try files.sorted(java.util.Comparator.reverseOrder[Path]()).forEach(Files.delete(_)) finally files.close()
    }
  }

  test("the supported part of a dependency is used, and the rest is opaque") {
    val report = verify("""import lib.*
      |trait Game { this: Screen & Clock =>
      |  def middle: Int = { Window.size.half }.ensuring(res => res == Window.size.width / 2)
      |  def later: Boolean = { now == now }.ensuring(res => res)
      |}""").get
    assert(report.stats.invalid == 0 && report.stats.unknown == 0 && report.stats.valid >= 2)
  }

  test("the result of an opaque definition is not used without a wrapper") {
    val direct = """import lib.*
      |object Game {
      |  def stable(c: Counter): Unit = { val a = c.next(); val b = c.next(); assert(a == b) }
      |}"""
    val indirect = """import lib.*
      |object Game {
      |  def stable(c: Counter): Unit = { val a = c.skip(); val b = c.skip(); assert(a == b) }
      |}"""
    assert(verify(direct).isEmpty)
    assert(verify(indirect).isEmpty)
  }

  test("the contract of a wrapper is used, and nothing else is known") {
    val report = verify("""import lib.*
      |import stainless.annotation.*
      |object Game {
      |  @extern @pure def next(c: Counter): Int = { c.next() }.ensuring(_ > 0)
      |  def right(c: Counter): Unit = { val n = next(c); assert(n > 0) }
      |  def wrong(c: Counter): Unit = { val n = next(c); assert(n > 1) }
      |}""").get
    assert(report.stats.invalid + report.stats.unknown == 1 && report.stats.valid >= 1)
  }
}
