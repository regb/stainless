// Verified with --allow-unsupported by AllowUnsupportedSuite. In the classes `Bad...`, each method has an invalid condition, and nothing
// else does, except `good`.
import stainless.annotation.*
import stainless.annotation.contracts.immediate
import stainless.lang.AbstractMethodBody
import stainless.lang.StaticChecks.*

trait Screen {
  @pure def width: Int = { AbstractMethodBody[Int]() }.ensuring(r => 0 <= r && r <= 1048576)
  def draw(x: Int): Unit = { require(x >= 0); AbstractMethodBody[Unit]() }
  def time(): Long = { AbstractMethodBody[Long]() }.ensuring(_ >= 0)
  def later(f: () => Unit): Unit
  @immediate def now(f: () => Unit): Unit
}
case class P(x: Int, y: Int) { require(x >= 0) }

class Good(s: Screen) {
  var score: Int = 0
  require(score >= 0)
  def frame(): Unit = { s.draw(s.width); s.draw(score); if (score < 1000) score += 1 }
  def loop(xs: Array[Int]): Unit = {
    for (i <- 0 until xs.length) { xs(i) = i; s.draw(i) }
    var i = 0
    while (i < 10) { if (i >= 0) s.draw(i); i += 1 }
  }
  def pt(p: P): Unit = s.draw(p.x)
  def mk(o: Option[P]): Unit = o match { case Some(p) => s.draw(p.x); case None => s.draw(P(3, 4).x) }
  def up(n: Int): Int = { if (n > 5) return n; math.max(n, 5) }.ensuring(_ >= n)
}
class Bad(s: Screen) {
  var score: Int = 0
  require(score >= 0)
  def b1(): Unit = s.draw(-1)
  def b2(): Unit = score -= 1
  def b3(): Unit = assert(s.time() == s.time())
  def b4(xs: Array[Int]): Unit = xs(xs.length) = 1
  def b5(): Unit = { var i = 0; while (i < 10) i += 1; assert(i == 0) }
  def b6(): Unit = { var i = 0; s.later(() => i = -1); s.draw(i) }
  def b7(): Unit = { val o = score; s.time(); assert(score == o) }
  def b8(n: Int): Int = { if (n > 5) return n; 6 }.ensuring(_ > n)
  def b9(n: Int): P = P(n, 0)
  def b10(): Unit = { var i = 0; s.now(() => i = -1); s.draw(i) }
  def b11(): Unit = { s.time(); assert(false) }
  def b12(xs: Array[Int]): Unit = { for (i <- 0 until xs.length) assert(i > 0) }
  def b13(p: P, o: Option[Int]): Unit = { try s.time() catch { case _: Exception => () }; o.foreach(x => s.draw(x)) }
  def b14(p: P): Unit = { s.draw(p.x); s.draw(P(3, 4).x); for (i <- 0 until 3) s.draw(i); while (score > 3) score = 2; assert(false) }
}
trait Base { def f(x: Int): Unit = { require(x > 0); AbstractMethodBody[Unit]() } }
class Sub(s: Screen) extends Base { override def f(x: Int): Unit = { require(x > 1); s.draw(x) } }
trait Win extends Screen { @pure def w: Int; def d(): P }
class Good2(s: Win) {
  def a(): Unit = { if (s.w > 100) assert(s.w > 100) }
  def d(): Unit = { val p = P(s.width, 2); assert(p.x == s.width && p.y == 2) }
}
class Bad2(s: Win, g: () => Unit) {
  var n: Int = _
  require(n >= 0)
  var h: Int = 3
  def c1(): Unit = { if (s.w > 100) s.later(() => assert(s.w > 100)) }
  def c2(a: P, b: P): Unit = { if (a == b) assert(a eq b) }
  def c3(): Unit = { h = 3; g(); assert(h == 3) }
  @pure def c4(): Int = h
  def c5(l: List[Int], f: Int => Unit): Unit = { h = 3; l.foreach(f); assert(h == 3) }
  def c6(l: List[Int]): Unit = { h = 3; l.foreach(x => h = x); assert(h == 3) }
}
trait W2 extends Win { @pure override def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 10) }
class Bad3(a: W2, b: Win) {
  def good(): Unit = assert(a.width >= 10)
  def d1(): Unit = { a.width; assert(b.width >= 10) }
}
class Bad4 extends Screen { override val width = -1; override def draw(x: Int): Unit = (); override def time(): Long = -3; def later(f: () => Unit): Unit = f(); def now(f: () => Unit): Unit = f() }
