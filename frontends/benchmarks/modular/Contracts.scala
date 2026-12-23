// Verified with --modular by ModularSuite. In the classes `Bad...`, each method has an invalid condition, and nothing
// else does, except `good`.
import stainless.annotation.*
import stainless.annotation.contracts._

trait Screen {
  @pure @ensures((r: Int) => 0 <= r && r <= 1048576) def width: Int
  @requires((x: Int) => x >= 0) def draw(x: Int): Unit
  @ensures((r: Long) => r >= 0) def time(): Long
  def later(f: () => Unit): Unit
  @immediate def now(f: () => Unit): Unit
}
case class P(x: Int, y: Int) { require(x >= 0) }

class Good(s: Screen) {
  @ensures((v: Int) => v >= 0) var score: Int = 0
  def frame(): Unit = { s.draw(s.width); s.draw(score); if (score < 1000) score += 1 }
  def loop(xs: Array[Int]): Unit = {
    for (i <- 0 until xs.length) { xs(i) = i; s.draw(i) }
    var i = 0
    while (i < 10) { if (i >= 0) s.draw(i); i += 1 }
  }
  def pt(p: P): Unit = s.draw(p.x)
  def mk(o: Option[P]): Unit = o match { case Some(p) => s.draw(p.x); case None => s.draw(P(3, 4).x) }
  @ensures((n: Int, r: Int) => r >= n) def up(n: Int): Int = { if (n > 5) return n; math.max(n, 5) }
}
class Bad(s: Screen) {
  @ensures((v: Int) => v >= 0) var score: Int = 0
  def b1(): Unit = s.draw(-1)
  def b2(): Unit = score -= 1
  def b3(): Unit = assert(s.time() == s.time())
  def b4(xs: Array[Int]): Unit = xs(xs.length) = 1
  def b5(): Unit = { var i = 0; while (i < 10) i += 1; assert(i == 0) }
  def b6(): Unit = { var i = 0; s.later(() => i = -1); s.draw(i) }
  def b7(): Unit = { val o = score; s.time(); assert(score == o) }
  @ensures((n: Int, r: Int) => r > n) def b8(n: Int): Int = { if (n > 5) return n; 6 }
  def b9(n: Int): P = P(n, 0)
  def b10(): Unit = { var i = 0; s.now(() => i = -1); s.draw(i) }
  def b11(): Unit = { s.time(); assert(false) }
  def b12(xs: Array[Int]): Unit = { for (i <- 0 until xs.length) assert(i > 0) }
  def b13(p: P, o: Option[Int]): Unit = { try s.time() catch { case _: Exception => () }; o.foreach(x => s.draw(x)) }
  def b14(p: P): Unit = { s.draw(p.x); s.draw(P(3, 4).x); for (i <- 0 until 3) s.draw(i); while (score > 3) score = 2; assert(false) }
}
trait Base { @requires((x: Int) => x > 0) def f(x: Int): Unit }
class Sub(s: Screen) extends Base { @requires((x: Int) => x > 1) override def f(x: Int): Unit = s.draw(x) }
trait Win extends Screen { @pure def w: Int; def d(): P }
class Good2(s: Win) {
  def a(): Unit = { if (s.w > 100) assert(s.w > 100) }
  def d(): Unit = { val p = P(s.width, 2); assert(p.x == s.width && p.y == 2) }
}
class Bad2(s: Win, g: () => Unit) {
  @ensures((v: Int) => v >= 0) var n: Int = _
  var h: Int = 3
  def c1(): Unit = { if (s.w > 100) s.later(() => assert(s.w > 100)) }
  def c2(a: P, b: P): Unit = { if (a == b) assert(a eq b) }
  def c3(): Unit = { h = 3; g(); assert(h == 3) }
  @pure def c4(): Int = h
  def c5(l: List[Int], f: Int => Unit): Unit = { h = 3; l.foreach(f); assert(h == 3) }
  def c6(l: List[Int]): Unit = { h = 3; l.foreach(x => h = x); assert(h == 3) }
}
trait W2 extends Win { @ensures((r: Int) => r >= 10) override def width: Int }
class Bad3(a: W2, b: Win) {
  def good(): Unit = assert(a.width >= 10)
  def d1(): Unit = { a.width; assert(b.width >= 10) }
}
class Bad4 extends Screen { val width = -1; def draw(x: Int): Unit = (); def time(): Long = -3; def later(f: () => Unit): Unit = f(); def now(f: () => Unit): Unit = f() }
