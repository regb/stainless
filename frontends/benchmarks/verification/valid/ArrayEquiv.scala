import stainless.lang._
import stainless.lang.StaticChecks._
import stainless.annotation._

object ArrayEquiv {
  // As a value the program computes, `equiv` compares the elements, whatever the arrays were built from
  def sameElements(a: Array[Int], b: Array[Int]): Boolean = {
    require(a.length == 2 && b.length == 2 && a(0) == b(0) && a(1) == b(1))
    a.equiv(b)
  }.ensuring(res => res)

  // A literal and an array written afterwards
  def literalAndWritten(x: Int, y: Int, b: Array[Int]): Boolean = {
    require(b.length == 2)
    val a = Array(x, y)
    b(0) = x
    b(1) = y
    a.equiv(b)
  }.ensuring(res => res)

  // In a specification, `equiv` holds of an array and its copy
  def copied(a: Array[Int]): Unit = {
    val b = a.clone()
    assert(a.equiv(b))
  }

  // It gives the lengths and the elements
  def consequences(a: Array[Int], b: Array[Int], i: Int): Unit = {
    require(a.equiv(b) && 0 <= i && i < a.length)
    assert(b.length == a.length && b(i) == a(i))
  }

  // Frames: the fields that a method or a loop does not change
  case class Engine(cells: Array[Int], dist: Array[Int]) {
    @opaque
    def step(i: Int): Unit = {
      require(0 <= i && i < dist.length)
      dist(i) = 0
    }.ensuring(_ => cells.equiv(old(this).cells))

    @opaque
    def loop(): Unit = {
      @ghost val before = snapshot(this)
      var i = 0
      (while (i < dist.length) {
        decreases(dist.length - i)
        dist(i) = 0
        i += 1
      }).invariant(0 <= i && i <= dist.length && cells.equiv(before.cells))
    }.ensuring(_ => cells.equiv(old(this).cells))
  }

  def useFrames(e: Engine, i: Int): Unit = {
    require(0 <= i && i < e.dist.length && e.cells.length > 0)
    val c = e.cells(0)
    e.step(i)
    e.loop()
    assert(e.cells.length > 0 && e.cells(0) == c)
  }
}
