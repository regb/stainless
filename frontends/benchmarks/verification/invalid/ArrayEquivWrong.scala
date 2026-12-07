import stainless.lang._

object ArrayEquivWrong {
  def differentElement(a: Array[Int], b: Array[Int]): Unit = {
    require(a.length == 2 && b.length == 2 && a(0) == b(0))
    assert(a.equiv(b))
  }

  def differentLength(a: Array[Int], b: Array[Int]): Unit = {
    require(a.length == 2 && b.length == 3)
    assert(a.equiv(b))
  }

  // Arrays with the same elements are equivalent, whatever they were built from
  def notEquiv(x: Int, y: Int, b: Array[Int]): Unit = {
    require(b.length == 2)
    val a = Array(x, y)
    b(0) = x
    b(1) = y
    assert(!a.equiv(b))
  }

  case class Engine(cells: Array[Int], dist: Array[Int]) {
    def step(i: Int): Unit = {
      require(0 <= i && i < cells.length)
      cells(i) = 0
    }.ensuring(_ => cells.equiv(old(this).cells))
  }
}
