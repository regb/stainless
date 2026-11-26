object NestedLoopFieldAlias {
  case class Box(var v: Int)
  case class Holder(b: Box)

  // `h.b` is the same box in every iteration of both loops.
  def f(h: Holder): Unit = {
    var i = 0
    while (i < 2) {
      var j = 0
      while (j < 2) {
        val b = h.b
        b.v = 1
        j += 1
      }
      i += 1
    }
  }
}
