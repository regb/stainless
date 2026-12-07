import stainless.lang._

object ArrayEquivNested {
  // Nested arrays are compared by their elements too
  def nested(a: Array[Array[Int]], b: Array[Array[Int]], i: Int): Unit = {
    require(a.equiv(b) && 0 <= i && i < a.length)
    assert(a(i).length == b(i).length)
    assert(a(i).equiv(b(i)))
  }
}
