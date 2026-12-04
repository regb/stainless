import stainless.lang._

object RowIfBranchWriteWrong {
  def f(a: Array[Array[BigInt]], c: Boolean): Unit = {
    require(a.length > 1 && a(0).length > 0 && a(1).length > 0)

    var i = 0
    val r = if (c) a(i) else a(1)
    i = 1
    r(0) = 5
    assert(a(0)(0) == 5)
  }
}
