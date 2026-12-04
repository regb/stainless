import stainless.lang._

object RowIfBranchVarIndex {
  def f(a: Array[Array[BigInt]], c: Boolean): Int = {
    require(a.length > 1)

    var i = 0
    (if (c) a(i) else a(1)).length
  }.ensuring(res => res == (if (c) a(0).length else a(1).length))
}
