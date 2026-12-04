import stainless.lang._

object RowMatchBranchVarIndex {
  def f(a: Array[Array[BigInt]], k: Int): Int = {
    require(a.length > 1)

    var i = 0
    (k match {
      case 0 => a(i)
      case _ => a(1)
    }).length
  }.ensuring(res => res == (if (k == 0) a(0).length else a(1).length))
}
