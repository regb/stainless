import stainless.lang._

object RowCallArgVarIndex {
  def len(r: Array[BigInt]): Int = r.length

  def f(a: Array[Array[BigInt]]): Int = {
    require(a.length > 0)

    var i = 0
    len(a(i))
  }.ensuring(_ == a(0).length)
}
