import stainless.lang._

object RowTupleVarIndex {
  def f(a: Array[Array[BigInt]]): Int = {
    require(a.length > 0)

    var i = 0
    val t = (a(i), 0)
    t._1.length
  }.ensuring(_ == a(0).length)
}
