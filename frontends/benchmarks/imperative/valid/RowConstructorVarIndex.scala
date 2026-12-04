import stainless.lang._

object RowConstructorVarIndex {
  case class Box(r: Array[BigInt])

  def f(a: Array[Array[BigInt]]): Int = {
    require(a.length > 0)

    var i = 0
    Box(a(i)).r.length
  }.ensuring(_ == a(0).length)
}
