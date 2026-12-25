// Takes minutes to report that `f` loops: measure inference tries every subset of the 13
// parameters
object ManyParameters {
  def f(
    b: Boolean,
    a0: BigInt, a1: BigInt, a2: BigInt, a3: BigInt, a4: BigInt, a5: BigInt,
    a6: BigInt, a7: BigInt, a8: BigInt, a9: BigInt, a10: BigInt, a11: BigInt
  ): BigInt = {
    if (b) BigInt(0)
    else f(b, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)
  }
}
