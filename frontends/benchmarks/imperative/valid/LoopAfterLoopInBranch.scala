import stainless.lang._

object LoopAfterLoopInBranch {
  def f(x: BigInt): BigInt = {
    def h(): BigInt = {
      var i = BigInt(0)
      if (x > 0) { while (i < x) { decreases(x - i); i += 1 } }
      if (i == 0) { while (i < x) { decreases(x - i); i += 1 } }
      i
    }
    h()
  }
}
