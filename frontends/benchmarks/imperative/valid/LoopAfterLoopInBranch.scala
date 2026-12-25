import stainless.lang._

// Crashes with "key not found: class stainless.extraction.innerfuns.Trees$ApplyLetRec"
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
