import stainless.lang._

object LoopAfterBranchLoopWrong {
  // The loop on `k` comes after an `if` whose branch assigns `i` and runs a loop. The local function
  // of the `k` loop must not capture the `i` of that branch, which is not in scope after the `if`.
  def f(a: Array[Int], c: Int): Int = {
    require(0 <= c && c < 1000 && c < a.length && 0 <= a(c))
    var i = a(c)
    (while (i < c + 1) {
      decreases(c + 1 - i)
      i += 1
    }).invariant(0 <= c && c < 1000 && 0 <= i && i <= c + 1)
    if (c == 1) {
      i = a(c)
      (while (i < c + 1) {
        decreases(c + 1 - i)
        i += 1
      }).invariant(0 <= c && c < 1000 && 0 <= i && i <= c + 1)
    }
    var k = 0
    (while (k < 10) {
      decreases(10 - k)
      k += 1
    }).invariant(0 <= k && k <= 10)
    k
  }.ensuring(_ == 9)
}
