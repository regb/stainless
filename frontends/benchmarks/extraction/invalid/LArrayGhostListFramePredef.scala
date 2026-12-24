import stainless.lang._
import stainless.annotation._
import stainless.collection.LArray

// LArrayGhostListFrame with the `require` and `ensuring` of Predef, which reject
// the ghost `toList()`
object LArrayGhostListFramePredef {
  class Box(val a: LArray[Int], var x: BigInt) {
    @opaque
    def bump(): Unit = {
      require(a.toList().size > 0)
      x += 1
    }.ensuring(_ => a.toList() == old(this).a.toList())

    def use(): Unit = {
      require(a.isize > 0 && a(0) == 1)
      bump()
      assert(a(0) == 1)
    }
  }
}
