import stainless.lang._
import stainless.annotation._
import stainless.lang.StaticChecks._
import stainless.collection.LArray

// A frame on an LArray, stated on its ghost list: `toList()` is ghost, so the frame
// needs the `require` and `ensuring` of StaticChecks, whose arguments are ghost
object LArrayGhostListFrame {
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
