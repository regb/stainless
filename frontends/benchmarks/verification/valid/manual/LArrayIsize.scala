import stainless.lang._
import stainless.annotation._
import stainless.collection.LArray

// `BigInt(a.isize) == a.toList().size` is in the postcondition of `isize`, yet times out alone
object LArrayIsize {
  @ghost
  def isizeIsListSize(a: LArray[Int]): Unit = {
    assert(BigInt(a.isize) == a.toList().size)
  }

  // the same with `size`: immediate
  @ghost
  def sizeIsListSize(a: LArray[Int]): Unit = {
    assert(a.size == a.toList().size)
  }
}
