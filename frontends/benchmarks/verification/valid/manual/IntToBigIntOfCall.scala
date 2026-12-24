import stainless.lang._
import stainless.annotation._
import stainless.collection._

// `BigInt(f(x)) == e`, with `BigInt(res) == e` in the postcondition of `f`
object IntToBigIntOfCall {
  // LArray.isize: `BigInt(res) == toList().size` is in its postcondition
  @ghost def larrayIsize(a: LArray[Int]): Unit = {
    assert(BigInt(a.isize) == a.toList().size)
  }
  @ghost def larrayIsizeVal(a: LArray[Int]): Unit = {
    val n = a.isize
    assert(BigInt(n) == a.toList().size)
  }
  @ghost def larraySize(a: LArray[Int]): Unit = {
    assert(a.size == a.toList().size)
  }

  // Any function: `len` is trusted, as `isize`
  @library
  object Ext {
    @extern @pure
    def len(l: List[Int]): Int = {
      l.size.toInt
    }.ensuring(res => BigInt(res) == l.size)
  }
  def call(l: List[Int]): Unit = {
    assert(BigInt(Ext.len(l)) == l.size)
  }
  def callVal(l: List[Int]): Unit = {
    val n = Ext.len(l)
    assert(BigInt(n) == l.size)
  }
  def variable(n: Int, l: List[Int]): Unit = {
    require(BigInt(n) == l.size)
    assert(BigInt(n) == l.size)
  }

  // IArray.isize: its postcondition relates it to `list.isize`, not to `size`
  def iarrayIsize(a: IArray[Int]): Unit = {
    assert(BigInt(a.isize) == a.size)
  }
}
