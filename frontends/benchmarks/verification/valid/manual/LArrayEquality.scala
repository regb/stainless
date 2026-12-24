import stainless.lang._
import stainless.annotation._
import stainless.collection.LArray

// `==` on LArray, without and with `LArray.lemmaEquals`, against `toList() ==`
object LArrayEquality {
  @ghost
  def sameListNoLemma(a: LArray[Int], b: LArray[Int]): Unit = {
    require(a.toList() == b.toList())
    assert(a == b)
  }

  @ghost
  def sameListLemma(a: LArray[Int], b: LArray[Int]): Unit = {
    require(a.toList() == b.toList())
    LArray.lemmaEquals(a, b)
    assert(a == b)
  }

  // A frame on a method that does not write `a`, and a caller that uses it
  class BoxNoLemma(val a: LArray[Int], var x: BigInt) {
    @opaque
    def bump(): Unit = {
      x += 1
    }.ensuring(_ => a == old(this).a)

    def use(): Unit = {
      require(a.isize > 0 && a(0) == 1)
      bump()
      assert(a(0) == 1)
    }
  }

  class BoxLemma(val a: LArray[Int], var x: BigInt) {
    @opaque
    def bump(): Unit = {
      x += 1
      stainless.lang.ghost { LArray.lemmaEquals(a, a) }
    }.ensuring(_ => a == old(this).a)

    def use(): Unit = {
      require(a.isize > 0 && a(0) == 1)
      bump()
      assert(a(0) == 1)
    }
  }

  class BoxList(val a: LArray[Int], var x: BigInt) {
    import stainless.lang.StaticChecks._

    @opaque
    def bump(): Unit = {
      x += 1
    }.ensuring(_ => a.toList() == old(this).a.toList())

    def use(): Unit = {
      require(a.isize > 0 && a(0) == 1)
      bump()
      assert(a(0) == 1)
    }
  }
}
