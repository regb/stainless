import stainless.lang._
import stainless.annotation._

object UnrelatedSelfTypes {
  trait A {
    @pure def a: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
  }
  trait B {
    @pure def b: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
  }

  // No class extends both `T` and `A & B`: this must not make what follows a use of `a` or `b` unreachable
  trait T { this: A & B =>
    def notInContract: Int = { a }.ensuring(_ >= 1)

    def notUnreachable: Unit = {
      val x = a
      val y = this.b
      assert(false)
    }
  }
}
