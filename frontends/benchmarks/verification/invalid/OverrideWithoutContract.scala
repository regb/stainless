import stainless.lang._
import stainless.annotation._

object OverrideWithoutContract {
  trait Sized { def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0) }

  trait Redeclared extends Sized { override def width: Int }
  case class Negative() extends Redeclared { override def width: Int = -1 }

  // The implementation is wrong, even though a subclass may be right
  trait Tall { def height: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0) }
  trait Implemented extends Tall { override def height: Int = -5 }

  // What is only ensured when the precondition holds
  trait Limited { @pure def limit(n: Int): Int = { require(n > 0); AbstractMethodBody[Int]() }.ensuring(_ <= n) }
  trait Total extends Limited { @pure override def limit(n: Int): Int }
  def wrong(t: Total, n: Int): Unit = {
    assert(t.limit(n) <= n)
  }
}
