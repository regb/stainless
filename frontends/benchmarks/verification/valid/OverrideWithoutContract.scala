import stainless.lang._
import stainless.annotation._

/** An override that does not repeat the contract of the method that it overrides still has to satisfy it. */
object OverrideWithoutContract {
  trait Sized { def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0) }

  // Still abstract
  trait Redeclared extends Sized { override def width: Int }
  // Without a contract
  trait Placeholder extends Sized { override def width: Int = { AbstractMethodBody[Int]() } }
  // With a body, that subclasses may override
  trait Implemented extends Sized { override def width: Int = 5 }
  // With another contract
  trait Bounded extends Sized { override def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ <= 100) }

  def redeclared(r: Redeclared): Int = { r.width }.ensuring(_ >= 0)
  def placeholder(p: Placeholder): Int = { p.width }.ensuring(_ >= 0)
  def implemented(i: Implemented): Int = { i.width }.ensuring(_ >= 0)
  def bounded(b: Bounded): Int = { b.width }.ensuring(w => 0 <= w && w <= 100)

  // The parameters and the types are those of the override
  trait Container[T] {
    @pure def take(t: T, n: Int): Int = { require(n > 0); AbstractMethodBody[Int]() }.ensuring(res => 0 <= res && res <= n)
  }
  trait Flags extends Container[Boolean] { @pure override def take(flag: Boolean, count: Int): Int }

  def taken(f: Flags): Unit = {
    assert(f.take(true, 3) <= 3)
  }

  case class Fixed() extends Placeholder { override def width: Int = 3 }
}
