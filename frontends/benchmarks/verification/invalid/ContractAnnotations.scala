import stainless.annotation._
import stainless.annotation.contracts._
import stainless.lang._
import stainless.collection._
object ContractAnnotations {
  trait P {
    abstract class Window {
      @pure @ensures((res: Int) => 0 <= res && res <= 1000) def width: Int
      @ensures((x: Int, res: Int) => res >= x) @requires((x: Int) => 0 <= x) @requires((x: Int) => x <= width)
      def clamp(x: Int): Int
      @requires([T] => (xs: List[T], i: BigInt) => 0 <= i && i < xs.size)
      def pick[T](xs: List[T], i: BigInt): T
    }
    val Window: Window
    @requires((a: Int, b: Int) => 0 <= a && a <= b && b <= 100)
    @ensures((a: Int, b: Int, res: Int) => a <= res && res <= b)
    def mid(a: Int, b: Int): Int = (a + b) / 2
    @ensures((res: Int) => res >= 1) def bad1: Int = 0          // invalid
  }
  trait G { this: P =>
    def ok: Int = { Window.clamp(Window.width) }.ensuring(res => res >= Window.width)
    def bad2: Int = Window.clamp(-1)                           // invalid
    def bad3: Unit = { assert(Window.width <= 999) }            // invalid
    def ok2(xs: List[Int]): Int = { require(xs.nonEmpty); Window.pick(xs, 0) }
  }
}
