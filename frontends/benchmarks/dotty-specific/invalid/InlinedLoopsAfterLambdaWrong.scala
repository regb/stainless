import stainless.lang._
import stainless.collection._

object InlinedLoopsAfterLambdaWrong {
  sealed trait Shape
  case class Square(side: Int) extends Shape
  case class Circle(radius: Int) extends Shape

  inline def sides(n: Int): List[Int] = {
    var res: List[Int] = Nil()
    var i = 0
    (while (i < n) {
      decreases(n - i)
      res = Cons(i, res)
      i += 1
    }).invariant(0 <= i && (n < 0 || i <= n))
    res
  }

  // The first lambda is still checked where it is defined: the sides start at 0
  def shapes(n: Int): List[Shape] = {
    sides(n).map[Shape](c => { assert(c > 0); Square(c) }) ++ sides(n).map[Shape](c => Circle(c))
  }
}
