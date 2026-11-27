import stainless.lang._
import stainless.collection._

object InlinedLoopsAfterLambda {
  sealed trait Shape
  case class Square(side: Int) extends Shape
  case class Circle(radius: Int) extends Shape

  // Inlined twice in `shapes`: the second loop comes after the lambda `c => Square(c)`, which the
  // function of the loop then binds without checking it again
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

  def shapes(n: Int): List[Shape] = {
    sides(n).map[Shape](c => Square(c)) ++ sides(n).map[Shape](c => Circle(c))
  }
}
