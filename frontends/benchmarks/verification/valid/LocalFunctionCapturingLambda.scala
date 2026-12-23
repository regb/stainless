// Valid, but reported invalid: 'refinements checks for subtyping' VC for make, with the
// counter-example v: Shape -> Circle()
object LocalFunctionCapturingLambda {
  sealed trait Shape
  case class Square() extends Shape
  case class Circle() extends Shape

  def f(): Unit = {
    val square = () => Square()
    def make(): Shape = square()
  }
}
