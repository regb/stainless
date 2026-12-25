// A type member of the enclosing class in a method of a member class
object TypeMemberInMemberClass {
  trait Canvas {
    type Color
    abstract class Brush {
      def paint(c: Color): Unit
    }
  }
}
