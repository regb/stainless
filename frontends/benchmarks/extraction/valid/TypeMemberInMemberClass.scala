// Rejected: "Not well formed definition ... def paint(c: this.Color): Unit"
object TypeMemberInMemberClass {
  trait Canvas {
    type Color
    abstract class Brush {
      def paint(c: Color): Unit
    }
  }
}
