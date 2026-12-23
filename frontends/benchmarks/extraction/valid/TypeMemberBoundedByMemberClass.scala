// A type member bounded by a member class of the same class
object TypeMemberBoundedByMemberClass {
  trait Provider {
    abstract class Window
    type W <: Window
    def window: W
    def isWindow: Boolean = window.isInstanceOf[Window]
  }
}
