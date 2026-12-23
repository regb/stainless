// Crashes with "key not found: class stainless.extraction.methods.Trees$This"
object TypeMemberBoundedByMemberClass {
  trait Provider {
    abstract class Window
    type W <: Window
    def window: W
  }
}
