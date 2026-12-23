// Rejected: "Unsupported call to width on TypeMemberReceiver.Provider.this.window"
object TypeMemberReceiver {
  abstract class Window {
    def width: Int
  }

  trait Provider {
    type W <: Window
    def window: W
    def columns: Int = window.width
  }
}
