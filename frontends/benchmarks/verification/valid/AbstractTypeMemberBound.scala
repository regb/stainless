import stainless.lang._
import stainless.annotation._

// Calls on a value whose type is an abstract type member, through its upper bound
object AbstractTypeMemberBound {
  trait WindowProvider {
    abstract class AbstractWindow {
      @pure def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
    }

    // Each implementation of the provider picks its own type
    type Window <: AbstractWindow
    val Window: Window
  }

  trait Game extends WindowProvider {
    // Follows from the contract of `AbstractWindow.width`
    def columns: Int = { Window.width / 20 }.ensuring(_ >= 0)
  }
}
