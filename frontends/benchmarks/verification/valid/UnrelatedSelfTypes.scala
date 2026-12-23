import stainless.lang._
import stainless.annotation._

// The cake pattern: the self type of a trait names other providers, which the trait does not extend
object UnrelatedSelfTypes {
  trait SystemProvider {
    @pure def time: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
  }

  trait WindowProvider {
    abstract class AbstractWindow {
      @pure def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
    }
    type Window <: AbstractWindow
    val Window: Window
  }

  trait CanvasProvider {
    this: SystemProvider =>

    // `Graphics.this` and `CanvasProvider.this` are other instances than the `this` of the classes nested in them
    trait Graphics {
      type Color
      abstract class ColorCompanion {
        @pure def gray(level: Int): Color = {
          require(0 <= level && level <= 255)
          AbstractMethodBody[Color]()
        }
      }
      val Color: ColorCompanion

      abstract class AbstractCanvas {
        def fill(width: Int, color: Color): Unit = {
          require(width >= 0)
          AbstractMethodBody[Unit]()
        }
      }
      type Canvas <: AbstractCanvas
    }
    val Graphics: Graphics

    def ticks: Int = { time / 2 }.ensuring(_ >= 0)
  }

  trait Game {
    this: CanvasProvider & WindowProvider & SystemProvider =>
    import Graphics._

    def columns: Int = { this.Window.width / 20 }.ensuring(_ >= 0)

    def frame(canvas: Canvas): Unit = canvas.fill(Window.width, Color.gray(ticks % 256))
  }
}
