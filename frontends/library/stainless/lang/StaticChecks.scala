package stainless.lang

import stainless.annotation._

object StaticChecks {

  @library
  implicit class Ensuring[A](val x: A) extends AnyVal {
    def ensuring(@ghost cond: A => Boolean): A = x

    def ensuring(@ghost cond: A => Boolean, msg: => String): A = x
  }

  @library @ignore
  implicit class WhileDecorations(val u: Unit) {
    def invariant(@ghost x: => Boolean): Unit = {
      require(x)
      u
    }

    def noReturnInvariant(@ghost x: => Boolean): Unit = {
      require(x)
      u
    }

    def inline: Unit = { }
    def opaque: Unit = { }
  }

  @library
  def require(@ghost pred: => Boolean): Unit = ()

  @library
  def require(@ghost pred: => Boolean, msg: => String): Unit = ()

  /** With `--modular`, `pred` is trusted to hold from here on. It has no effect otherwise, nor when the program runs. */
  @library
  def assume(@ghost pred: => Boolean): Unit = ()

  @library
  def assert(@ghost pred: => Boolean): Unit = ()

  @library
  def assert(@ghost pred: => Boolean, msg: => String): Unit = ()

}

