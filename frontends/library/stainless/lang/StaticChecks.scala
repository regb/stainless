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
      require(x, "")
      u
    }

    def noReturnInvariant(@ghost x: => Boolean): Unit = {
      require(x, "")
      u
    }

    def inline: Unit = { }
    def opaque: Unit = { }
  }

  @library
  def require(@ghost pred: => Boolean): Unit = ()

  @library
  def require(@ghost pred: => Boolean, msg: => String): Unit = ()

  /** In the classes verified against contracts only (`--allow-unsupported`), `pred` is trusted to hold from here on. It has no effect otherwise, nor when the program runs. */
  @library
  def assume(@ghost pred: => Boolean): Unit = ()

  @library
  def assert(@ghost pred: => Boolean): Unit = ()

  @library
  def assert(@ghost pred: => Boolean, msg: => String): Unit = ()

  /* The calls in projects that are compiled against a version of these methods that is inline, which leaves nothing in the
   * class files: the references of their TASTy files have the signatures of its methods. */
  @ignore private[StaticChecks] def require(pred: Boolean): Unit = ()
  @ignore private[StaticChecks] def assert(pred: Boolean): Unit = ()
  @ignore private[StaticChecks] def ensuring[A](x: A)(cond: A => Boolean): A = x
  @ignore private[StaticChecks] def invariant(u: Unit)(pred: Boolean): Unit = u

}

