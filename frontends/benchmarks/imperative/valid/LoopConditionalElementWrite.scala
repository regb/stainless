object LoopConditionalElementWrite {
  case class Holder(a: Array[Int])

  // `h.a` is read in the condition and again under it, to write a constant index.
  def f(h: Holder): Unit = {
    var i = 0
    while (i < 2) {
      if (h.a.length > 0) h.a(0) = 1
      i += 1
    }
  }
}
