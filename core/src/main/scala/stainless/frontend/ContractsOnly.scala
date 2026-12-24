/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package frontend

import inox.collections.*
import inox.utils.{NoPosition, OffsetPosition, Position, RangePosition}
import extraction.MalformedStainlessCode
import extraction.xlang.{TreeSanitizer, trees as xt}

/** With `--allow-unsupported`, the classes and objects that Stainless does not support are verified against contracts only.
  *
  * A top-level class, with its companion, is a part of the program. It has two versions: the usual one, which may be missing or be rejected by a later phase, and functions that
  * check its methods one by one, where what is not supported is an unknown value. The second version is weaker, and is
  * used for the parts that need it.
  */
object ContractsOnly {
  /** Flags the functions that check the methods of such a part. */
  val Flag: xt.Flag = xt.Annotation("contractsOnly", Seq.empty)

  type Reason = (Position, String)

  /** A top-level class or object, or both, with the lines where it is. */
  final case class Part(file: String, name: String, lines: Seq[(Int, Int)]) {
    def contains(pos: Position): Boolean = fileOf(pos).contains(file) && {
      val line = pos match { case p: OffsetPosition => p.line; case p: RangePosition => p.lineFrom; case _ => -1 }
      lines.exists((from, to) => from <= line && line <= to)
    }
  }

  /** Records the errors instead of showing them. */
  class RecordingReporter extends inox.Reporter(OrderedSet.empty) {
    private var recorded = Seq.empty[Reason]
    def errors: Seq[Reason] = recorded
    override def emit(msg: Message): Unit = msg.severity match {
      case ERROR | FATAL | INTERNAL => recorded :+= (msg.position, String.valueOf(msg.msg))
      case _ =>
    }
    override def emit(msg: ProgressMessage): Unit = ()
  }

  def fileOf(pos: Position): Option[String] = pos match {
    case p: OffsetPosition => Some(p.file.getAbsolutePath)
    case p: RangePosition => Some(p.file.getAbsolutePath)
    case _ => None
  }

  /** Why `run` fails, or Nil if it does not. */
  def failures(run: inox.Context => Unit)(using ctx: inox.Context): Seq[Reason] = {
    val recording = new RecordingReporter
    val thrown: Seq[Reason] =
      try { run(ctx.copy(reporter = recording)); Seq.empty }
      catch {
        case MalformedStainlessCode(tree, msg) => Seq((tree.getPos, msg))
        case UnsupportedCodeException(pos, msg) => Seq((pos, msg))
        case xt.NotWellFormedException(d, _) => Seq((d.getPos, "the definition is not well formed"))
        case _: inox.FatalError if recording.errors.nonEmpty => Seq.empty
        case e @ (_: Exception | _: AssertionError | _: NotImplementedError | _: MatchError) => Seq((NoPosition, e.toString.takeWhile(_ != '\n')))
      }
    recording.errors ++ thrown
  }
}
