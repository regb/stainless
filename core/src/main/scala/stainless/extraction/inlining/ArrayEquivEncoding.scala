/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package inlining

/** Encodes `a.equiv(b)` between arrays, which the frontend extracts as an `Equals` annotated with
 *  [[ArrayEquivEncoding.annotation]].
 *
 *  `a.equiv(b)` holds when both arrays have the same length and equal elements, compared with `equiv` when they are
 *  arrays themselves, as `java.util.Objects.deepEquals` does at runtime. Stated as such, it is a quantifier over the
 *  indices below the length, which the solvers handle poorly once it is assumed in many VCs, as the frames of
 *  imperative proofs are (`.ensuring(_ => cells.equiv(old(this).cells))`).
 *
 *  The equality of the encodings of two arrays, which `==` on arrays was before equality types, needs no quantifier,
 *  but it is stronger: the encoding of an array also has a content beyond its length, so that two arrays with the
 *  same elements can have different encodings. It implies `equiv`, so it can replace `equiv` wherever `equiv` is only
 *  proved and what is assumed of it was proved before: at a position of a specification that is proved, outside any
 *  negation (see `proved`). Proving the stronger equality there is sound, if incomplete, as it can fail where `equiv`
 *  holds, and the specification is then assumed in the stronger form in which it was proved. A frame holds in this
 *  form, as the array it compares to is the same one. Everywhere else, such as in a condition the program tests, under
 *  a negation or in an assumption that nothing proves, `equiv` is the quantifier.
 *
 *  So `assert(a.equiv(b))` cannot be proved of two arrays built differently with the same elements (`Array(x, y)` and
 *  an array whose two elements were set to `x` and `y`), while `val same = a.equiv(b); assert(same)` can: there, the
 *  program computes `equiv`, which is the quantifier.
 *
 *  The phase runs after the loops became functions, so that their invariants are pre- and postconditions, and before
 *  [[ChooseInjector]] copies the postconditions of the functions without a body, which nothing proves, into a `choose`.
 */
class ArrayEquivEncoding(override val s: Trees, override val t: Trees)
                        (using override val context: inox.Context)
  extends CachingPhase with NoSummaryPhase with SimpleFunctions with IdentitySorts { self =>

  override protected final val funCache = new ExtractionCache[s.FunDef, (FunctionResult, FunctionSummary)]((fd, symbols) =>
    getDependencyKey(fd.id)(using symbols)
  )

  override protected type TransformerContext = s.Symbols
  override protected def getContext(symbols: s.Symbols): TransformerContext = symbols

  private class Identity(override val s: self.s.type, override val t: self.t.type) extends transformers.ConcreteTreeTransformer(s, t)
  private val identity = new Identity(self.s, self.t)

  import s._
  import exprOps._

  private val marker: Flag = Annotation(ArrayEquivEncoding.annotation, Seq.empty)

  /** The operands of `a.equiv(b)`, as the frontend extracts it. */
  private object ArrayEquiv {
    def unapply(e: Expr): Option[(Expr, Expr)] = e match {
      case Annotated(Equals(a, b), flags) if flags.contains(marker) => Some((a, b))
      case _ => None
    }
  }

  override def extractFunction(symbols: TransformerContext, fd: s.FunDef): (t.FunDef, Unit) = {
    given s.Symbols = symbols

    /** `a.equiv(b)` as the equality of the lengths and the elements below them. */
    def quantified(a: Expr, b: Expr, pos: inox.utils.Position): Expr = {
      def bound(e: Expr, name: String)(body: Variable => Expr): Expr = e match {
        case v: Variable => body(v)
        case _ =>
          val vd = ValDef.fresh(name, e.getType).setPos(pos)
          Let(vd, e, body(vd.toVariable)).setPos(pos)
      }

      bound(a, "a")(av => bound(b, "b") { bv =>
        val base = av.getType match {
          case ArrayType(base) => base
          case other => context.reporter.internalError(pos, s"`equiv` between values of type `${other.asString}`, which is not an array type")
        }
        val i = ValDef.fresh("i", Int32Type()).setPos(pos)
        // Below both lengths, which are equal, so that the reads need no other fact to be in bounds
        val inBounds = And(Seq(
          LessEquals(Int32Literal(0).setPos(pos), i.toVariable).setPos(pos),
          LessThan(i.toVariable, ArrayLength(av).setPos(pos)).setPos(pos),
          LessThan(i.toVariable, ArrayLength(bv).setPos(pos)).setPos(pos)
        )).setPos(pos)
        val (ai, bi) = (ArraySelect(av, i.toVariable).setPos(pos), ArraySelect(bv, i.toVariable).setPos(pos))
        val elements = base match {
          case _: ArrayType => quantified(ai, bi, pos)
          case _ => Equals(ai, bi).setPos(pos)
        }

        And(
          Equals(ArrayLength(av).setPos(pos), ArrayLength(bv).setPos(pos)).setPos(pos),
          Forall(Seq(i), Implies(inBounds, elements).setPos(pos)).setPos(pos)
        ).setPos(pos)
      })
    }

    /** Encodes `equiv` as the quantifier, except in the conditions of the assertions it meets. */
    object anywhere extends ConcreteSelfTreeTransformer {
      override def transform(e: Expr): Expr = e match {
        case ArrayEquiv(a, b) => quantified(transform(a), transform(b), e.getPos)
        case Assert(cond, error, body) => Assert(proved(cond), error, transform(body)).copiedFrom(e)
        case _ => super.transform(e)
      }
    }

    /** Encodes `equiv` in `e`, a condition that is proved, and then assumed in the form it was proved in: as the equality
     *  of the encodings where `equiv` makes `e` hold, and as the quantifier elsewhere.
     */
    def proved(e: Expr): Expr = e match {
      case ArrayEquiv(a, b) => Equals(anywhere.transform(a), anywhere.transform(b)).copiedFrom(e)
      case And(es) => And(es.map(proved)).copiedFrom(e)
      case Or(es) => Or(es.map(proved)).copiedFrom(e)
      case Implies(lhs, rhs) => Implies(anywhere.transform(lhs), proved(rhs)).copiedFrom(e)
      case IfExpr(cond, thenn, elze) => IfExpr(anywhere.transform(cond), proved(thenn), proved(elze)).copiedFrom(e)
      case Let(vd, value, body) => Let(anywhere.transform(vd), anywhere.transform(value), proved(body)).copiedFrom(e)
      case Assert(cond, error, body) => Assert(proved(cond), error, proved(body)).copiedFrom(e)
      case Forall(params, body) => Forall(params.map(anywhere.transform), proved(body)).copiedFrom(e)
      case Annotated(body, flags) => Annotated(proved(body), flags.map(anywhere.transform)).copiedFrom(e)
      case _ => anywhere.transform(e)
    }

    // The postcondition of a function is proved unless the function has no body, is `@extern`, whose body is not the
    // one that runs, or has its VCs dropped. The precondition is proved at each call.
    val specced = BodyWithSpecs(fd.fullBody)
    val isProved = specced.hasBody && !fd.flags.contains(Extern) && !fd.flags.contains(DropVCs)
    val specs = specced.specs.map {
      case pre @ Precondition(cond) => Precondition(proved(cond)).setPos(pre)
      case post @ Postcondition(lambda @ Lambda(params, body)) if isProved =>
        Postcondition(Lambda(params, proved(body)).copiedFrom(lambda)).setPos(post)
      case spec => spec.transform((e: Expr) => anywhere.transform(e))
    }
    val encoded = specced.copy(specs = specs, body = anywhere.transform(specced.body)).reconstructed

    (identity.transform(fd.copy(fullBody = encoded).copiedFrom(fd)), ())
  }
}

object ArrayEquivEncoding {
  /** The annotation of the `Equals` that the frontend extracts for `a.equiv(b)` between arrays. */
  val annotation: String = "arrayEquiv"

  def apply(it: inlining.Trees)(using inox.Context): ExtractionPipeline {
    val s: it.type
    val t: it.type
  } = {
    class Impl(override val s: it.type, override val t: it.type) extends ArrayEquivEncoding(s, t)
    new Impl(it, it)
  }
}
