/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package frontends.dotc

import inox.collections.*

import dotty.tools.dotc.*
import ast.tpd
import ast.tpd.*
import ast.Trees
import core.Constants.*
import core.Contexts.{Context => DottyContext, ctx}
import core.Flags.*
import core.NameKinds
import core.StdNames.nme
import core.Symbols.*
import core.Types.*
import util.SourcePosition

import extraction.xlang.{trees => xt}

import scala.collection.mutable.{LinkedHashMap, LinkedHashSet, ListBuffer}

/** Extracts each method of a program as a verification problem of its own (`--modular`).
  *
  * The other extraction keeps the structure of the program, and rejects the code that Stainless can't reason about.
  * This one accepts any Scala code, and over-approximates what it does:
  *
  *  - A call checks the precondition of the method, and only knows the postcondition of its result. The result of a
  *    method that is not `@pure` differs at each call.
  *  - An object is an identity, on which the immutable fields and the `@pure` methods are uninterpreted functions.
  *    Those that can't be overridden, and only compute with such functions, are equal to their body.
  *  - A `var` of a class has any value that satisfies its `@ensures` after a call to unknown code, and each
  *    assignment is checked against it. This does not depend on which objects are aliased.
  *  - The body of a loop or of a closure is verified once, for any state and arguments. So are the variables that
  *    a closure captures, unless the method that takes it is `@immediate`.
  *  - The rest is an unknown value, after its subexpressions have been verified.
  *
  * What is verified thus holds in all executions, but there may be no proof of what holds. The contracts of the
  * methods of compiled dependencies are trusted. Termination, exceptions and `null` are not checked. Integers wrap
  * around, as they do on the JVM, without a warning.
  */
class ModularExtraction(inoxCtx: inox.Context)(using override val dottyCtx: DottyContext) extends ASTExtractors {

  private val Obj: xt.Type = xt.IntegerType()

  /** A specification can't be expressed, for instance because it depends on the state. */
  private class Unspecifiable extends Exception("Not a specification")

  /* ==== Definitions ==== */

  private val functions = LinkedHashMap.empty[(Symbol, String), xt.FunDef]
  private val procedures = ListBuffer.empty[xt.FunDef]
  private var checks = 0

  private lazy val trees = LinkedHashMap.empty[Symbol, LinkedHashMap[Symbol, tpd.Tree]]

  /** The tree of the definition of `sym`, in the program or in a dependency. */
  private def treeOf(sym: Symbol): Option[tpd.Tree] = {
    if (!sym.exists || !sym.topLevelClass.exists || !sym.topLevelClass.isClass) return None
    val top = sym.topLevelClass
    val index = trees.getOrElseUpdate(top, {
      val res = LinkedHashMap.empty[Symbol, tpd.Tree]
      val root = top.asClass.rootTree
      new tpd.TreeTraverser {
        override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
          t match { case d: tpd.MemberDef => res(d.symbol) = d; case _ => }
          traverseChildren(t)
        }
      }.traverse(root)
      res
    })
    index.get(sym)
  }

  private val sourceTrees = LinkedHashMap.empty[Symbol, tpd.Tree]

  private def definitionOf(sym: Symbol): Option[tpd.Tree] = if (isScala(sym)) None else sourceTrees.get(sym).orElse(
    try treeOf(sym) catch { case _: AssertionError | _: ClassCastException => None })

  /* ==== Types ==== */

  /** The full name of a symbol, that of its object for the class of an object. */
  private def nameOf(sym: Symbol): String = sym.fullName.toString.replace("$", "")

  private def repOf(tpe: Type): xt.Type = {
    val t = tpe.widenExpr.widen.dealias.stripAnnots.dealias
    if (t.isRef(defn.NothingClass)) Obj
    else if (t.isRef(defn.IntClass)) xt.Int32Type()
    else if (t.isRef(defn.LongClass)) xt.Int64Type()
    else if (t.isRef(defn.ShortClass)) xt.Int16Type()
    else if (t.isRef(defn.ByteClass)) xt.Int8Type()
    else if (t.isRef(defn.FloatClass)) xt.FPType(8, 24)
    else if (t.isRef(defn.DoubleClass)) xt.FPType(11, 53)
    else if (t.isRef(defn.BooleanClass)) xt.BooleanType()
    else if (t.isRef(defn.CharClass)) xt.CharType()
    else if (t.isRef(defn.UnitClass)) xt.UnitType()
    else if (t.isRef(defn.StringClass)) xt.StringType()
    else t match {
      case OrType(a, b) =>
        val (l, r) = (repOf(a), repOf(b))
        if (l == r || isNothing(b)) l else if (isNothing(a)) r else Obj
      case AndType(a, b) =>
        val (l, r) = (repOf(a), repOf(b))
        if (l == Obj) r else l
      case AppliedType(tycon, args) if defn.isTupleClass(tycon.typeSymbol) && args.size >= 2 => xt.TupleType(args.map(repOf))
      case _ => Obj
    }
  }

  private def isNumeric(t: xt.Type): Boolean = t match {
    case xt.BVType(_, _) | xt.FPType(_, _) | xt.CharType() => true
    case _ => false
  }

  private def isNothing(tpe: Type): Boolean = tpe.widenExpr.widen.dealias.isRef(defn.NothingClass)

  private def repName(t: xt.Type): String = t match {
    case xt.BVType(_, n) => s"int$n"
    case xt.FPType(e, s) => s"float${e + s}"
    case xt.BooleanType() => "bool"
    case xt.CharType() => "char"
    case xt.StringType() => "string"
    case xt.UnitType() => "unit"
    case xt.TupleType(ts) => ts.map(repName).mkString("tuple_", "_", "")
    case _ => "obj"
  }

  /* ==== Environments ==== */

  /** The procedure that is being extracted: a function whose additional parameters are the unknown values. */
  private class Procedure {
    val unknowns = ListBuffer.empty[xt.ValDef]
    /** The variables that hold the values of the fields of `this`, by field and class of `this`. */
    val heap = LinkedHashMap.empty[(Symbol, Symbol), xt.ValDef]
    /** The conditions of the regions. */
    val regions = LinkedHashSet.empty[xt.Variable]
  }

  private case class Env(
    proc: Option[Procedure], // None in specifications
    vals: Map[Symbol, xt.Expr] = OrderedMap(),
    vars: Map[Symbol, xt.Variable] = OrderedMap(),
    shared: Set[Symbol] = OrderedSet.empty[Symbol],
    thiss: List[(Symbol, xt.Expr)] = Nil,
    /** The time that the results of the `@pure` methods depend on. None where they can't be used. */
    epoch: Option[xt.Expr] = None,
    /** Where the code is inlined. */
    at: Option[SourcePosition] = None,
    onReturn: Option[(xt.Expr, Type) => xt.Expr] = None
  ) {
    def isSpec: Boolean = proc.isEmpty
  }

  private def unknown(tpe: xt.Type, name: String = "any")(using env: Env, pos: SourcePosition): xt.Expr = tpe match {
    case xt.UnitType() => xt.UnitLiteral().setPos(pos)
    case _ =>
      val vd = xt.ValDef.fresh(name, tpe).setPos(pos)
      env.proc.getOrElse(throw new Unspecifiable).unknowns += vd
      vd.toVariable.setPos(pos)
  }

  /** The end of an execution path. */
  private def end(tpe: xt.Type)(using Env, SourcePosition): xt.Expr =
    xt.Assume(xt.BooleanLiteral(false).setPos(summon[SourcePosition]), unknown(tpe)).setPos(summon[SourcePosition])

  private def seq(es: Seq[xt.Expr], last: xt.Expr)(using pos: SourcePosition): xt.Expr = {
    val effects = es.filter { case _: xt.UnitLiteral | _: xt.Variable | _: xt.Literal[?] => false case _ => true }
    if (effects.isEmpty) last else xt.Block(effects, last).setPos(pos)
  }

  private def let(name: String, tpe: xt.Type, value: xt.Expr)(body: xt.Expr => xt.Expr)(using pos: SourcePosition): xt.Expr = value match {
    case _: xt.Variable | _: xt.Literal[?] => body(value)
    case _ =>
      val vd = xt.ValDef.fresh(name, tpe).setPos(pos)
      xt.Let(vd, value, body(vd.toVariable.setPos(pos))).setPos(pos)
  }

  private def lets(es: Seq[(xt.Expr, xt.Type)], done: Seq[xt.Expr] = Seq.empty)(body: Seq[xt.Expr] => xt.Expr)(using SourcePosition): xt.Expr =
    es match {
      case Seq() => body(done)
      case (e, tpe) +: rest => let("arg", tpe, e)(v => lets(rest, done :+ v)(body))
    }

  // The elimination of assignments does not support those in conditions
  private def hasAssignment(e: xt.Expr): Boolean = xt.exprOps.exists { case _: xt.Assignment => true case _ => false } (e)

  private def ifThenElse(cond: xt.Expr, thenn: xt.Expr, elze: xt.Expr)(using pos: SourcePosition): xt.Expr =
    if (!hasAssignment(cond)) xt.IfExpr(cond, thenn, elze).setPos(pos)
    else let("cond", xt.BooleanType(), cond)(c => xt.IfExpr(c, thenn, elze).setPos(pos))

  private def both(l: xt.Expr, r: xt.Expr)(using pos: SourcePosition): xt.Expr =
    if (hasAssignment(r)) xt.IfExpr(l, r, xt.BooleanLiteral(false).setPos(pos)).setPos(pos) else xt.And(l, r).setPos(pos)

  private def and(es: Seq[xt.Expr])(using pos: SourcePosition): xt.Expr = es match {
    case Seq() => xt.BooleanLiteral(true).setPos(pos)
    case Seq(e) => e
    case _ => xt.And(es).setPos(pos)
  }

  private def check(pred: xt.Expr, what: String, body: xt.Expr)(using pos: SourcePosition): xt.Expr = (pred match {
    case v: xt.Variable => xt.Equals(v, xt.BooleanLiteral(true).setPos(pos))
    case _ => pred.setPos(pos) // rather than that of the contract
  }) match {
    case xt.BooleanLiteral(true) => body
    case p => checks += 1; xt.Assert(p, Some(what), body).setPos(pos)
  }

  private def assume(preds: Seq[xt.Expr], body: xt.Expr)(using pos: SourcePosition): xt.Expr =
    preds.foldRight(body)((p, b) => xt.Assume(p, b).setPos(pos))

  /* ==== Uninterpreted functions ==== */

  private def function(sym: Symbol, name: String, params: Seq[xt.Type], result: xt.Type)
                      (post: (Seq[xt.Expr], xt.Expr) => Seq[xt.Expr])(using pos: SourcePosition): xt.FunDef = {
    val key = (sym, name)
    functions.getOrElse(key, {
      val id = stainless.ast.SymbolIdentifier(name)
      val vds = params.zipWithIndex.map((t, i) => xt.ValDef.fresh(s"x$i", t).setPos(pos))
      def fd(body: xt.Expr) = new xt.FunDef(id, Seq.empty, vds, result, body,
        Seq(xt.Extern, xt.IsPure, xt.DropVCs, xt.Library)).setPos(pos)
      val body = xt.NoTree(result).setPos(pos)
      // The postcondition may refer to the function
      functions(key) = fd(body)
      val res = xt.ValDef.fresh("res", result).setPos(pos)
      val conds = post(vds.map(_.toVariable), res.toVariable)
      if (conds.nonEmpty)
        functions(key) = fd(xt.Ensuring(body, xt.Lambda(Seq(res), and(conds)).setPos(pos)).setPos(pos))
      functions(key)
    })
  }

  private def apply(fd: xt.FunDef, args: Seq[xt.Expr])(using pos: SourcePosition): xt.Expr =
    xt.FunctionInvocation(fd.id, Seq.empty, args).setPos(pos)

  private def convert(e: xt.Expr, from: xt.Type, to: xt.Type)(using pos: SourcePosition): xt.Expr = (from, to) match {
    case _ if from == to => e
    case (_, xt.UnitType()) => seq(Seq(e), xt.UnitLiteral().setPos(pos))
    case (Obj, _) => apply(unbox(to), Seq(e))
    case (_, Obj) =>
      val un = unbox(from)
      val box = function(NoSymbol, "box_" + repName(from), Seq(from), Obj)((xs, res) => Seq(xt.Equals(apply(un, Seq(res)), xs.head).setPos(pos)))
      apply(box, Seq(e))
    case (xt.TupleType(fs), xt.TupleType(ts)) if fs.size == ts.size =>
      let("tuple", from, e)(v => xt.Tuple(fs.indices.map(i => convert(xt.TupleSelect(v, i + 1).setPos(pos), fs(i), ts(i)))).setPos(pos))
    case _ if isNumeric(from) && isNumeric(to) => numeric(e, from, to)
    case _ => convert(convert(e, from, Obj), Obj, to)
  }

  private def unbox(tpe: xt.Type)(using SourcePosition): xt.FunDef =
    function(NoSymbol, "unbox_" + repName(tpe), Seq(Obj), tpe)((_, _) => Seq.empty)

  private def rm = xt.RoundNearestTiesToEven

  private def numeric(e: xt.Expr, from: xt.Type, to: xt.Type)(using pos: SourcePosition): xt.Expr = ((from, to) match {
    case _ if from == to => e
    case (xt.CharType(), _) => // the code of the character is unknown
      val code = function(NoSymbol, "char_code", Seq(from), xt.Int32Type())((_, r) => Seq(
        xt.LessEquals(xt.Int32Literal(0), r).setPos(pos), xt.LessEquals(r, xt.Int32Literal(65535)).setPos(pos)))
      numeric(apply(code, Seq(e)), xt.Int32Type(), to)
    case (_, xt.CharType()) => apply(function(NoSymbol, "to_char_" + repName(from), Seq(from), to)((_, _) => Seq.empty), Seq(e))
    case (xt.BVType(_, a), xt.BVType(_, b)) => if (a < b) xt.BVWideningCast(e, xt.BVType(true, b)) else xt.BVNarrowingCast(e, xt.BVType(true, b))
    case (xt.BVType(_, n), xt.FPType(ex, s)) if n >= 32 && !e.isInstanceOf[xt.BVLiteral] =>
      // The sign is a lemma, which is slow to prove for the solvers at each use
      apply(function(NoSymbol, s"${repName(from)}_to_${repName(to)}", Seq(from), to) { (xs, res) =>
        val (zero, fpZero) = (xt.BVLiteral(true, 0, n).setPos(pos), numeric(xt.Float32Literal(0f).setPos(pos), xt.FPType(8, 24), to))
        Seq(
          same(res, xt.FPCast(ex, s, rm.setPos(pos), xs.head).setPos(pos)),
          same(xt.LessEquals(zero, xs.head).setPos(pos), xt.FPLessEquals(fpZero, res).setPos(pos)),
          same(xt.LessThan(zero, xs.head).setPos(pos), xt.FPLessThan(fpZero, res).setPos(pos)))
      }, Seq(e))
    case (_, xt.FPType(ex, s)) => xt.FPCast(ex, s, rm.setPos(pos), e)
    // The JVM saturates, and gives 0 for NaN. The sign is a lemma, as above
    case (xt.FPType(ex, sig), xt.BVType(_, n)) =>
      apply(function(NoSymbol, s"${repName(from)}_to_${repName(to)}", Seq(from), to) { (xs, res) =>
        def lit(v: Double): xt.Expr = numeric(xt.Float64Literal(v).setPos(pos), xt.FPType(11, 53), from)
        val (v, min, zero) = (xs.head, BigInt(2).pow(n - 1), xt.BVLiteral(true, 0, n).setPos(pos))
        Seq(
          same(res, xt.IfExpr(xt.FPIsNaN(v).setPos(pos), zero,
            xt.IfExpr(xt.FPGreaterEquals(v, lit(min.toDouble)).setPos(pos), xt.BVLiteral(true, min - 1, n).setPos(pos),
              xt.IfExpr(xt.FPLessEquals(v, lit(-min.toDouble)).setPos(pos), xt.BVLiteral(true, -min, n).setPos(pos),
                xt.FPToBV(n, true, xt.RoundTowardZero.setPos(pos), v).setPos(pos)).setPos(pos)).setPos(pos)).setPos(pos)),
          xt.Implies(xt.FPLessEquals(lit(0), v).setPos(pos), xt.LessEquals(zero, res).setPos(pos)).setPos(pos),
          xt.Implies(xt.FPLessEquals(v, lit(0)).setPos(pos), xt.LessEquals(res, zero).setPos(pos)).setPos(pos))
      }, Seq(e))
    case _ => throw new Unspecifiable
  }).setPos(pos)

  /* ==== Contracts ==== */

  private def annotationsOf(sym: Symbol, name: String): List[tpd.Tree] =
    sym.annotations.filter(a => Seq("stainless.annotation.", "stainless.annotation.contracts.").exists(p => a.symbol.showFullName == p + name)).flatMap(a => a.arguments.headOption.orElse(Some(tpd.EmptyTree)))

  /** The annotations of a variable or of a field, which are those of the parameter for a parameter of a class. */
  private def fieldAnnotations(sym: Symbol): List[tpd.Tree] = annotationsOf(sym, "ensures") match {
    case Nil if sym.is(ParamAccessor) =>
      sym.owner.primaryConstructor.paramSymss.flatten.find(p => p.isTerm && p.name == sym.name).toList.flatMap(annotationsOf(_, "ensures"))
    case annots => annots
  }

  private def isAnnotated(sym: Symbol, name: String): Boolean =
    (sym +: sym.allOverriddenSymbols.toList).exists(annotationsOf(_, name).nonEmpty)

  private object Function {
    def unapply(t: tpd.Tree): Option[(List[tpd.ValDef], tpd.Tree)] = t match {
      // The function in `[T] => (x: T) => ...`
      case Trees.Block(List(dd: tpd.DefDef), _) if dd.leadingTypeParams.nonEmpty && dd.termParamss.isEmpty => unapply(dd.rhs)
      case Trees.Block(List(dd: tpd.DefDef), Trees.Typed(c: tpd.Closure, _)) if c.meth.symbol == dd.symbol => Some((dd.termParamss.flatten, dd.rhs))
      case Trees.Block(List(dd: tpd.DefDef), c: tpd.Closure) if c.meth.symbol == dd.symbol => Some((dd.termParamss.flatten, dd.rhs))
      // `[T] => (x: T) => ...`
      case Trees.Block(List(td: tpd.TypeDef), _) if td.symbol.isAnonymousClass && td.isClassDef && td.tpe.baseClasses.exists(_ == defn.PolyFunctionClass) =>
        td.rhs.asInstanceOf[tpd.Template].body.collectFirst { case dd: tpd.DefDef if dd.name == nme.apply => (dd.termParamss.flatten, dd.rhs) }
      case Trees.Block(Nil, e) => unapply(e)
      case Trees.Typed(e, _) => unapply(e)
      case Trees.Inlined(_, Nil, e) => unapply(e)
      case Trees.NamedArg(_, e) => unapply(e)
      case _ => None
    }
  }

  private def conjuncts(t: tpd.Tree): List[tpd.Tree] = t match {
    case Trees.Apply(Trees.Select(l, op), List(r)) if op == nme.ZAND => conjuncts(l) ++ conjuncts(r)
    case Trees.Block(Nil, e) => conjuncts(e)
    case _ => List(t)
  }

  /** The conjuncts of a specification: those that can't be expressed are None. */
  private def specify(pred: tpd.Tree, args: Seq[(xt.Expr, xt.Type)], ctx: Env, what: String): Seq[Option[xt.Expr]] = pred match {
    case Function(params, body) =>
      if (params.size != args.size) {
        inoxCtx.reporter.error(pred.sourcePos, s"The function of @$what has ${params.size} parameters instead of ${args.size}")
        Seq(None)
      } else {
        conjuncts(body).map(specify(_)(using bind(ctx, params.map(_.symbol), args)))
      }
    case _ =>
      inoxCtx.reporter.error(pred.sourcePos, s"The argument of @$what must be a function literal")
      Seq(None)
  }

  /** The context of a specification, where the parameters of a method have the values `args`. */
  private def bind(ctx: Env, params: Seq[Symbol], args: Seq[(xt.Expr, xt.Type)]): Env =
    ctx.copy(proc = None, vals = ctx.vals ++ (params zip args).map { case (p, (e, rep)) =>
      p -> convert(e, rep, repOf(p.info))(using p.sourcePos)
    })

  private def specify(pred: tpd.Tree)(using Env): Option[xt.Expr] =
    try Some(tr(pred)) catch { case _: Unspecifiable => None }

  private def isRequire(sym: Symbol): Boolean = sym.name.show == "require" && Set("scala.Predef", "stainless.lang.StaticChecks")(nameOf(sym.owner))

  /** The preconditions at the start of a body, and its postcondition. */
  private def bodySpecs(rhs: tpd.Tree): (List[tpd.Tree], List[tpd.Tree], tpd.Tree) = rhs match {
    case Trees.Block(Nil, e) => bodySpecs(e)
    case Trees.Inlined(_, Nil, e) => bodySpecs(e)
    case Trees.Block(stats, e) =>
      val (reqs, rest) = stats.span { case t: tpd.Apply => isRequire(tpd.methPart(t).symbol) case _: tpd.Import => true case _ => false }
      (reqs.collect { case t: tpd.Apply => t.args.head }, Nil, if (reqs.isEmpty) rhs else tpd.cpy.Block(rhs)(rest, e))
    case Trees.Apply(Trees.Select(q, name), List(post @ Function(List(_), _))) if name.toString == "ensuring" =>
      val body = q match { case Trees.Apply(_, List(b)) => b case _ => q }
      val (reqs, posts, b) = bodySpecs(body)
      (reqs, posts :+ post, b)
    case _ => (Nil, Nil, rhs)
  }

  private def paramSymbols(dd: tpd.DefDef): List[Symbol] = dd.termParamss.flatten.map(_.symbol)

  /** The preconditions of `sym`, whose arguments have the types of its parameters. */
  private def requires(sym: Symbol, args0: Seq[xt.Expr], ctx: Env): Seq[Option[xt.Expr]] = {
    val args = args0 zip formals(sym).map(repOf)
    def own(s: Symbol): Seq[Option[xt.Expr]] =
      annotationsOf(s, "requires").flatMap(specify(_, args, ctx, "requires")) ++ (definitionOf(s) match {
        case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty && paramSymbols(dd).size == args.size =>
          bodySpecs(dd.rhs)._1.flatMap(conjuncts).map(specify(_)(using bind(ctx, paramSymbols(dd), args)))
        case _ => Nil
      })
    (sym +: sym.allOverriddenSymbols.toList).iterator.map(own).find(_.nonEmpty).getOrElse(Nil)
  }

  /** The postconditions of `sym` and of the methods that it overrides. */
  private def ensures(sym: Symbol, args0: Seq[xt.Expr], res0: xt.Expr, ctx: Env): Seq[Option[xt.Expr]] = {
    if (Set("scala.util.Random", "java.util.Random")(nameOf(sym.owner))) {
      given SourcePosition = sym.sourcePos
      def lit(n: Double) = numeric(xt.Float64Literal(n), xt.FPType(11, 53), res0.asInstanceOf[xt.Variable].tpe)
      (sym.name.show, args0) match {
        case ("nextFloat" | "nextDouble", Nil) if res0.isInstanceOf[xt.Variable] => return Seq(Some(xt.FPLessEquals(lit(0), res0)), Some(xt.FPLessThan(res0, lit(1))))
        case ("nextInt", Seq(n)) => return Seq(Some(xt.LessEquals(xt.Int32Literal(0), res0)), Some(xt.LessThan(res0, n)))
        case _ =>
      }
    }
    val args = args0 zip formals(sym).map(repOf)
    val res = (res0, repOf(sym.info.finalResultType))
    (sym +: sym.allOverriddenSymbols.toList).flatMap { s =>
      fieldAnnotations(s).flatMap {
        case pred @ Function(List(_), _) => specify(pred, Seq(res), ctx, "ensures")
        case pred => specify(pred, args :+ res, ctx, "ensures")
      } ++ (definitionOf(s) match {
        case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty && paramSymbols(dd).size == args.size =>
          bodySpecs(dd.rhs)._2.flatMap {
            case Function(List(r), body) => conjuncts(body).map(specify(_)(using bind(ctx, r.symbol :: paramSymbols(dd), res +: args)))
            case _ => Nil
          }
        case _ => Nil
      })
    }
  }

  private def formals(sym: Symbol): List[Type] = sym.info.paramInfoss.flatten

  /* ==== Pure functions ==== */

  private val transparent = LinkedHashMap.empty[Symbol, Boolean]

  private def isVariable(sym: Symbol): Boolean = sym.is(Mutable) && !sym.is(Method) || sym.is(Mutable) && sym.is(Accessor)

  /** Whether `sym` can't be overridden, and only depends on immutable values: it is then equal to its body. */
  private def isTransparent(sym: Symbol): Boolean = transparent.getOrElse(sym, {
    transparent(sym) = false // recursive functions are not
    transparent(sym) = isFinal(sym) && hasPureBody(sym)
    transparent(sym)
  })

  private def isFinal(sym: Symbol): Boolean =
    sym.is(Private) || sym.isEffectivelyFinal || sym.owner.is(ModuleClass) || sym.owner.isTerm || sym.is(Synthetic) ||
      sym.name.is(NameKinds.DefaultGetterName) // we ignore that an override may change the default arguments

  /** Whether the result of `sym` is an expression of its arguments and of other pure functions. */
  private def hasPureBody(sym: Symbol): Boolean = body(sym).exists { (params, rhs) =>
    given SourcePosition = rhs.sourcePos
    val vals = params.map(p => p -> (xt.ValDef.fresh(p.name.show, repOf(p.info)).toVariable: xt.Expr))
    val thiss = if (sym.owner.isClass) List(sym.owner -> (xt.ValDef.fresh("this", Obj).toVariable: xt.Expr)) else Nil
    val epoch = Option.when(hasEpoch(sym))(xt.ValDef.fresh("epoch", Obj).toVariable)
    try { tr(rhs)(using Env(None, vals = vals.toOrderedMap, thiss = thiss, epoch = epoch)); true } catch { case _: Unspecifiable => false }
  }

  private def body(sym: Symbol): Option[(List[Symbol], tpd.Tree)] =
    if (isScala(sym) || isVariable(sym) || sym.isConstructor || annotationsOf(sym, "extern").nonEmpty) None
    else definitionOf(sym) match {
      case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty => Some((paramSymbols(dd), bodySpecs(dd.rhs)._3))
      case Some(vd: tpd.ValDef) if !vd.rhs.isEmpty => Some((Nil, vd.rhs))
      case _ => None
    }

  /** Whether the result of the pure method `sym` may differ later, for instance in the next frame of a game. */
  private def hasEpoch(sym: Symbol): Boolean = !isStable(sym)

  private def isStable(sym: Symbol): Boolean =
    !isVariable(sym) && !sym.is(Method) || sym.is(StableRealizable) && !isVariable(sym) || sym.is(ParamAccessor) && !sym.is(Mutable) || sym.is(CaseAccessor) && !sym.is(Mutable)

  private def isPure(sym: Symbol): Boolean = isStable(sym) || !isVariable(sym) && isAnnotated(sym, "pure") || isTransparent(sym)

  private def classesIn(tpe: Type): List[Symbol] = tpe.widenExpr.widen.dealias match {
    case t: TypeRef if !t.symbol.isClass => classesIn(t.info.hiBound)
    case t => t.classSymbols
  }

  /** The function for the pure method or the immutable field `sym`, or the first one that it overrides. */
  private def pureFunction(sym0: Symbol)(using pos: SourcePosition): (xt.FunDef, Symbol) = {
    val sym = if (isTransparent(sym0)) sym0 else sym0.allOverriddenSymbols.toList.filter(s => isPure(s) && hasEpoch(s) == hasEpoch(sym0)).lastOption.getOrElse(sym0)
    val hasThis = sym.owner.isClass
    val withEpoch = hasEpoch(sym)
    val result = sym.info.finalResultType
    val extra = (if (hasThis) Seq(Obj) else Seq.empty) ++ (if (withEpoch) Seq(Obj) else Seq.empty)
    val fd = function(sym, nameOf(sym), extra ++ formals(sym).map(repOf), repOf(result)) { (xs, res) =>
      val args = xs.drop(extra.size)
      val ctx = Env(None, thiss = if (hasThis) List(sym.owner -> xs.head) else Nil, epoch = Option.when(withEpoch)(xs(extra.size - 1)))
      val pre = requires(sym, args, ctx)
      val post = ensures(sym, args, res, ctx).flatten
      val definition =
        if (!isTransparent(sym)) None
        else body(sym).map { (params, rhs) =>
          same(res, convert(tr(rhs)(using ctx.copy(vals = (params zip args).toOrderedMap)), repOf(rhs.tpe), repOf(result)))
        }
      // `p.O` is within `p`
      val outer = if (hasThis && args.isEmpty && isStable(sym) && sym.is(Module))
        Some(same(apply(outerFunction(sym.owner), Seq(res)), xs.head)) else None
      // An instance of a class satisfies the preconditions of its constructor
      val inv =
        if (sym.is(ParamAccessor) && !sym.is(Mutable)) constructorRequires(sym.owner).map(specify(_)(using ctx)).flatten
        else Nil
      val contract =
        if (pre.contains(None) || post.isEmpty) Nil // what the method requires is unknown
        else if (pre.isEmpty) post
        else Seq(xt.Implies(and(pre.flatten), and(post)).setPos(pos))
      contract ++ definition ++ outer ++ inv
    }
    (fd, sym)
  }

  /** The value of the pure method or of the immutable field `sym`, whose arguments have the types of its parameters. */
  private def applyPure(sym: Symbol, receiver: => xt.Expr, args: Seq[xt.Expr], rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = {
    val (fd, target) = pureFunction(sym)
    val time = if (hasEpoch(target)) Seq(env.epoch.getOrElse(throw new Unspecifiable)) else Nil
    val values = (args zip (formals(sym) zip formals(target))).map { case (e, (from, to)) => convert(e, repOf(from), repOf(to)) }
    if (target == sym || env.isSpec || !target.owner.isClass)
      convert(apply(fd, (if (target.owner.isClass) Seq(receiver) else Nil) ++ time ++ values), fd.returnType, rep)
    else {
      // `sym` may have additional contracts
      val own = repOf(sym.info.finalResultType)
      let("this", Obj, receiver) { recv =>
        let("result", own, convert(apply(fd, Seq(recv) ++ time ++ values), fd.returnType, own)) { res =>
          assume(ensures(sym, args, res, Env(None, thiss = List(sym.owner -> recv), epoch = env.epoch)).flatten, convert(res, own, rep))
        }
      }
    }
  }

  private def same(a: xt.Expr, b: xt.Expr)(using pos: SourcePosition): xt.Expr = xt.Equals(a, b).setPos(pos)

  private def outerFunction(cls: Symbol)(using SourcePosition): xt.FunDef =
    function(cls, "outer_" + cls.name.show, Seq(Obj), Obj)((_, _) => Seq.empty)

  /** The objects differ from each other. */
  private val modules = LinkedHashMap.empty[Symbol, Int]
  private lazy val objectNumber = function(NoSymbol, "object_number", Seq(Obj), Obj)((_, _) => Seq.empty)(using util.NoSourcePosition)

  private def moduleValue(sym: Symbol)(using pos: SourcePosition): xt.Expr = {
    val number = modules.getOrElseUpdate(if (sym.is(ModuleVal)) sym.moduleClass else sym, modules.size)
    apply(function(sym, "object_" + sym.name.show, Seq.empty, Obj)((_, res) =>
      same(apply(objectNumber, Seq(res)), xt.IntegerLiteral(number).setPos(pos)) +: (
        if (nameOf(sym) == "scala.None") Seq(xt.Not(isDefined(res)).setPos(pos)) else Seq.empty)), Seq.empty)
  }

  private def thisValue(cls: Symbol)(using env: Env, pos: SourcePosition): xt.Expr = {
    if (cls.is(ModuleClass) && cls.isStatic) return moduleValue(cls)
    def find(known: List[(Symbol, xt.Expr)]): Option[xt.Expr] = known match {
      case Nil => None
      case (c, e) :: rest =>
        if (c == cls || c.isClass && c.derivesFrom(cls)) Some(e)
        else find(rest).orElse {
          // The outer instances of `c`
          val owner = c.owner.enclosingClass
          if (!c.owner.exists || !owner.exists || owner == c || owner.is(Package) || c.isStatic) None
          else find(List(owner -> apply(outerFunction(owner), Seq(e))))
        }
    }
    find(env.thiss).getOrElse(unknown(Obj, "this"))
  }

  /* ==== Options, sequences ==== */

  private def isDefined(o: xt.Expr)(using SourcePosition): xt.Expr =
    apply(function(NoSymbol, "Option_isDefined", Seq(Obj), xt.BooleanType())((_, _) => Seq.empty), Seq(o))
  private def getOption(o: xt.Expr, tpe: xt.Type)(using SourcePosition): xt.Expr =
    apply(function(NoSymbol, "Option_get_" + repName(tpe), Seq(Obj), tpe)((_, _) => Seq.empty), Seq(o))
  private def some(e: xt.Expr, tpe: xt.Type)(using SourcePosition): xt.Expr =
    apply(function(NoSymbol, "Some_" + repName(tpe), Seq(tpe), Obj)((xs, res) => Seq(isDefined(res), same(getOption(res, tpe), xs.head))), Seq(e))
  private def length(o: xt.Expr)(using pos: SourcePosition): xt.Expr =
    apply(function(NoSymbol, "length", Seq(Obj), xt.Int32Type())((_, res) => Seq(
      xt.LessEquals(xt.Int32Literal(0).setPos(pos), res).setPos(pos),
      // The limit of the JVM for arrays
      xt.LessEquals(res, xt.Int32Literal(Int.MaxValue - 2).setPos(pos)).setPos(pos))), Seq(o))
  private def int(n: Int)(using pos: SourcePosition): xt.Expr = xt.Int32Literal(n).setPos(pos)

  private def isOption(tpe: Type): Boolean = tpe.widenExpr.widen.derivesFrom(defn.OptionClass)
  private def elementRep(tpe: Type): xt.Type = tpe.widenExpr.widen.dealias.baseType(defn.OptionClass).argInfos match {
    case List(t) => repOf(t)
    case _ => Obj
  }
  private lazy val immutableSeq = requiredClass("scala.collection.immutable.Seq")
  private lazy val iterator = Seq("scala.collection.Iterator", "scala.collection.View", "scala.collection.immutable.LazyList").map(requiredClass(_))
  private def hasFixedLength(tpe: Type): Boolean = {
    val t = tpe.widenExpr.widen
    t.derivesFrom(defn.ArrayClass) || t.derivesFrom(immutableSeq)
  }

  /* ==== State ==== */

  private def invariant(sym: Symbol, value: xt.Expr)(using env: Env): Seq[Option[xt.Expr]] = {
    val thiss = if (sym.owner.isClass) env.thiss.filter(_._1.derivesFrom(sym.owner)).take(1).map(sym.owner -> _._2) ++ env.thiss else env.thiss
    // The arguments of the annotation of a local variable may refer to the values in scope
    (sym +: sym.allOverriddenSymbols.toList).flatMap(fieldAnnotations).flatMap {
      case Function(List(p), body) => conjuncts(body).map(specify(_)(using env.copy(proc = None, vals = env.vals + (p.symbol -> convert(value, repOf(sym.info), repOf(p.symbol.info))(using p.sourcePos)), thiss = thiss, epoch = None)))
      case pred => inoxCtx.reporter.error(pred.sourcePos, "The @ensures of a variable must be a function of its value"); Seq(None)
    }
  }

  private def anyValueOf(sym: Symbol)(using env: Env, pos: SourcePosition): xt.Expr = {
    val v = unknown(repOf(sym.info), sym.name.show)
    assume(invariant(sym, v).flatten, v)
  }

  private def checkInvariant(sym: Symbol, value: xt.Expr)(using env: Env, pos: SourcePosition): xt.Expr =
    let("value", repOf(sym.info), value)(v => checkAll(invariant(sym, v), s"@ensures of ${sym.name.show}", v))

  private def checkAll(preds: Seq[Option[xt.Expr]], what: String, body: xt.Expr)(using SourcePosition): xt.Expr =
    preds.foldRight(body) {
      case (Some(p), b) => check(p, what, b)
      case (None, b) => check(xt.BooleanLiteral(false).setPos(summon[SourcePosition]), what + " (it depends on the state)", b)
    }

  /** Unknown code may have changed the fields of `this` that satisfy `p`, and the local variables that are shared with
    * code that may run later. */
  private def havoc(p: Symbol => Boolean = _ => true)(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    env.proc.toSeq.flatMap(_.heap.toSeq).collect { case ((field, _), vd) if p(field) => xt.Assignment(vd.toVariable, anyValueOf(field)).setPos(pos) } ++
      env.vars.toSeq.collect { case (sym, v) if env.shared(sym) && p(sym) => xt.Assignment(v, anyValueOf(sym)).setPos(pos) }

  private def havocLocals(ts: Seq[tpd.Tree])(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    assigned(ts).toSeq.filter(s => env.vars.contains(s)).map(s => xt.Assignment(env.vars(s), anyValueOf(s)).setPos(pos))

  private def assigned(ts: Seq[tpd.Tree]): LinkedHashSet[Symbol] = {
    val res = LinkedHashSet.empty[Symbol]
    val traverser = new tpd.TreeTraverser {
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match { case Trees.Assign(id: tpd.Ident, _) if id.symbol.owner.isTerm => res += id.symbol; case _ => }
        traverseChildren(t)
      }
    }
    ts.foreach(traverser.traverse(_))
    res
  }

  /** The local variables that are assigned, and used in code that may run later. */
  private def sharedVariables(t: tpd.Tree): Set[Symbol] = {
    val writes = assigned(Seq(t))
    val res = LinkedHashSet.empty[Symbol]
    if (writes.nonEmpty) {
      def collect(t: tpd.Tree): Unit = new tpd.TreeTraverser {
        override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
          t match { case id: tpd.Ident if writes(id.symbol) => res += id.symbol; case _ => }
          traverseChildren(t)
        }
      }.traverse(t)
      new tpd.TreeTraverser {
        override def traverse(t: tpd.Tree)(using DottyContext): Unit = t match {
          case app: tpd.Apply =>
            val sym = tpd.methPart(app).symbol
            traverse(app.fun)
            (app.args zip app.fun.tpe.widen.firstParamTypes.map(Some(_)).padTo(app.args.size, None)).foreach {
              case (Function(_, body), _) if isImmediate(sym, app) => traverse(body)
              case (arg, Some(ExprType(_))) if !isImmediate(sym, app) => collect(arg)
              case (arg, _) => traverse(arg)
            }
          case Function(_, body) => collect(body)
          case dd: tpd.DefDef => collect(dd.rhs)
          case td: tpd.TypeDef if td.isClassDef => collect(td.rhs)
          case vd: tpd.ValDef if vd.symbol.is(Lazy) => collect(vd.rhs)
          case _ => traverseChildren(t)
        }
      }.traverse(t match { case dd: tpd.DefDef => dd.rhs case _ => t })
    }
    res.toOrderedSet
  }

  /** Whether `sym` only calls the functions that it takes before it returns. */
  private def isImmediate(sym: Symbol, call: tpd.Tree): Boolean = {
    def receiver(t: tpd.Tree): Type = t match {
      case Trees.Select(q, _) => q.tpe.widen
      case Trees.Apply(f, _) => receiver(f)
      case Trees.TypeApply(f, _) => receiver(f)
      case _ => NoType
    }
    isAnnotated(sym, "immediate") || isScala(sym) && !iterator.exists(receiver(call).derivesFrom(_))
  }

  private def isScala(sym: Symbol): Boolean = {
    val name = sym.fullName.toString
    name.startsWith("scala.") && !name.startsWith("scala.concurrent") || name.startsWith("java.lang.")
  }

  /* ==== Expressions ==== */

  /** Code that runs any number of times with this state (`isLoop`), or later. */
  private def region(isLoop: Boolean)(code: Env ?=> xt.Expr)(using env: Env, pos: SourcePosition): xt.Expr = {
    if (env.isSpec) throw new Unspecifiable
    val before = if (isLoop) Seq.empty else havoc()
    val inner = if (isLoop) env else env.copy(epoch = Some(unknown(Obj, "epoch")))
    val runs = unknown(xt.BooleanType(), "runs")
    runs match { case v: xt.Variable => env.proc.foreach(_.regions += v) case _ => }
    xt.IfExpr(runs, seq(before :+ code(using inner), end(xt.UnitType())), xt.UnitLiteral().setPos(pos)).setPos(pos)
  }

  private def returning(tpe: Type)(using env: Env, pos: SourcePosition): Env = env.copy(onReturn = Some((e, _) => e))

  /** The body of a closure whose parameters satisfy `assumed`. */
  private def closure(params: List[tpd.ValDef], body: tpd.Tree, isLoop: Boolean, assumed: Seq[xt.Expr] => Seq[xt.Expr] = _ => Nil)
                     (using env: Env, pos: SourcePosition): xt.Expr = region(isLoop) {
    val vals = params.map(p => p.symbol -> unknown(repOf(p.symbol.info), p.name.show))
    val inner = summon[Env] // rather than `env`
    assume(assumed(vals.map(_._2)), tr(body)(using inner.copy(vals = inner.vals ++ vals)))
  }

  private def isByName(tpe: Type): Boolean = tpe.isInstanceOf[ExprType]

  private def positionOf(t: tpd.Tree)(using env: Env): SourcePosition = env.at.getOrElse(t.sourcePos)

  private def tr(t: tpd.Tree)(using env: Env): xt.Expr = {
    given pos: SourcePosition = positionOf(t)
    val rep = repOf(t.tpe)
    t match {
      case _: tpd.Ident | _: tpd.Select if t.tpe.widenTermRefExpr.isInstanceOf[ConstantType] => // such as `Int.MaxValue`
        literal(t.tpe.widenTermRefExpr.asInstanceOf[ConstantType].value)
      case Trees.Typed(e, _) => convert(tr(e), repOf(e.tpe), rep)
      case Trees.NamedArg(_, e) => tr(e)
      case Trees.Inlined(call, bindings, e) => block(bindings, e)(using if (call.isEmpty) env else env.copy(at = env.at.orElse(Some(t.sourcePos))))
      case Trees.Literal(c) => literal(c)
      case Function(params, body) =>
        seq(Seq(closure(params, body, isLoop = false)), unknown(Obj, "closure"))
      case Trees.Block(stats, e) => block(stats, e)
      case Trees.If(c, a, b) =>
        val els = if (b.isEmpty) xt.UnitLiteral().setPos(pos) else branch(b, rep)
        ifThenElse(tr(c), branch(a, rep), els)
      case Trees.Match(sel, cases) if !sel.isEmpty => matchExpr(sel, cases, rep)
      case Trees.WhileDo(c, body) =>
        val changed = havoc() ++ havocLocals(Seq(c, body))
        val cond = if (c.isEmpty) xt.BooleanLiteral(true).setPos(pos) else tr(c)
        seq(changed, ifThenElse(cond, seq(Seq(tr(body)), end(xt.UnitType())), xt.UnitLiteral().setPos(pos)))
      case Trees.Return(e, _) =>
        val value = if (e.isEmpty) xt.UnitLiteral().setPos(pos) else tr(e)
        if (env.isSpec) throw new Unspecifiable
        val checked = env.onReturn.getOrElse((e: xt.Expr, _: Type) => e)(value, if (e.isEmpty) defn.UnitType else e.tpe)
        seq(Seq(checked), end(Obj))
      case Trees.Try(e, cases, fin) =>
        val handlers = cases.map(cd => region(isLoop = false) {
          seq(havocLocals(Seq(e)), matchExpr(None, List(cd), xt.UnitType()))
        })
        val changed = if (cases.isEmpty) Nil else havocLocals(Seq(e) ++ cases) ++ havoc()
        let("result", rep, branch(e, rep))(v => seq(handlers ++ changed ++ (if (fin.isEmpty) Nil else Seq(tr(fin))),
          if (cases.isEmpty) v else xt.IfExpr(unknown(xt.BooleanType()), v, unknown(rep)).setPos(pos)))
      case Trees.Assign(lhs, rhs) => assign(lhs, rhs)
      case Trees.This(_) => thisValue(t.symbol)
      case Trees.Super(_, _) => thisValue(t.tpe match { case SuperType(tt: ThisType, _) => tt.cls case _ => NoSymbol })
      case id: tpd.Ident => ident(id)
      case Trees.Select(q, _) if t.symbol.exists && !t.symbol.is(Method) || t.symbol.is(Accessor) => select(Some(q), t.symbol, rep)
      case _: tpd.Select | _: tpd.Apply | _: tpd.TypeApply => call(t)
      case Trees.SeqLiteral(elems, _) =>
        seq(elems.map(tr), fixedLength(elems.size))
      case _ if t.isType || t.isEmpty => xt.UnitLiteral().setPos(pos)
      case _ => unknown(rep)
    }
  }

  private def fixedLength(n: Int)(using Env, SourcePosition): xt.Expr = {
    val s = unknown(Obj, "elements")
    assume(Seq(same(length(s), int(n))), s)
  }

  private def branch(t: tpd.Tree, rep: xt.Type)(using env: Env): xt.Expr = {
    given SourcePosition = t.sourcePos
    if (isNothing(t.tpe) && !env.isSpec) seq(Seq(tr(t)), end(rep)) else convert(tr(t), repOf(t.tpe), rep)
  }

  private def literal(c: Constant)(using pos: SourcePosition, env: Env): xt.Expr = (c.tag match {
    case IntTag => xt.Int32Literal(c.intValue)
    case LongTag => xt.Int64Literal(c.longValue)
    case ShortTag => xt.Int16Literal(c.shortValue)
    case ByteTag => xt.Int8Literal(c.byteValue)
    case FloatTag => xt.Float32Literal(c.floatValue)
    case DoubleTag => xt.Float64Literal(c.doubleValue)
    case BooleanTag => xt.BooleanLiteral(c.booleanValue)
    case CharTag => xt.CharLiteral(c.charValue)
    case StringTag => xt.StringLiteral(c.stringValue)
    case UnitTag => xt.UnitLiteral()
    case NullTag => moduleValue(defn.NullClass)
    case _ => unknown(Obj)
  }).setPos(pos)

  private def ident(id: tpd.Ident)(using env: Env): xt.Expr = {
    given pos: SourcePosition = id.sourcePos
    val sym = id.symbol
    env.vals.get(sym).orElse(env.vars.get(sym)).getOrElse {
      if (sym.owner.isTerm && !sym.is(Method)) {
        if (sym.is(Mutable)) anyValueOf(sym) else unknown(repOf(sym.info), sym.name.show)
      } else tpd.desugarIdent(id) match {
        case Trees.Select(q, _) if !sym.is(Method) || sym.is(Accessor) => select(Some(q), sym, repOf(id.tpe))
        case _ if !sym.is(Method) => select(None, sym, repOf(id.tpe))
        case _ => call(id)
      }
    }
  }

  private def heapField(q: Option[tpd.Tree], sym: Symbol)(using env: Env): Option[xt.ValDef] = q match {
    case Some(th: tpd.This) => env.proc.flatMap(_.heap.get((sym, th.symbol)))
    case _ => None
  }

  private def isModuleRef(sym: Symbol): Boolean = sym.is(Module) && !sym.is(Method)

  private def select(q: Option[tpd.Tree], sym: Symbol, rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = {
    val field = repOf(sym.info.finalResultType)
    if (sym.is(Package)) xt.UnitLiteral().setPos(pos)
    else if (isModuleRef(sym) && sym.isStatic) moduleValue(sym)
    else if (sym.isStatic && q.forall(_.symbol.is(Package))) convert(unknown(field), field, rep)
    else if (isVariable(sym)) heapField(q, sym) match {
      case Some(vd) => vd.toVariable.setPos(pos)
      case None => seq(q.map(tr).toSeq, convert(anyValueOf(sym), field, rep))
    }
    else if (q.exists(_.tpe.widen.derivesFrom(defn.ArrayClass)) && sym.name == nme.length) length(tr(q.get))
    else q match {
      // The element of a tuple
      case Some(qual) if repOf(qual.tpe).isInstanceOf[xt.TupleType] && sym.name.show.matches("_\\d+") =>
        xt.TupleSelect(tr(qual), sym.name.show.drop(1).toInt).setPos(pos)
      case _ =>
        applyPure(sym, q.map(e => convert(tr(e), repOf(e.tpe), Obj)).getOrElse(thisValue(sym.owner)), Nil, rep)
    }
  }

  private def assign(lhs: tpd.Tree, rhs: tpd.Tree)(using env: Env, pos: SourcePosition): xt.Expr = {
    val sym = lhs.symbol
    val value = branch(rhs, repOf(sym.info.finalResultType))
    if (env.isSpec) throw new Unspecifiable
    val q = lhs match {
      case Trees.Select(q, _) => Some(q)
      case id: tpd.Ident if sym.owner.isClass => tpd.desugarIdent(id) match { case Trees.Select(q, _) => Some(q) case _ => None }
      case _ => None
    }
    env.vars.get(sym) match {
      case Some(v) => xt.Assignment(v, checkInvariant(sym, value)).setPos(pos)
      case None => heapField(q, sym) match {
        case Some(vd) => xt.Assignment(vd.toVariable, checkInvariant(sym, value)).setPos(pos)
        // Another object, which may be `this`
        case None => seq(q.map(tr).toSeq ++ Seq(checkInvariant(sym, value)) ++ (if (sym.owner.isClass) havoc(s => s.owner.isClass && s.name == sym.name) else Nil), xt.UnitLiteral().setPos(pos))
      }
    }
  }

  /** The statements `stats` followed by the expression `last`. */
  private def block(stats: List[tpd.Tree], last: tpd.Tree)(using env: Env): xt.Expr = stats match {
    case Nil => tr(last)
    case stat :: rest =>
      given pos: SourcePosition = stat.sourcePos
      stat match {
        case vd: tpd.ValDef =>
          val sym = vd.symbol
          val rep = repOf(sym.info)
          val rhs = if (vd.rhs.isEmpty || vd.rhs.symbol == defn.Compiletime_uninitialized) unknown(rep) else branch(vd.rhs, rep)
          {
            val v = xt.ValDef.fresh(vd.name.show, rep).setPos(pos)
            if (sym.is(Mutable)) xt.LetVar(v, checkInvariant(sym, rhs), block(rest, last)(using env.copy(vars = env.vars + (sym -> v.toVariable)))).setPos(pos)
            else xt.Let(v, rhs, block(rest, last)(using env.copy(vals = env.vals + (sym -> v.toVariable)))).setPos(pos)
          }
        case dd: tpd.DefDef =>
          sourceTrees(dd.symbol) = dd
          if (env.isSpec || annotationsOf(dd.symbol, "extern").nonEmpty) block(rest, last)
          else seq(Seq(region(isLoop = false)(method(dd))), block(rest, last))
        case td: tpd.TypeDef if td.isClassDef => seq(Seq(localClass(td)), block(rest, last))
        case _: tpd.TypeDef | _: tpd.Import | _: tpd.Export => block(rest, last)
        case Trees.Assign(_, _) | _ => seq(Seq(tr(stat)), block(rest, last))
      }
  }

  private def localClass(td: tpd.TypeDef)(using env: Env, pos: SourcePosition): xt.Expr = {
    if (env.isSpec) throw new Unspecifiable
    val impl = td.rhs.asInstanceOf[tpd.Template]
    impl.body.foreach { case d: tpd.MemberDef => sourceTrees(d.symbol) = d; case _ => }
    val self = td.symbol -> unknown(Obj, "this")
    def inside(using e: Env): Env = e.copy(thiss = self :: e.thiss)
    val init = region(isLoop = false)(constructor(impl)(using inside))
    val methods = impl.body.collect { case dd: tpd.DefDef if !dd.rhs.isEmpty => region(isLoop = false)(method(dd)(using inside)) }
    seq(init +: methods, xt.UnitLiteral().setPos(pos))
  }

  /** `_`, the default value of a type. */
  private def isDefault(t: tpd.Tree): Boolean = t match { case id: tpd.Ident => id.name == nme.WILDCARD case _ => false }

  private def default(tpe: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = tpe match {
    case xt.BVType(_, _) | xt.FPType(_, _) => numeric(int(0), xt.Int32Type(), tpe)
    case xt.BooleanType() => xt.BooleanLiteral(false).setPos(pos)
    case Obj => moduleValue(defn.NullClass)
    case _ => unknown(tpe)
  }

  private def constructor(impl: tpd.Template)(using env: Env): xt.Expr = {
    given pos: SourcePosition = impl.sourcePos
    val params = impl.constr.termParamss.flatten.map(p => p.symbol -> unknown(repOf(p.symbol.info), p.name.show))
    // The fields that implement a `@pure` method must be constant, and satisfy its contract
    val fields = impl.body.collect { case vd: tpd.ValDef if vd.symbol.allOverriddenSymbols.nonEmpty =>
      val sym = vd.symbol
      val value = if (sym.is(ParamAccessor) && !isVariable(sym)) checkInvariant(sym, applyPure(sym, thisValue(sym.owner), Nil, repOf(sym.info)))(using env, vd.sourcePos)
        else xt.UnitLiteral().setPos(pos)
      checkAll(if (isVariable(sym) && isAnnotated(sym, "pure")) Seq(None) else Nil, s"@pure of ${sym.name.show}", value)(using vd.sourcePos)
    }
    val stats = impl.body.flatMap {
      case _: tpd.DefDef | _: tpd.TypeDef | _: tpd.Import => None
      case vd: tpd.ValDef if vd.symbol.is(ParamAccessor) || vd.rhs.isEmpty || vd.symbol.is(Module) || annotationsOf(vd.symbol, "extern").nonEmpty => None
      case vd: tpd.ValDef if vd.rhs.symbol == defn.Compiletime_uninitialized || vd.rhs.symbol.name.toString == "uninitialized" || isDefault(vd.rhs) =>
        Some(checkInvariant(vd.symbol, default(repOf(vd.symbol.info)))(using env, vd.sourcePos))
      case vd: tpd.ValDef => Some(checkInvariant(vd.symbol, branch(vd.rhs, repOf(vd.symbol.info)))(using env, vd.sourcePos))
      case t: tpd.Apply if isRequire(tpd.methPart(t).symbol) => Some(xt.Assume(tr(t.args.head), xt.UnitLiteral().setPos(pos)).setPos(pos))
      case t => Some(tr(t))
    }
    seq(impl.parents.filter(_.isTerm).map(p => tr(p)(using env.copy(vals = env.vals ++ params))) ++ fields ++ stats, xt.UnitLiteral().setPos(pos))
  }

  /** The body of a method, for any arguments that satisfy its precondition. */
  private def method(dd: tpd.DefDef)(using env: Env): xt.Expr = {
    given pos: SourcePosition = dd.sourcePos
    val sym = dd.symbol
    val params = dd.termParamss.flatten.map(p => p.symbol -> unknown(repOf(p.symbol.info), p.name.show))
    val args = params.map(_._2)
    val inner = env.copy(vals = env.vals ++ params)
    // The annotations of a local method may refer to the values in scope
    val ctx = env.copy(proc = None)
    val pre = requires(sym, args, ctx)
    val inherited = sym.allOverriddenSymbols.toList.iterator.map(s => requires(s, (args zip (formals(sym) zip formals(s))).map { case (e, (a, b)) => convert(e, repOf(a), repOf(b)) }, ctx)).find(_.nonEmpty).getOrElse(Nil)
    val resRep = repOf(sym.info.finalResultType)
    def finish(value: xt.Expr, tpe: Type): xt.Expr =
      let("result", resRep, convert(value, repOf(tpe), resRep))(v => checkAll(ensures(sym, args, v, ctx), s"@ensures of ${sym.name.show}", xt.UnitLiteral().setPos(pos)))
    val rhs = bodySpecs(dd.rhs)._3
    val run = given_Env(inner.copy(onReturn = Some(finish)))
    val pure =
      if (sym.owner.isClass && isAnnotated(sym, "pure") && !hasPureBody(sym)) Seq(None) else Nil
    val body = checkAll(pure, s"@pure of ${sym.name.show}", finish(branch(rhs, resRep)(using run), sym.info.finalResultType))
    val overrides = sym.allOverriddenSymbols.nonEmpty && inherited.nonEmpty && inherited != pre
    if (overrides) assume(inherited.flatten, checkAll(pre, s"@requires of ${sym.name.show}, which has to hold when that of the method it overrides does", body))
    else assume(pre.flatten, body)
  }
  private def given_Env(env: Env): Env = env

  /* ==== Pattern matching ==== */

  private def matchExpr(sel: tpd.Tree, cases: List[tpd.CaseDef], rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr =
    let("scrutinee", repOf(sel.tpe), tr(sel))(v => matchExpr(Some((v, sel.tpe)), cases, rep))

  private def matchExpr(sel: Option[(xt.Expr, Type)], cases: List[tpd.CaseDef], rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = cases match {
    case Nil => end(rep)
    case cd :: rest =>
      val (value, tpe) = sel.getOrElse((unknown(Obj, "exception"), defn.ThrowableType))
      val (conds, vals) = pattern(cd.pat, value, tpe)
      val inner = env.copy(vals = env.vals ++ vals)
      val guard = if (cd.guard.isEmpty) Nil else Seq(tr(cd.guard)(using inner))
      val body = branch(cd.body, rep)(using inner)
      if (conds.isEmpty && guard.isEmpty) body
      // An exhaustive match has no other case
      else if (rest.isEmpty && env.isSpec) body
      else ifThenElse((conds ++ guard).reduceRight(both(_, _)), body, matchExpr(sel, rest, rep))
  }

  private def pattern(p: tpd.Tree, v: xt.Expr, tpe: Type)(using env: Env): (Seq[xt.Expr], Seq[(Symbol, xt.Expr)]) = {
    given pos: SourcePosition = p.sourcePos
    val rep = repOf(tpe)
    def typeTest(target: Type): Seq[xt.Expr] =
      if (tpe.widen <:< target) Nil
      else target.dealias.classSymbol match {
        case cls if cls.exists && rep == Obj && repOf(target) == Obj => Seq(isInstance(cls, v))
        case _ => Seq(unknown(xt.BooleanType(), "matches"))
      }
    p match {
      case Trees.Bind(_, inner) =>
        val (conds, vals) = pattern(inner, v, tpe)
        val to = repOf(p.symbol.info)
        (conds, vals :+ (p.symbol -> convert(v, rep, to)))
      case id: tpd.Ident if id.name == nme.WILDCARD => (Nil, Nil)
      case Trees.Typed(inner, tpt) =>
        val (conds, vals) = pattern(inner, convert(v, rep, repOf(tpt.tpe)), tpt.tpe)
        (typeTest(tpt.tpe) ++ conds, vals)
      case Trees.Alternative(ps) =>
        val conds = ps.map(q => and(pattern(q, v, tpe)._1))
        (if (conds.exists(_ == xt.BooleanLiteral(true))) Nil else Seq(xt.Or(conds).setPos(pos)), Nil)
      case un: tpd.UnApply =>
        val sym = un.fun.symbol
        val cls = sym.owner.linkedClass
        val target = un.tpe
        if (rep.isInstanceOf[xt.TupleType] && defn.isTupleClass(cls)) {
          val xt.TupleType(ts) = rep: @unchecked
          val args = tpe.widen.dealias.argInfos
          val parts = un.patterns.zipWithIndex.map((q, i) => pattern(q, xt.TupleSelect(v, i + 1).setPos(pos), args(i)))
          (parts.flatMap(_._1), parts.flatMap(_._2))
        } else if (nameOf(cls) == "scala.Some") {
          val inner = un.patterns.map(q => pattern(q, getOption(v, elementRep(tpe)), tpe.widen.dealias.baseType(defn.OptionClass).argInfos.headOption.getOrElse(defn.AnyType)))
          (isDefined(v) +: inner.flatMap(_._1), inner.flatMap(_._2))
        } else if (cls.is(Case) && sym.is(Synthetic)) {
          val fields = cls.asClass.caseAccessors
          val parts = (un.patterns zip fields).map { (q, f) =>
            val ft = target.widen.memberInfo(f).widenExpr
            if (isVariable(f)) pattern(q, unknown(repOf(ft)), ft)
            else pattern(q, applyPure(f, convert(v, rep, Obj), Nil, repOf(ft)), ft)
          }
          (typeTest(target) ++ parts.flatMap(_._1), parts.flatMap(_._2))
        } else {
          val parts = un.patterns.map(q => pattern(q, unknown(repOf(q.tpe)), q.tpe))
          (unknown(xt.BooleanType(), "matches") +: parts.flatMap(_._1), parts.flatMap(_._2))
        }
      case _ if p.tpe.widen.isRef(defn.NullClass) => (Seq(unknown(xt.BooleanType(), "matches")), Nil)
      case _ => (Seq(equal(v, rep, tr(p), repOf(p.tpe), hasIdentity(p.tpe))), Nil)
    }
  }

  private def isInstance(cls: Symbol, v: xt.Expr)(using SourcePosition): xt.Expr =
    apply(function(cls, "is_" + cls.name.show, Seq(Obj), xt.BooleanType())((_, _) => Seq.empty), Seq(v))

  /** Whether the values of this type are only equal to themselves: objects, and cases of enumerations without fields. */
  private def hasIdentity(tpe: Type): Boolean = {
    val sym = tpe.termSymbol
    sym.is(Module) || sym.isAllOf(EnumValue) || tpe.widen.classSymbol.is(ModuleClass)
  }

  private def equal(a: xt.Expr, ta: xt.Type, b: xt.Expr, tb: xt.Type, byIdentity: Boolean = false)(using env: Env, pos: SourcePosition): xt.Expr = (ta, tb) match {
    case _ if isNumeric(ta) && isNumeric(tb) && ta != xt.CharType() && tb != xt.CharType() => arithmetic("==", a, ta, b, tb)
    case _ if ta != tb => seq(Seq(a, b), unknown(xt.BooleanType(), "equal"))
    case (Obj, _) if byIdentity => same(a, b)
    case (Obj, _) => // `equals` may be true of different objects, and depend on their state
      lets(Seq((a, ta), (b, tb))) { vs =>
        val res = unknown(xt.BooleanType(), "equal")
        assume(Seq(xt.Implies(same(vs(0), vs(1)), res).setPos(pos)), res)
      }
    case (xt.TupleType(ts), _) =>
      lets(Seq((a, ta), (b, tb))) { case Seq(x, y) => and(ts.indices.map(i =>
        equal(xt.TupleSelect(x, i + 1).setPos(pos), ts(i), xt.TupleSelect(y, i + 1).setPos(pos), ts(i)))) case _ => a }
    case _ => same(a, b)
  }

  /* ==== Arithmetic ==== */

  private def promoted(a: xt.Type, b: xt.Type): xt.Type = (a, b) match {
    case (xt.FPType(11, 53), _) | (_, xt.FPType(11, 53)) => xt.FPType(11, 53)
    case (xt.FPType(_, _), _) | (_, xt.FPType(_, _)) => xt.FPType(8, 24)
    case (xt.BVType(_, 64), _) | (_, xt.BVType(_, 64)) => xt.Int64Type()
    case _ => xt.Int32Type()
  }

  private def arithmetic(op: String, a: xt.Expr, ta: xt.Type, b: xt.Expr, tb: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = {
    val isShift = Set("<<", ">>", ">>>")(op)
    val t = if (isShift) promoted(ta, xt.Int32Type()) else promoted(ta, tb)
    val (l, r) = (numeric(a, ta, t), numeric(b, tb, t))
    val isFP = t.isInstanceOf[xt.FPType]
    def m = rm.setPos(pos)
    (op match {
      case "+" => if (isFP) xt.FPAdd(m, l, r) else xt.Plus(l, r)
      case "-" => if (isFP) xt.FPSub(m, l, r) else xt.Minus(l, r)
      case "*" => if (isFP) xt.FPMul(m, l, r) else xt.Times(l, r)
      case "/" => if (isFP) xt.FPDiv(m, l, r) else divisor(xt.Division(l, _), r)
      case "%" => if (isFP) unknown(t) else divisor(xt.Remainder(l, _), r)
      case "<" => if (isFP) xt.FPLessThan(l, r) else xt.LessThan(l, r)
      case "<=" => if (isFP) xt.FPLessEquals(l, r) else xt.LessEquals(l, r)
      case ">" => if (isFP) xt.FPGreaterThan(l, r) else xt.GreaterThan(l, r)
      case ">=" => if (isFP) xt.FPGreaterEquals(l, r) else xt.GreaterEquals(l, r)
      case "==" => if (isFP) xt.FPEquals(l, r) else xt.Equals(l, r)
      case "!=" => xt.Not((if (isFP) xt.FPEquals(l, r) else xt.Equals(l, r)).setPos(pos))
      case "&" => xt.BVAnd(l, r)
      case "|" => xt.BVOr(l, r)
      case "^" => xt.BVXor(l, r)
      case "<<" => xt.JVMShiftLeft(l, r)
      case ">>" => xt.JVMAShiftRight(l, r)
      case ">>>" => xt.JVMLShiftRight(l, r)
      case _ => unknown(t)
    }).setPos(pos)
  }

  private val operators = Set("+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "!=", "&", "|", "^", "<<", ">>", ">>>")
  private val conversions = Set("toInt", "toLong", "toFloat", "toDouble", "toShort", "toByte", "toChar")

  /* ==== Calls ==== */

  /** The bounds of a range of integers. */
  private def range(t: tpd.Tree)(using Env): Option[(xt.Expr, xt.Expr, Boolean)] = {
    given pos: SourcePosition = t.sourcePos
    def asInt(e: tpd.Tree) = { val v = e match { case Trees.Apply(_, List(x)) if e.symbol.name.show == "intWrapper" => x case _ => e }; (v, repOf(v.tpe)) }
    t match {
      case Trees.Apply(Trees.Select(q, op), List(b)) if op.toString == "until" || op.toString == "to" =>
        val (from, rep) = asInt(q)
        if (rep == xt.Int32Type() && repOf(b.tpe) == xt.Int32Type()) Some((tr(from), tr(b), op.toString == "to")) else None
      // `until` may be an extension method
      case Trees.Apply(Trees.Apply(f, List(a)), List(b)) if Set("until", "to")(f.symbol.name.toString) && repOf(a.tpe) == xt.Int32Type() && repOf(b.tpe) == xt.Int32Type() =>
        Some((tr(a), tr(b), f.symbol.name.toString == "to"))
      case Trees.Select(q, name) if name.toString == "indices" =>
        val xs = q match { case Trees.Apply(_, List(x)) => x case _ => q }
        if (hasFixedLength(xs.tpe)) Some((int(0), length(tr(xs)), false)) else None
      case Trees.Typed(e, _) => range(e)
      case _ => None
    }
  }

  private def call(t: tpd.Tree)(using env: Env): xt.Expr = {
    given pos: SourcePosition = positionOf(t)
    val rep = repOf(t.tpe)
    val fun = tpd.methPart(t)
    val sym = fun.symbol
    val args = tpd.termArgss(t).flatten
    val name = sym.name.toString
    val decoded = sym.name.decode.toString
    val qual: Option[tpd.Tree] = fun match {
      case Trees.Select(q, _) => Some(q)
      case id: tpd.Ident => tpd.desugarIdent(id) match { case Trees.Select(q, _) => Some(q) case _ => None }
      case _ => None
    }
    val owner = if (sym.exists) nameOf(sym.owner) else ""
    val q = qual.map(e => repOf(e.tpe)).getOrElse(Obj)

    def bool(e: tpd.Tree) = tr(e)
    (decoded, args) match {
      case _ if !sym.exists => general(t, qual, sym, args, rep)
      case ("&&", List(b)) if q == xt.BooleanType() => both(tr(qual.get), tr(b))
      case ("||", List(b)) if q == xt.BooleanType() =>
        val (l, r) = (tr(qual.get), tr(b))
        if (hasAssignment(r)) xt.IfExpr(l, xt.BooleanLiteral(true).setPos(pos), r).setPos(pos) else xt.Or(l, r).setPos(pos)
      case ("unary_!", Nil) if q == xt.BooleanType() => xt.Not(tr(qual.get)).setPos(pos)
      case ("&" | "|" | "^", List(b)) if q == xt.BooleanType() =>
        lets(Seq((tr(qual.get), q), (tr(b), q))) { vs => (decoded match {
          case "&" => xt.And(vs) case "|" => xt.Or(vs) case _ => xt.Not(same(vs(0), vs(1))) }).setPos(pos) }
      case ("==" | "!=", List(b)) =>
        val e = equal(tr(qual.get), q, tr(b), repOf(b.tpe), hasIdentity(qual.get.tpe) || hasIdentity(b.tpe))
        if (decoded == "==") e else xt.Not(e).setPos(pos)
      case ("eq" | "ne", List(b)) =>
        val e = same(convert(tr(qual.get), q, Obj), convert(tr(b), repOf(b.tpe), Obj))
        if (decoded == "eq") e else xt.Not(e).setPos(pos)
      case (op, List(b)) if isNumeric(q) && isNumeric(repOf(b.tpe)) && operators(op) && defn.ScalaNumericValueClasses().contains(sym.owner) =>
        arithmetic(op, tr(qual.get), q, tr(b), repOf(b.tpe))
      case ("unary_-", Nil) if isNumeric(q) =>
        val e = numeric(tr(qual.get), q, rep)
        (if (rep.isInstanceOf[xt.FPType]) xt.FPUMinus(e) else xt.UMinus(e)).setPos(pos)
      case ("unary_+", Nil) if isNumeric(q) => numeric(tr(qual.get), q, rep)
      case ("unary_~", Nil) if isNumeric(q) => xt.BVNot(numeric(tr(qual.get), q, rep)).setPos(pos)
      case (op, Nil) if conversions(op) && isNumeric(q) => numeric(tr(qual.get), q, rep)
      // The implicit widenings of numbers, such as `int2float`
      case (op, List(a)) if op.contains("2") && owner.startsWith("scala.") && isNumeric(repOf(a.tpe)) && isNumeric(rep) => numeric(tr(a), repOf(a.tpe), rep)
      case ("require" | "assert", p :: _) if owner == "scala.Predef" || owner == "stainless.lang.StaticChecks" =>
        check(tr(p), decoded, xt.UnitLiteral().setPos(pos))
      // The compiler has inlined `assert`
      case ("assertFailed", _) if owner == "scala.runtime.Scala3RunTime" =>
        check(xt.BooleanLiteral(false).setPos(pos), "assert", unknown(rep))
      case ("assume", p :: _) if owner == "scala.Predef" || owner == "stainless.lang.StaticChecks" => xt.Assume(tr(p), xt.UnitLiteral().setPos(pos)).setPos(pos)
      case ("locally" | "identity", List(e)) if owner == "scala.Predef" => tr(e)
      case ("asInstanceOf", Nil) => convert(tr(qual.get), q, rep)
      case ("isInstanceOf", Nil) if q == Obj =>
        t match { case Trees.TypeApply(_, List(tpt)) if tpt.tpe.classSymbol.exists && repOf(tpt.tpe) == Obj => isInstance(tpt.tpe.classSymbol, tr(qual.get)) case _ => seq(Seq(tr(qual.get)), unknown(rep)) }
      case _ if owner == "scala.math.package" || owner == "java.lang.Math" || owner == "java.lang.Math" => math(decoded, args, rep, t)
      // Methods of numbers, which are those of a wrapper or extension methods
      case ("max" | "min" | "abs" | "toRadians", _) if owner.startsWith("scala.") && isNumeric(rep) && args.forall(a => isNumeric(repOf(a.tpe))) =>
        math(decoded, wrapped(qual).toList ++ args, rep, t)
      case ("isNaN" | "isInfinity" | "isInfinite" | "isFinite", _) if (owner.startsWith("scala.") || owner.startsWith("java.lang.")) &&
          (wrapped(qual).toList ++ args).map(a => repOf(a.tpe)).forall(_.isInstanceOf[xt.FPType]) && wrapped(qual).size + args.size == 1 =>
        val x = (wrapped(qual).toList ++ args).head
        let("fp", repOf(x.tpe), tr(x)) { v =>
          def isNaN = xt.FPIsNaN(v).setPos(pos)
          def isInfinite = xt.FPIsInfinite(v).setPos(pos)
          decoded match {
            case "isNaN" => isNaN
            case "isFinite" => xt.And(xt.Not(isNaN).setPos(pos), xt.Not(isInfinite).setPos(pos)).setPos(pos)
            case _ => isInfinite
          }
        }
      case _ if qual.exists(e => isOption(e.tpe)) && sym.owner != defn.AnyClass => option(decoded, qual.get, args, rep, t, sym)
      case ("apply", List(x)) if owner == "scala.Some" || owner == "scala.Option" =>
        if (owner == "scala.Some") some(tr(x), repOf(x.tpe)) else seq(Seq(tr(x)), unknown(Obj, "option"))
      case ("foreach" | "map" | "flatMap" | "exists" | "forall" | "filter" | "withFilter", List(Function(List(p), body))) if qual.exists(range(_).isDefined && !env.isSpec) =>
        val Some((from, until, isInclusive)) = range(qual.get): @unchecked
        lets(Seq((from, xt.Int32Type()), (until, xt.Int32Type()))) { bounds =>
          seq(havoc() ++ havocLocals(Seq(body)) :+ closure(List(p), body, isLoop = true, vs => Seq(
            xt.LessEquals(bounds(0), vs.head).setPos(pos),
            (if (isInclusive) xt.LessEquals(vs.head, bounds(1)) else xt.LessThan(vs.head, bounds(1))).setPos(pos))), unknown(rep))
        }
      // `for(x <- Vector(1, 2, 3))`
      case ("foreach" | "map" | "flatMap" | "exists" | "forall" | "filter" | "withFilter", List(Function(List(p), body))) if qual.exists(constants(_).nonEmpty) && !env.isSpec =>
        val values = constants(qual.get)
        seq(havoc() ++ havocLocals(Seq(body)) :+ closure(List(p), body, isLoop = true, vs =>
          if (repOf(p.symbol.info) != repOf(values.head.tpe)) Nil
          else Seq(values.map(v => same(vs.head, tr(v))).reduceLeft((a, b) => xt.Or(a, b).setPos(pos)))), unknown(rep))
      case ("size" | "length", _) if qual.exists(e => hasFixedLength(underlying(e).tpe)) => length(tr(underlying(qual.get)))
      case ("isEmpty" | "nonEmpty", Nil) if qual.exists(e => hasFixedLength(underlying(e).tpe)) =>
        val e = same(length(tr(underlying(qual.get))), int(0))
        if (decoded == "isEmpty") e else xt.Not(e).setPos(pos)
      case ("length", Nil) if q == xt.StringType() =>
        apply(function(NoSymbol, "string_length", Seq(q), xt.Int32Type())((_, r) => Seq(xt.LessEquals(int(0), r).setPos(pos))), Seq(tr(qual.get)))
      case ("apply", List(i)) if qual.exists(e => hasFixedLength(e.tpe)) && repOf(i.tpe) == xt.Int32Type() && !env.isSpec => element(qual.get, i, rep)
      case ("update", List(i, v)) if qual.exists(_.tpe.widen.derivesFrom(defn.ArrayClass)) => seq(Seq(element(qual.get, i, xt.UnitType()), tr(v)), xt.UnitLiteral().setPos(pos))
      // `Array(a, b)`, with the class tag of the elements or, for numbers, a first one that is a parameter of its own
      case ("apply", _) if qual.exists(_.tpe.widen.typeSymbol.is(ModuleClass)) && !env.isSpec && isScala(sym) && args.nonEmpty && args.init.size <= 1 && hasFixedLength(t.tpe) &&
          args.exists(isSequence) && args.indexWhere(isSequence) == 0 => seq(args.tail.map(tr), tr(args.head))
      case ("apply", List(first, rest)) if sym.owner == defn.ArrayModuleClass && !env.isSpec && isSequence(rest) =>
        let("rest", Obj, tr(rest))(v => seq(Seq(tr(first)), {
          val s = unknown(Obj, "elements")
          assume(Seq(xt.Implies(xt.LessThan(length(v), int(Int.MaxValue - 2)).setPos(pos),
            same(length(s), xt.Plus(length(v), int(1)).setPos(pos))).setPos(pos)), s)
        }))
      case ("empty", _) if qual.exists(_.tpe.widen.typeSymbol.is(ModuleClass)) && !env.isSpec && isScala(sym) && hasFixedLength(t.tpe) => seq(args.map(tr), fixedLength(0))
      case ("throw", List(e)) if sym == defn.throwMethod => seq(Seq(tr(e)), end(rep))
      case ("???", Nil) if owner == "scala.Predef" => end(rep)
      case _ if owner == "scala.Predef" && (name == "augmentString" || name.startsWith("wrap") || name == "ArrowAssoc" || name.endsWith("ArrayOps")) && args.size == 1 =>
        convert(tr(args.head), repOf(args.head.tpe), rep)
      case ("apply", _) if isTupleModule(sym.owner) && rep.isInstanceOf[xt.TupleType] =>
        val xt.TupleType(ts) = rep: @unchecked
        xt.Tuple((args zip ts).map((a, r) => convert(tr(a), repOf(a.tpe), r))).setPos(pos)
      case ("<init>", _) if rep.isInstanceOf[xt.TupleType] =>
        val xt.TupleType(ts) = rep: @unchecked
        xt.Tuple((args zip ts).map((a, r) => convert(tr(a), repOf(a.tpe), r))).setPos(pos)
      case _ if caseClassOf(sym, args.size).isDefined => construct(caseClassOf(sym, args.size).get, args)
      case _ => general(t, qual, sym, args, rep)
    }
  }

  /** The number that a method is called on, without the class that wraps it. */
  private def wrapped(qual: Option[tpd.Tree]): Option[tpd.Tree] = qual.collect {
    case Trees.Apply(_, List(x)) if isNumeric(repOf(x.tpe)) => x
    case Trees.New(_) => tpd.EmptyTree
    case q if isNumeric(repOf(q.tpe)) => q
  }.filterNot(_.isEmpty)

  private def isTupleModule(cls: Symbol): Boolean = cls.is(ModuleClass) && cls.linkedClass.exists && defn.isTupleClass(cls.linkedClass)

  /** The elements of `Vector(a, b)`, if they are all literals. */
  private def constants(t: tpd.Tree): List[tpd.Tree] = t match {
    case Trees.Apply(f, List(elems)) if f.symbol.name == nme.apply && isScala(f.symbol) && hasFixedLength(t.tpe) && isSequence(elems) =>
      def of(t: tpd.Tree): List[tpd.Tree] = t match {
        case Trees.Typed(e, _) => of(e)
        case Trees.SeqLiteral(es, _) if es.forall(_.isInstanceOf[tpd.Literal]) => es
        case _ => Nil
      }
      of(elems)
    case _ => Nil
  }

  private def isSequence(t: tpd.Tree): Boolean = t match {
    case Trees.Typed(e, _) => isSequence(e)
    case Trees.SeqLiteral(_, _) => true
    case _ => false
  }

  /** The array of an expression that wraps it in a collection. */
  private def underlying(t: tpd.Tree): tpd.Tree = t match {
    case Trees.Apply(_, List(x)) if x.tpe.widen.derivesFrom(defn.ArrayClass) => x
    case _ => t
  }

  private def element(xs: tpd.Tree, i: tpd.Tree, rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr =
    lets(Seq((tr(xs), Obj), (tr(i), xt.Int32Type()))) { vs =>
      check(and(Seq(xt.LessEquals(int(0), vs(1)).setPos(pos), xt.LessThan(vs(1), length(vs(0))).setPos(pos))), "index within bounds", unknown(rep, "element"))
    }

  private def math(name: String, args: List[tpd.Tree], rep: xt.Type, t: tpd.Tree)(using env: Env, pos: SourcePosition): xt.Expr = {
    // The arguments may be narrower than the result: `math.max(1, x)` for a Float x
    val vs = args.map(a => (numericOr(tr(a), repOf(a.tpe), rep), rep))
    val isFP = rep.isInstanceOf[xt.FPType]
    (name, args.size) match {
      case ("max" | "min", 2) if isNumeric(rep) => lets(vs) { case Seq(a, b) =>
        val less = arithmetic(if (name == "max") ">=" else "<=", a, rep, b, rep)
        // NaN if either is; the sign of a zero is not known
        if (isFP) xt.IfExpr(xt.FPIsNaN(a).setPos(pos), a, xt.IfExpr(xt.FPIsNaN(b).setPos(pos), b, xt.IfExpr(less, a, b).setPos(pos)).setPos(pos)).setPos(pos)
        else xt.IfExpr(less, a, b).setPos(pos)
        case _ => unknown(rep) }
      case ("abs", 1) if isNumeric(rep) => lets(vs) { case Seq(a) =>
        if (isFP) xt.FPAbs(a).setPos(pos) else xt.IfExpr(arithmetic("<", a, rep, xt.Int32Literal(0).setPos(pos), xt.Int32Type()), xt.UMinus(a).setPos(pos), a).setPos(pos)
        case _ => unknown(rep) }
      case ("sqrt", 1) if isFP => xt.Sqrt(rm.setPos(pos), vs.head._1).setPos(pos)
      case ("floor", 1) if isFP => xt.FPRound(xt.RoundTowardNegative.setPos(pos), vs.head._1).setPos(pos)
      case ("ceil", 1) if isFP => xt.FPRound(xt.RoundTowardPositive.setPos(pos), vs.head._1).setPos(pos)
      case ("toRadians", 1) if isFP =>
        // The factor is 0.01745..., and the way it is computed depends on the platform
        val fd = function(NoSymbol, s"toRadians_${repName(rep)}", Seq(rep), rep)((xs, r) => {
          def lit(d: Double) = numeric(xt.Float64Literal(d).setPos(pos), xt.FPType(11, 53), rep)
          def implies(a: xt.Expr, b: xt.Expr) = xt.Implies(a, b).setPos(pos)
          def le(a: xt.Expr, b: xt.Expr) = xt.FPLessEquals(a, b).setPos(pos)
          val x = xs.head
          val most = xt.FPMul(rm.setPos(pos), x, lit(0.0175)).setPos(pos)
          Seq(implies(le(lit(0), x), le(lit(0), r)), implies(le(lit(1e-30), x), xt.And(xt.FPLessThan(lit(0), r).setPos(pos), le(r, most)).setPos(pos)),
            implies(le(x, lit(0)), le(r, lit(0))))
        })
        apply(fd, vs.map(_._1))
      case ("sin" | "cos", 1) if isFP =>
        val fd = function(NoSymbol, name, Seq(rep), rep)((xs, r) => {
          def one(d: Double) = xt.Float64Literal(d).setPos(pos)
          Seq(xt.Implies(xt.And(xt.Not(xt.FPIsNaN(xs.head).setPos(pos)).setPos(pos), xt.Not(xt.FPIsInfinite(xs.head).setPos(pos)).setPos(pos)).setPos(pos),
            xt.And(xt.FPLessEquals(one(-1), r).setPos(pos), xt.FPLessEquals(r, one(1)).setPos(pos)).setPos(pos)).setPos(pos)) })
        apply(fd, vs.map(_._1))
      case _ =>
        val types = args.map(a => repOf(a.tpe))
        apply(function(NoSymbol, "math_" + name + types.map(repName).mkString("_", "_", ""), types, rep)((_, _) => Seq.empty), args.map(tr))
    }
  }

  private def numericOr(e: xt.Expr, from: xt.Type, to: xt.Type)(using SourcePosition): xt.Expr =
    if (isNumeric(from) && isNumeric(to)) numeric(e, from, to) else if (from == Obj) convert(e, from, to) else e

  private def option(name: String, o: tpd.Tree, args: List[tpd.Tree], rep: xt.Type, t: tpd.Tree, sym: Symbol)(using env: Env, pos: SourcePosition): xt.Expr = {
    val elem = elementRep(o.tpe)
    def on(p: tpd.ValDef, body: tpd.Tree, v: xt.Expr, to: xt.Type) =
      branch(body, to)(using env.copy(vals = env.vals + (p.symbol -> convert(getOption(v, elem), elem, repOf(p.symbol.info)))))
    (name, args) match {
      case ("isDefined" | "nonEmpty", Nil) => isDefined(tr(o))
      case ("isEmpty", Nil) => xt.Not(isDefined(tr(o))).setPos(pos)
      case ("get", Nil) => convert(getOption(tr(o), elem), elem, rep)
      case ("getOrElse", List(d)) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), convert(getOption(v, elem), elem, rep), branch(d, rep)).setPos(pos))
      case ("foreach", List(Function(List(p), body))) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), seq(Seq(on(p, body, v, repOf(body.tpe))), xt.UnitLiteral().setPos(pos)), xt.UnitLiteral().setPos(pos)).setPos(pos))
      case ("forall", List(Function(List(p), body))) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), on(p, body, v, rep), xt.BooleanLiteral(true).setPos(pos)).setPos(pos))
      case ("exists", List(Function(List(p), body))) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), on(p, body, v, rep), xt.BooleanLiteral(false).setPos(pos)).setPos(pos))
      case ("map", List(Function(List(p), body))) =>
        let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), some(on(p, body, v, repOf(body.tpe)), repOf(body.tpe)), moduleValue(requiredModule("scala.None"))).setPos(pos))
      case _ => general(t, Some(o), sym, args, rep)
    }
  }

  private def caseClassOf(sym: Symbol, args: Int): Option[ClassSymbol] = {
    val cls = if (sym.isConstructor) sym.owner else if (sym.name == nme.apply && sym.is(Synthetic) && sym.owner.is(ModuleClass)) sym.owner.linkedClass else NoSymbol
    if (cls.isClass && cls.is(Case) && !cls.is(ModuleClass) && (!sym.isConstructor || sym.isPrimaryConstructor) &&
        cls.asClass.caseAccessors.size == args && cls.asClass.caseAccessors.forall(!_.is(Mutable))) Some(cls.asClass) else None
  }

  private def constructorRequires(cls: Symbol): List[tpd.Tree] = definitionOf(cls) match {
    case Some(td: tpd.TypeDef) if td.isClassDef =>
      td.rhs.asInstanceOf[tpd.Template].body.collect { case t: tpd.Apply if isRequire(tpd.methPart(t).symbol) => t.args.head }.flatMap(conjuncts)
    case _ => Nil
  }

  /** The preconditions of the constructor of `cls`. */
  private def classRequires(cls: Symbol, args: Seq[xt.Expr]): Seq[Option[xt.Expr]] = definitionOf(cls) match {
    case Some(td: tpd.TypeDef) if td.isClassDef =>
      val impl = td.rhs.asInstanceOf[tpd.Template]
      val accessors = impl.body.collect { case vd: tpd.ValDef if vd.symbol.is(ParamAccessor) => vd.symbol }
      val params = impl.constr.termParamss.flatten.map(_.symbol)
      if (params.size != args.size) Nil
      else {
        val vals = (params zip args) ++ accessors.flatMap(a => params.zip(args).find(_._1.name == a.name).map(a -> _._2))
        val ctx = Env(None, vals = vals.toOrderedMap)
        val fields = (params zip args).flatMap { (p, arg) =>
          annotationsOf(p, "ensures").flatMap(specify(_, Seq((arg, repOf(p.info))), ctx, "ensures"))
        }
        fields ++ constructorRequires(cls).map(specify(_)(using ctx))
      }
    case _ => Nil
  }

  private def construct(cls: ClassSymbol, args: List[tpd.Tree])(using env: Env, pos: SourcePosition): xt.Expr = {
    val fields = cls.caseAccessors
    val types = fields.map(f => repOf(f.info))
    val fd = function(cls, "new_" + cls.fullName.toString, types, Obj)((xs, res) =>
      isInstance(cls, res) +: {
        val values = (fields zip xs).map((f, x) => same(applyPure(f, res, Nil, repOf(f.info))(using Env(None), pos), x))
        val pre = classRequires(cls, xs)
        if (pre.isEmpty) values
        else if (pre.contains(None)) Nil
        else Seq(xt.Implies(and(pre.flatten), and(values)).setPos(pos))
      })
    lets((args zip types).map((a, r) => (branch(a, r), r))) { vs =>
      val e = apply(fd, vs)
      if (env.isSpec) e else checkAll(classRequires(cls, vs), s"require of ${cls.name.show}", e)
    }
  }

  private val sameLength = Set("map", "zipWithIndex", "reverse", "updated", "sorted", "sortBy", "sortWith", "clone",
    "toArray", "toVector", "toList", "toSeq", "toIndexedSeq")

  /** What is known of the result `res` of an operation of a collection. */
  private def lengthFacts(sym: Symbol, receiver: Option[(xt.Expr, Type)], args: Seq[tpd.Tree], tpe: Type, res: xt.Expr)
                         (using env: Env, pos: SourcePosition): Seq[xt.Expr] = {
    if (!isScala(sym) || !hasFixedLength(tpe) || receiver.isEmpty) return Nil
    val (recv, from) = receiver.get
    if (!hasFixedLength(from)) return Nil
    def le(a: xt.Expr, b: xt.Expr) = xt.LessEquals(a, b).setPos(pos)
    sym.name.decode.toString match {
      case name if sameLength(name) => Seq(same(length(res), length(recv)))
      case "filter" | "filterNot" | "take" | "drop" | "takeWhile" | "dropWhile" | "distinct" | "collect" | "tail" | "init" | "slice" =>
        Seq(le(length(res), length(recv)))
      case ":+" | "+:" => Seq(xt.Implies(xt.LessThan(length(recv), xt.Int32Literal(Int.MaxValue).setPos(pos)).setPos(pos),
        same(length(res), xt.Plus(length(recv), int(1)).setPos(pos))).setPos(pos))
      case _ => Nil
    }
  }

  private def general(t: tpd.Tree, qual: Option[tpd.Tree], sym: Symbol, args: List[tpd.Tree], rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = {
    if (pos.exists) inoxCtx.reporter.debug(s"call of ${if (sym.exists) nameOf(sym) else t.show}")(using frontend.DebugSectionFrontend)
    val types = if (sym.exists) formals(sym) else Nil
    val pure = sym.exists && isPure(sym)
    if (env.isSpec && !pure) throw new Unspecifiable
    val immediate = sym.exists && isImmediate(sym, t)
    val receiver = qual.filterNot(q => q.isType || q.symbol.is(Package) || q.isInstanceOf[tpd.New]).map(underlying).map(q => (convert(tr(q), repOf(q.tpe), Obj), Obj: xt.Type))
    val isLocal = sym.exists && sym.owner.isTerm

    // The arguments that are code, and may run
    val code = ListBuffer.empty[xt.Expr]
    val values = args.zipWithIndex.map { (a, i) =>
      val formal = types.lift(i)
      val r = formal.map(repOf).getOrElse(repOf(a.tpe))
      a match {
        case _ if formal.exists(isByName) && !env.isSpec =>
          code += (if (immediate) seq(havoc() ++ havocLocals(Seq(a)), region(isLoop = true)(tr(a))) else region(isLoop = false)(tr(a)))
          (unknown(r), r)
        case Function(params, body) if !env.isSpec =>
          code += (if (immediate) seq(havoc() ++ havocLocals(Seq(body)), closure(params, body, isLoop = true)) else closure(params, body, isLoop = false))
          (unknown(Obj, "closure"), Obj)
        case _ => (branch(a, r), r)
      }
    }
    lets(receiver.toSeq ++ values) { all =>
      val (recv, vs) = if (receiver.isDefined) (all.headOption, all.tail) else (None, all)
      // The contracts of a local method may refer to the values in scope
      val ctx = Env(None, vals = if (isLocal) env.vals else OrderedMap(), epoch = env.epoch,
        thiss = recv.toList.map(sym.owner -> _) ++ (if (isLocal || recv.isEmpty) env.thiss else Nil))
      val isInit = sym.exists && sym.isConstructor
      val name = sym.name.decode.toString
      val pre = if (!sym.exists) Nil else if (isInit) classRequires(sym.owner, vs) ++ requires(sym, vs, ctx) else requires(sym, vs, ctx)
      val what = if (isInit) s"require of ${sym.owner.name.show}" else s"@requires of ${sym.name.decode.show}"
      val result = repOfResult(sym, rep)
      val value =
        if (pure && !isInit) {
          applyPure(sym, recv.getOrElse(thisValue(sym.owner)), vs, rep)
        } else {
          def runsCode(tpe: Type) = {
            val w = tpe.widenExpr.widen
            defn.isFunctionType(w) || w.derivesFrom(defn.PartialFunctionClass) || iterator.exists(w.derivesFrom(_))
          }
          val changed =
            if (isScala(sym) && !qual.exists(q => !q.isType && runsCode(q.tpe)) && !args.exists(a => runsCode(a.tpe))) Nil
            else havoc()
          val res = unknown(result, sym.name.decode.show)
          val post = if (!sym.exists || isInit) Nil else ensures(sym, vs, res, ctx).flatten
          val lengths =
            if (rep != Obj || result != Obj || !sym.exists) Nil
            else if (isScala(sym) && hasFixedLength(t.tpe) && args.nonEmpty && repOf(args.head.tpe) == xt.Int32Type() && args.size <= 3 &&
                (isInit && sym.owner == defn.ArrayClass || sym.owner.is(ModuleClass) && Set("fill", "tabulate", "ofDim")(name)))
              Seq(same(length(res), xt.IfExpr(xt.LessThan(vs.head, int(0)).setPos(pos), int(0), vs.head).setPos(pos)))
            else lengthFacts(sym, recv.map(_ -> underlying(qual.get).tpe), args, t.tpe, res)
          seq(changed, assume(post ++ lengths, convert(res, result, rep)))
        }
      val checked = if (env.isSpec) value else checkAll(pre, what, seq(code.toSeq, value))
      if (isNothing(t.tpe) && !env.isSpec) seq(Seq(checked), end(rep)) else checked
    }
  }

  private def repOfResult(sym: Symbol, rep: xt.Type): xt.Type =
    if (!sym.exists || sym.isConstructor) rep else repOf(sym.info.finalResultType)

  /* ==== Units ==== */

  private def procedure(sym: Symbol, name: String, cls: Symbol, tree: tpd.Tree)(code: Env ?=> xt.Expr): Unit = {
    given pos: SourcePosition = tree.sourcePos
    val proc = new Procedure
    val shared = sharedVariables(tree)
    val self = xt.ValDef.fresh("this", Obj).setPos(pos)
    given env: Env = Env(Some(proc), shared = shared, thiss = List(cls -> self.toVariable),
      epoch = Some(self.toVariable)) // any value: only the later ones have to differ
    // The variables of the classes that enclose the method, which it uses through `this`
    new tpd.TreeTraverser {
      private def field(t: tpd.Tree, th: Symbol): Unit = {
        val s = t.symbol
        if (s.exists && isVariable(s) && s.owner.isClass && !proc.heap.contains((s, th)) && (th == cls || cls.ownersIterator.contains(th)))
          proc.heap((s, th)) = xt.ValDef.fresh(s.name.show, repOf(s.info.finalResultType)).setPos(pos)
      }
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match {
          case Trees.Select(th: tpd.This, _) => field(t, th.symbol)
          case id: tpd.Ident if id.symbol.exists && id.symbol.owner.isClass => tpd.desugarIdent(id) match {
            case Trees.Select(th: tpd.This, _) => field(id, th.symbol)
            case _ =>
          }
          case _ =>
        }
        traverseChildren(t)
      }
    }.traverse(tree)
    val before = checks
    val main = code
    val body = proc.heap.toSeq.foldRight(main) { case (((field, _), vd), b) => xt.LetVar(vd, anyValueOf(field), b).setPos(pos) }
    if (checks > before || vacuity) {
      val whole = seq(Seq(body), endCheck)
      // Each region is verified in a function of its own, where the others are not relevant
      val parts = None +: proc.regions.toSeq.map(Some(_))
      parts.foreach { region =>
        val part = simplify(select(whole, region, proc.regions))
        if (xt.exprOps.exists(isCheck)(part)) {
          val used = xt.exprOps.variablesOf(part)
          val params = (self +: proc.unknowns.toSeq).filter(vd => used(vd.toVariable))
          procedures += xt.exprOps.freshenSignature(new xt.FunDef(stainless.ast.SymbolIdentifier(name), Seq.empty, params,
            xt.UnitType(), part, Seq(xt.Wrapping)).setPos(pos))
        }
      }
    }
  }

  /** Stainless checks that the divisor is not zero. */
  private def divisor(op: xt.Expr => xt.Expr, by: xt.Expr): xt.Expr = {
    by match { case xt.BVLiteral(_, value, _) if value.nonEmpty => case _ => checks += 1 }
    op(by)
  }

  private lazy val vacuity = inoxCtx.options.findOptionOrDefault(frontend.optModularVacuity)

  private def endCheck(using pos: SourcePosition): xt.Expr =
    if (!vacuity) xt.UnitLiteral().setPos(pos)
    else xt.Assert(xt.BooleanLiteral(false).setPos(pos), Some("the end is unreachable"), xt.UnitLiteral().setPos(pos)).setPos(pos)

  /** The code `e` where only the region `region` runs, or none of `regions`, and only its conditions are checked. */
  private def select(e: xt.Expr, region: Option[xt.Variable], regions: LinkedHashSet[xt.Variable]): xt.Expr = {
    val enclosing = region.toList.flatMap(r => regionsAround(e, r, regions)).toSet
    class Selection(isChecked: Boolean) extends xt.ConcreteStainlessSelfTreeTransformer {
      override def transform(e: xt.Expr): xt.Expr = e match {
        case xt.IfExpr(v: xt.Variable, code, _) if regions.contains(v) =>
          if (region.contains(v)) new Selection(true).transform(code)
          else if (enclosing(v)) transform(code)
          else xt.UnitLiteral().copiedFrom(e)
        case xt.Assert(pred, msg, body) if !isChecked =>
          if (msg.contains("assert") || msg.contains("require")) xt.Assume(transform(pred), transform(body)).copiedFrom(e)
          else transform(body)
        case _ => super.transform(e)
      }
    }
    new Selection(region.isEmpty).transform(e)
  }

  private def regionsAround(e: xt.Expr, region: xt.Variable, regions: LinkedHashSet[xt.Variable]): Set[xt.Variable] = {
    val res = LinkedHashSet.empty[xt.Variable]
    xt.exprOps.preTraversal {
      case xt.IfExpr(v: xt.Variable, code, _) if v != region && regions.contains(v) &&
        xt.exprOps.exists { case xt.IfExpr(`region`, _, _) => true case _ => false } (code) => res += v
      case _ =>
    } (e)
    res.toSet
  }

  /** Removes the code whose value is not used, unless it is checked. */
  private def simplify(e: xt.Expr): xt.Expr = {
    val cleaned = live(e, Set.empty)._1
    xt.exprOps.postMap {
      case b @ xt.Block(es, last) =>
        val kept = es.filter(hasEffect)
        if (kept.size == es.size) None else Some(if (kept.isEmpty) last else xt.Block(kept, last).copiedFrom(b))
      case xt.IfExpr(c, xt.UnitLiteral(), u @ xt.UnitLiteral()) if !hasEffect(c) => Some(u)
      case _ => None
    } (cleaned)
  }

  private def hasEffect(e: xt.Expr): Boolean = xt.exprOps.exists {
    case _: xt.Assume => true
    case e => isKept(e)
  } (e)

  /** Expressions that are kept when their value is not used. The assumptions made for an unused value are not. */
  private def isCheck(e: xt.Expr): Boolean = e match {
    case _: xt.Assert | _: xt.Division | _: xt.Remainder => true // Stainless checks divisions itself
    case _ => false
  }

  private def isKept(e: xt.Expr): Boolean = isCheck(e) || e.isInstanceOf[xt.Assignment] || (e match {
    case xt.Assume(xt.BooleanLiteral(false), _) => true
    case _ => false
  })

  /** The code `e` without the assignments of variables that are not read afterwards. `after` are the variables that
    * are read after `e`; the result are those that are read from the start of `e`. */
  private def live(e: xt.Expr, after: Set[xt.Variable]): (xt.Expr, Set[xt.Variable]) = {
    def uses(e: xt.Expr): Set[xt.Variable] = xt.exprOps.variablesOf(e)
    def isUnused(e: xt.Expr) = !xt.exprOps.exists(isKept)(e)
    e match {
      case xt.Block(es, last) =>
        val (l, before) = live(last, after)
        val (kept, vars) = es.foldRight((List.empty[xt.Expr], before)) { case (e, (rest, after)) =>
          e match {
            case xt.Assignment(v, value) if !after(v) =>
              if (isUnused(value)) (rest, after)
              else { val (r, b) = live(value, after); (r :: rest, b) }
            case _ if isUnused(e) && !hasEffect(e) => (rest, after)
            case _ => val (r, b) = live(e, after); (r :: rest, b)
          }
        }
        (if (kept.isEmpty) l else xt.Block(kept, l).copiedFrom(e), vars)
      case xt.Assignment(v, value) =>
        val (r, before) = live(value, after - v)
        (if (after(v)) xt.Assignment(v, r).copiedFrom(e) else xt.Block(Seq(r), xt.UnitLiteral().copiedFrom(e)).copiedFrom(e), before)
      case xt.Let(vd, value, body) =>
        val (b, inBody) = live(body, after)
        // Code that is not reachable may still use it
        if (!uses(b)(vd.toVariable) && isUnused(value)) (b, inBody)
        else { val (r, before) = live(value, inBody - vd.toVariable); (xt.Let(vd, r, b).copiedFrom(e), before) }
      case xt.LetVar(vd, value, body) =>
        val (b, inBody) = live(body, after)
        if (!uses(b)(vd.toVariable) && isUnused(value)) (b, inBody)
        else { val (r, before) = live(value, inBody - vd.toVariable); (xt.LetVar(vd, r, b).copiedFrom(e), before) }
      case xt.IfExpr(c, t, f) =>
        val ((tt, inThen), (ff, inElse)) = (live(t, after), live(f, after))
        val (cc, before) = live(c, inThen ++ inElse)
        (xt.IfExpr(cc, tt, ff).copiedFrom(e), before)
      case xt.Assume(f @ xt.BooleanLiteral(false), body) => // the execution ends here
        (xt.Assume(f, if (isUnused(body)) body else live(body, Set.empty)._1).copiedFrom(e), uses(body))
      case xt.Assume(pred, body) =>
        val (b, inBody) = live(body, after)
        (xt.Assume(pred, b).copiedFrom(e), inBody ++ uses(pred))
      case xt.Assert(pred, msg, body) =>
        val (b, inBody) = live(body, after)
        (xt.Assert(pred, msg, b).copiedFrom(e), inBody ++ uses(pred))
      case _ => (e, after ++ uses(e))
    }
  }

  private def classDef(td: tpd.TypeDef): Unit = {
    val cls = td.symbol
    val impl = td.rhs.asInstanceOf[tpd.Template]
    if (annotationsOf(cls, "ignore").isEmpty && annotationsOf(cls, "extern").isEmpty) {
      procedure(cls, cls.name.show.stripSuffix("$") + "#init", cls, tpd.cpy.Template(impl)(body = impl.body.filter { case _: tpd.DefDef | _: tpd.TypeDef => false case _ => true }))(constructor(impl))
      impl.body.foreach {
        case dd: tpd.DefDef if !dd.rhs.isEmpty && !dd.symbol.is(Synthetic) && !dd.symbol.is(Accessor) && !dd.symbol.isConstructor =>
          if (annotationsOf(dd.symbol, "extern").isEmpty)
            procedure(dd.symbol, cls.name.show.stripSuffix("$") + "#" + dd.name.show, cls, dd)(method(dd))
        case inner: tpd.TypeDef if inner.isClassDef => classDef(inner)
        case _ =>
      }
    }
  }

  /** The functions that verify the definitions of a compilation unit. */
  def extract(tree: tpd.Tree): (Seq[xt.FunDef], Int) = {
    new tpd.TreeTraverser {
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match { case d: tpd.MemberDef => sourceTrees(d.symbol) = d; case _ => }
        traverseChildren(t)
      }
    }.traverse(tree)
    def rec(t: tpd.Tree): Unit = t match {
      case Trees.PackageDef(_, stats) => stats.foreach(rec)
      case td: tpd.TypeDef if td.isClassDef => classDef(td)
      case _ =>
    }
    rec(tree)
    (functions.values.toSeq ++ procedures, checks)
  }
}
