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

/** Extracts each method of a program as a verification problem of its own, for the classes that Stainless does not support (`--allow-unsupported`).
  *
  * The other extraction keeps the structure of the program, and rejects the code that Stainless can't reason about.
  * This one accepts any Scala code, and over-approximates what it does:
  *
  *  - A call checks the precondition of the method, and only knows the postcondition of its result. The result of a
  *    method that is not `@pure` differs at each call.
  *  - An object is an identity, on which the immutable fields and the `@pure` methods are uninterpreted functions.
  *    Those that can't be overridden, and only compute with such functions, are equal to their body.
  *  - A `var` of a class has any value that satisfies the invariant of the class after a call to unknown code, and each
  *    assignment is checked against it. This does not depend on which objects are aliased.
  *  - The body of a loop or of a closure is verified once, for any state and arguments. So are the variables that
  *    a closure captures, unless the method that takes it is `@immediate`.
  *  - The rest is an unknown value, after its subexpressions have been verified.
  *
  * What is verified thus holds in all executions, but there may be no proof of what holds. The contracts of the
  * methods of compiled dependencies are trusted. Termination, exceptions and `null` are not checked. Integers wrap
  * around, as they do on the JVM, without a warning.
  */
class ContractsExtraction(inoxCtx: inox.Context)(using override val dottyCtx: DottyContext) extends ASTExtractors {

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

  private def definitionOf(sym: Symbol): Option[tpd.Tree] = if (models.contains(sym)) models.get(sym) else if (isScala(sym)) None else sourceTrees.get(sym).orElse(
    try treeOf(sym) catch { case _: AssertionError | _: ClassCastException => None })

  /* ==== Models of libraries ==== */

  /** The traits of the program that are annotated with `@model`, by the class of a library that each one is about. */
  private lazy val modelTraits: LinkedHashMap[Symbol, Symbol] = {
    val res = LinkedHashMap.empty[Symbol, Symbol]
    topLevelClasses.filter(td => ContractsExtraction.isModel(td.symbol) && !td.symbol.is(ModuleClass)).foreach { td =>
      // The compiler adds `js.Object` to the parents of what extends a JavaScript trait
      val parents = td.symbol.info.parents.map(_.typeSymbol).filter(_ != defn.ObjectClass)
      // A final or sealed class can't be extended: it is the self type
      val self = Option(td.symbol.asClass.givenSelfType).filter(_.exists).map(_.classSymbol).filter(_.exists)
      val target = parents.find(nameOf(_) != "scala.scalajs.js.Object").orElse(parents.headOption).orElse(self)
        .getOrElse(modelError(td, "it has to extend the class that it is about, or to have it as its self type"))
      if (!td.symbol.is(Trait)) modelError(td, "it has to be a trait")
      if (res.contains(target)) modelError(td, s"${target.name.show} has another model")
      res(target) = td.symbol
    }
    res
  }

  private def topLevelClasses: List[tpd.TypeDef] = {
    def in(t: tpd.Tree): List[tpd.TypeDef] = t match {
      case pd: tpd.PackageDef => pd.stats.flatMap(in)
      case td: tpd.TypeDef if td.isClassDef => List(td)
      case _ => Nil
    }
    dottyCtx.run.nn.units.flatMap(u => in(u.tpdTree))
  }

  private def modelError(t: tpd.Tree, why: String): Nothing =
    inoxCtx.reporter.fatalError(dottyPosToInoxPos(t.sourcePos), s"This @model is not valid: $why")

  /** The contracts of the methods, constructors and fields of libraries, by method or field. That of a field is of reading it. */
  private def models: LinkedHashMap[Symbol, tpd.DefDef] = allModels._1

  /** The contracts of assigning the variables of libraries. */
  private def setters: LinkedHashMap[Symbol, tpd.DefDef] = allModels._2

  private lazy val allModels: (LinkedHashMap[Symbol, tpd.DefDef], LinkedHashMap[Symbol, tpd.DefDef]) = {
    val res = LinkedHashMap.empty[Symbol, tpd.DefDef]
    val assignments = LinkedHashMap.empty[Symbol, tpd.DefDef]
    val defs = topLevelClasses
    def methods(cls: Symbol) = defs.filter(_.symbol == cls).flatMap(_.rhs.asInstanceOf[tpd.Template].body).collect {
      case dd: tpd.DefDef if !dd.symbol.isConstructor && !dd.symbol.is(Synthetic) => dd
    }
    def sameTypes(a: Symbol, b: Symbol) = {
      val (as, bs) = (a.info.paramInfoss.flatten, b.info.paramInfoss.flatten)
      as.size == bs.size && as.zip(bs).forall(_ =:= _)
    }
    for ((target, model) <- modelTraits) {
      methods(model).foreach { dd =>
        if (!isPlaceholder(dd)) modelError(dd, "the body of its methods has to be AbstractMethodBody")
        dd.symbol.allOverriddenSymbols.toList.headOption match {
          case Some(m) if m.owner == target => res(m) = dd
          case Some(m) => modelError(dd, s"${m.name.show} is a method of ${m.owner.name.show}, whose model has to have its contract")
          case None => modelError(dd, s"${target.name.show} has no such method")
        }
      }
      if (model.companionModule.exists) methods(model.companionModule.moduleClass).foreach { dd =>
        if (!isPlaceholder(dd)) modelError(dd, "the body of its methods has to be AbstractMethodBody")
        val isInit = dd.symbol.name == nme.apply
        val candidates = if (isInit) target.info.decl(nme.CONSTRUCTOR).alternatives.map(_.symbol) else target.companionModule.info.member(dd.symbol.name).alternatives.map(_.symbol)
        candidates.filter(m => sameTypes(m, dd.symbol) && dd.symbol.info.finalResultType =:= (if (isInit) target.typeRef else m.info.finalResultType)) match {
          case List(m) => res(m) = dd
          case _ => fieldModel(target, dd)
        }
      }
    }
    // `def width(self: C): Int` and `def width_=(self: C, value: Int): Unit` are about the field `width` of C, and `def f(self: C, x: Int): Int`
    // about its method `f(x)`. No method can override a field, nor those of a JavaScript class
    def fieldModel(target: Symbol, dd: tpd.DefDef): Unit = {
      val name = dd.symbol.name.toString
      val (selfs, params) = dd.symbol.info.paramInfoss.flatten.splitAt(1)
      val result = dd.symbol.info.finalResultType
      // The types of the members of a generic class are not compared
      def same(as: List[Type], bs: List[Type]) = as.size == bs.size && (target.typeParams.nonEmpty || as.zip(bs).forall(_ =:= _))
      def members(name: String) = if (selfs.exists(_.classSymbol == target)) target.info.decls.toList.filter(m => m.isTerm && m.name.toString == name) else Nil
      val read = members(name).filter(m => if (isField(m)) params.isEmpty && same(List(m.info.widenExpr), List(result))
        else m.is(Method) && !m.isConstructor && same(formals(m) :+ m.info.finalResultType, params :+ result))
      val written = if (name.endsWith("_=")) members(name.stripSuffix("_=")).filter(m => isField(m) && m.is(Mutable) && same(List(m.info.widenExpr), params)) else Nil
      (read, written) match {
        case (List(m), Nil) =>
          if (isField(m) && m.is(Mutable) && Seq("pure", "stable").exists(annotationsIn(dd.symbol, _).nonEmpty)) modelError(dd, s"$name can be assigned")
          res(m) = dd
          withSelf += dd.symbol
        case (_, List(f)) => assignments(f) = dd
        case _ => modelError(dd, s"${target.name.show} has no such constructor, method or field")
      }
    }
    (res, assignments)
  }

  /** The models that have the object as their first parameter. */
  private val withSelf = LinkedHashSet.empty[Symbol]

  /** The parameters of `dd`, which has the contract of `sym`, with their values. */
  private def bindings(sym: Symbol, dd: tpd.DefDef, args: Seq[(xt.Expr, xt.Type)], ctx: Env): Option[(List[Symbol], Seq[(xt.Expr, xt.Type)])] = {
    val params = paramSymbols(dd)
    val all = if (withSelf(dd.symbol)) ctx.thiss.find((c, _) => c.derivesFrom(sym.owner)).map((_, self) => (self, Obj) +: args) else Some(args)
    all.filter(_.size == params.size).map(params -> _)
  }

  /** Whether `sym` is a property of a JavaScript object: it may give anything when it is read, whatever was assigned to it. */
  private def isProperty(sym: Symbol): Boolean = jsAny.exists && sym.exists && sym.owner.isClass && isField(sym) && sym.owner.derivesFrom(jsAny)
  private lazy val jsAny: Symbol = getClassIfDefined("scala.scalajs.js.Any")

  /** What `sym` returns: the instance for a constructor. */
  private def resultOf(sym: Symbol): Type = if (sym.isConstructor) sym.owner.typeRef else sym.info.finalResultType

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
    /** Identifies the state of all the objects: it changes when a field of a class may have. */
    val version = xt.ValDef.fresh("state", Obj)
    /** Identifies the elements of all the collections: it changes when those of a mutable one may have. */
    val contents = xt.ValDef.fresh("contents", Obj)
    /** Identifies the elements of all the arrays. */
    val elements = xt.ValDef.fresh("elements", Obj)
    /** The conditions of the regions. */
    val regions = LinkedHashSet.empty[xt.Variable]
    /** The relations between the variables in `heap`, with the class of `this`. */
    var relations = Seq.empty[(Relation, Symbol)]
    /** The fields that the procedure assigns. The relations of the others hold all along. */
    var assignedFields = Set.empty[Symbol]
    /** The classes that enclose the code. */
    var classes = List.empty[Symbol]
    /** The time that the results of the `@stable` methods depend on, for a `@changesStable` method. */
    var epoch = Option.empty[xt.ValDef]
  }

  /** A condition about the variable `sym` that depends on other variables, and thus not only on the value that is assigned.
    * `fields` are those of classes, with `sym` if it is one. There is no `sym` for the invariant of a loop.
    *
    * It may not hold in between the assignments of these variables, but has to when other code may run: before a call to
    * unknown code, and at the end of a method. For a local variable, it is an invariant of the loops. */
  private case class Relation(sym: Symbol, pred: tpd.Tree, fields: Set[Symbol])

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
    onReturn: Option[(xt.Expr, Type) => xt.Expr] = None,
    /** In specifications, the current values of the variables of `this`. */
    state: Map[Symbol, xt.Expr] = OrderedMap(),
    /** In specifications, the state that the variables of the other objects are read in. None where they can't be. */
    version: Option[xt.Expr] = None,
    /** The relations of the local variables with others. */
    relations: List[Relation] = Nil,
    /** Whether the code is that of a `@changesStable` method. */
    changesStable: Boolean = false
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

  /** The values of type Double that are bound to a converted integer. */
  private val fromInt = scala.collection.mutable.HashMap.empty[xt.Expr, xt.Variable]

  private def let(name: String, tpe: xt.Type, value: xt.Expr)(body: xt.Expr => xt.Expr)(using pos: SourcePosition): xt.Expr = value match {
    case _: xt.Variable | _: xt.Literal[?] => body(value)
    case xt.FunctionInvocation(id, tps, Seq(int)) if tpe == xt.FPType(11, 53) && id.name == "int32_to_float64" =>
      // It converts back to the same integer, which the solvers need not show. This one can't be a variable that is assigned
      val source = xt.ValDef.fresh("int", xt.Int32Type()).setPos(pos)
      val vd = xt.ValDef.fresh(name, tpe).setPos(pos)
      fromInt(vd.toVariable) = source.toVariable
      xt.Let(source, int, xt.Let(vd, xt.FunctionInvocation(id, tps, Seq(source.toVariable.setPos(pos))).setPos(pos), body(vd.toVariable.setPos(pos))).setPos(pos)).setPos(pos)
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
    if (hasAssignment(l) || hasAssignment(r)) ifThenElse(l, r, xt.BooleanLiteral(false).setPos(pos)) else xt.And(l, r).setPos(pos)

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
    case (_: xt.FPType, xt.BVType(_, 32)) if fromInt.contains(e) => fromInt(e)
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

  private def isModelled(sym: Symbol): Boolean = models.contains(sym)

  private def annotationsOf(sym: Symbol, name: String): List[tpd.Tree] =
    annotationsIn(sym, name) ++ (if (isModelled(sym)) annotationsIn(models(sym).symbol, name) else Nil)

  private def annotationsIn(sym: Symbol, name: String): List[tpd.Tree] =
    sym.annotations.filter(a => Seq("stainless.annotation.", "stainless.annotation.contracts.").exists(p => a.symbol.showFullName == p + name)).flatMap(a => a.arguments.headOption.orElse(Some(tpd.EmptyTree)))

  /** What the `require`s of a class or of a block say about their variables and fields, by the one that each conjunct is
    * about. Those of a class are its invariant. */
  private val classSpecs = LinkedHashMap.empty[Symbol, Map[Symbol, List[tpd.Tree]]]
  private val localSpecs = LinkedHashMap.empty[Symbol, List[tpd.Tree]]
  /** The invariants of the loops. */
  private val loopInvariants = new java.util.IdentityHashMap[tpd.Tree, List[tpd.Tree]]

  /** The variable or field that a condition is about: the first variable that it mentions, or else the first field. */
  private def subject(cond: tpd.Tree, isCandidate: Symbol => Boolean): Option[Symbol] = {
    val mentioned = LinkedHashSet.empty[Symbol]
    new tpd.TreeTraverser {
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match {
          case _: tpd.Ident if t.symbol.exists && isCandidate(t.symbol) => mentioned += t.symbol
          case Trees.Select(_: tpd.This, _) if t.symbol.exists && isCandidate(t.symbol) => mentioned += t.symbol
          case _ =>
        }
        traverseChildren(t)
      }
    }.traverse(cond)
    mentioned.find(isVariable(_)).orElse(mentioned.headOption)
  }

  private def isField(sym: Symbol): Boolean = sym.isTerm && (!sym.is(Method) || sym.is(Accessor)) && !sym.is(Module)

  private def specsIn(cls: Symbol): Map[Symbol, List[tpd.Tree]] = classSpecs.getOrElseUpdate(cls,
    if (!cls.isClass || isScala(cls)) OrderedMap()
    else (for {
      (cond, isErased) <- requiresIn(cls)
      about <- subject(cond, s => s.owner == cls && isField(s)).toList
      // `Predef.require` only checks the first value of a variable
      if isErased || !isVariable(about)
    } yield about -> cond).groupBy(_._1).map((s, conds) => s -> conds.map(_._2)).toSeq.toOrderedMap)

  /** What always holds of the variable or of the field `sym`: conditions where `sym` is its value. */
  private def fieldSpecs(sym: Symbol): List[tpd.Tree] =
    if (!sym.exists) Nil
    else if (sym.owner.isClass) { if (isField(sym)) specsIn(sym.owner).getOrElse(sym, Nil) else Nil }
    else localSpecs.getOrElse(sym, Nil)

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

  /** The function `f` may be called with the parameters `params` when `cond` holds:
    * `forall((x: A, y: B) => cond ==> f.pre(x, y))`. */
  private case class Callable(f: Symbol, params: List[Symbol], cond: tpd.Tree) {
    /** The conjuncts for these arguments: those that can't be expressed are None. */
    def apply(args: Seq[(xt.Expr, xt.Type)]): Seq[Option[xt.Expr]] =
      if (params.size != args.size) Seq(None)
      else conjuncts(cond).map(specify(_)(using bind(Env(None), params, args)))
    def isSameAs(that: Callable): Boolean =
      params.map(_.info.show) == that.params.map(_.info.show) && {
        val names = that.params.zip(params).toMap
        cond.show == that.cond.subst(that.params, params).show && names.nonEmpty
      }
  }

  private def stripped(t: tpd.Tree): tpd.Tree = t match {
    case Trees.Block(Nil, e) => stripped(e)
    case Trees.Inlined(_, Nil, e) => stripped(e)
    case Trees.Typed(e, _) => stripped(e)
    case _ => t
  }

  private def isOfStainless(sym: Symbol, name: String): Boolean =
    sym.exists && sym.name.decode.toString == name && nameOf(sym.owner).startsWith("stainless.lang")

  private object Callable {
    def unapply(t: tpd.Tree): Option[Callable] = stripped(t) match {
      case Trees.Apply(q, List(Function(params, body))) if isOfStainless(tpd.methPart(q).symbol, "forall") => stripped(body) match {
        case i @ Trees.Apply(Trees.Select(Trees.Apply(_, List(cond)), _), List(call)) if isOfStainless(i.symbol, "==>") => stripped(call) match {
          case c @ Trees.Apply(Trees.Select(Trees.Apply(_, List(f)), _), args) if isOfStainless(c.symbol, "pre") && args.map(_.symbol) == params.map(_.symbol) =>
            Some(Callable(f.symbol, params.map(_.symbol), cond))
          case _ => None
        }
        case _ => None
      }
      case _ => None
    }
  }

  /** The context of a specification, where the parameters of a method have the values `args`. */
  private def bind(ctx: Env, params: Seq[Symbol], args: Seq[(xt.Expr, xt.Type)]): Env =
    ctx.copy(proc = None, vals = ctx.vals ++ (params zip args).map { case (p, (e, rep)) =>
      p -> convert(e, rep, repOf(p.info))(using p.sourcePos)
    })

  private def specify(pred: tpd.Tree)(using Env): Option[xt.Expr] =
    try Some(tr(pred)) catch { case _: Unspecifiable => None }

  /** What the arguments of the calls of a parameter that is a function satisfy, which the `require`s of its method or of
    * its class say. */
  private def functionRequires(sym: Symbol): List[Callable] =
    if (!sym.exists || sym.is(Method) || !defn.isFunctionType(sym.info.widenExpr)) Nil
    else {
      val owner = if (sym.owner.isConstructor) sym.owner.owner else sym.owner
      if (owner.isClass) requiresIn(owner).collect { case (Callable(c), _) if c.f.name == sym.name => c }
      else if (!owner.is(Method)) Nil
      else {
        val index = owner.paramSymss.flatten.filter(_.isTerm).indexOf(sym)
        (owner +: owner.allOverriddenSymbols.toList).iterator.map(definitionOf(_) match {
          case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty => paramSymbols(dd).lift(index).toList.flatMap(p =>
            bodySpecs(dd.rhs)._1.flatMap(conjuncts).collect { case Callable(c) if c.f == p => c })
          case _ => Nil
        }).find(_.nonEmpty).getOrElse(Nil)
      }
    }

  private def isRequire(sym: Symbol): Boolean = sym.name.show == "require" && Set("scala.Predef", "stainless.lang.StaticChecks")(nameOf(sym.owner))
  /** Whether `t` is a `require` that doesn't run. */
  private def isErasedRequire(t: tpd.Tree): Boolean = t match {
    case t: tpd.Apply => isRequire(tpd.methPart(t).symbol) && nameOf(tpd.methPart(t).symbol.owner) == "stainless.lang.StaticChecks"
    case _ => false
  }

  /** The conjuncts of the `require`s in the body of the class `cls`, and whether they don't run. */
  private def requiresIn(cls: Symbol): List[(tpd.Tree, Boolean)] = definitionOf(cls) match {
    case Some(td: tpd.TypeDef) if td.isClassDef =>
      td.rhs.asInstanceOf[tpd.Template].body.collect { case t: tpd.Apply if isRequire(tpd.methPart(t).symbol) => t }.
        flatMap(t => conjuncts(t.args.head).map(_ -> isErasedRequire(t)))
    case _ => Nil
  }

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
    // As compiled for the regular builds, where it is an extension method
    case Trees.Apply(Trees.Apply(q, List(body)), List(post @ Function(List(_), _))) if isOfStainless(tpd.methPart(q).symbol, "ensuring") =>
      val (reqs, posts, b) = bodySpecs(body)
      (reqs, posts :+ post, b)
    case _ => (Nil, Nil, rhs)
  }

  private def paramSymbols(dd: tpd.DefDef): List[Symbol] = dd.termParamss.flatten.map(_.symbol)

  /** The preconditions of `sym`, whose arguments have the types of its parameters. */
  private def requires(sym: Symbol, args0: Seq[xt.Expr], ctx: Env): Seq[Option[xt.Expr]] = {
    val args = args0 zip formals(sym).map(repOf)
    def own(s: Symbol): Seq[Option[xt.Expr]] =
      definitionOf(s) match {
        case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty => bindings(s, dd, args, ctx).toList.flatMap { (params, values) =>
          bodySpecs(dd.rhs)._1.flatMap(conjuncts).filter(Callable.unapply(_).isEmpty).map(specify(_)(using bind(ctx, params, values)))
        }
        case _ => Nil
      }
    (sym +: sym.allOverriddenSymbols.toList).iterator.map(own).find(_.nonEmpty).getOrElse(Nil)
  }

  /** The postconditions of `sym` and of the methods that it overrides. */
  private def ensures(sym: Symbol, args0: Seq[xt.Expr], res0: xt.Expr, ctx: Env, inherited: Boolean = true): Seq[Option[xt.Expr]] = {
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
    val res = (res0, repOf(resultOf(sym)))
    (sym +: (if (inherited) sym.allOverriddenSymbols.toList else Nil)).flatMap { s =>
      fieldSpecs(s).map(specify(_)(using bind(ctx, Seq(s), Seq(res)))) ++ (definitionOf(s) match {
        case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty => bindings(s, dd, args, ctx).toList.flatMap { (params, values) =>
          bodySpecs(dd.rhs)._2.flatMap {
            case Function(List(r), body) => conjuncts(body).map(specify(_)(using bind(ctx, r.symbol :: params, res +: values)))
            case _ => Nil
          }
        }
        case _ => Nil
      })
    }
  }

  private def formals(sym: Symbol): List[Type] = sym.info.paramInfoss.flatten

  /* ==== Pure functions ==== */

  private val transparent = LinkedHashMap.empty[Symbol, Boolean]

  private def isVariable(sym: Symbol): Boolean = (sym.is(Mutable) && !sym.is(Method) || sym.is(Mutable) && sym.is(Accessor)) && !isProperty(sym)

  /** Whether `sym` can't be overridden, and only depends on immutable values: it is then equal to its body. */
  private def isTransparent(sym: Symbol): Boolean = transparent.getOrElse(sym, {
    transparent(sym) = false // recursive functions are not
    transparent(sym) = isFinal(sym) && (isTimeless(sym) || hasPureBody(sym, anyEpoch(sym)))
    transparent(sym)
  })

  private def isFinal(sym: Symbol): Boolean =
    sym.is(Private) || sym.isEffectivelyFinal || sym.owner.is(ModuleClass) || sym.owner.isTerm || sym.is(Synthetic) ||
      sym.name.is(NameKinds.DefaultGetterName) // we ignore that an override may change the default arguments

  /** Whether the result of `sym` is an expression of its arguments and of other pure functions. */
  private def hasPureBody(sym: Symbol, epoch: Option[xt.Expr]): Boolean = body(sym).exists { (params, rhs) =>
    given SourcePosition = rhs.sourcePos
    val vals = params.map(p => p -> (xt.ValDef.fresh(p.name.show, repOf(p.info)).toVariable: xt.Expr))
    val thiss = if (sym.owner.isClass) List(sym.owner -> (xt.ValDef.fresh("this", Obj).toVariable: xt.Expr)) else Nil
    try { tr(rhs)(using Env(None, vals = vals.toOrderedMap, thiss = thiss, epoch = epoch)); true } catch { case _: Unspecifiable => false }
  }

  private def body(sym: Symbol): Option[(List[Symbol], tpd.Tree)] =
    if (isScala(sym) || isModelled(sym) || isVariable(sym) || isProperty(sym) || sym.isConstructor || annotationsOf(sym, "extern").nonEmpty) None
    else definitionOf(sym) match {
      case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty => Some((paramSymbols(dd), bodySpecs(dd.rhs)._3))
      case Some(vd: tpd.ValDef) if !vd.rhs.isEmpty => Some((Nil, vd.rhs))
      case _ => None
    }

  /** Whether the result of the pure method `sym` may differ later, for instance in the next frame of a game. */
  private def hasEpoch(sym: Symbol): Boolean = !isStable(sym) && !isTimeless(sym) && !isConstant(sym)

  /** The model of a library says `@pure` for what never changes, and `@stable` for the rest. A final method that is
    * `@pure` and `@extern` never changes either: its body is not looked at, so nothing else would tell. */
  private def isConstant(sym: Symbol): Boolean =
    (sym +: sym.allOverriddenSymbols.toList).exists(s => isModelled(s) && annotationsOf(s, "pure").nonEmpty) ||
      isFinal(sym) && Seq("pure", "extern").forall(annotationsOf(sym, _).nonEmpty)

  private def anyEpoch(sym: Symbol): Option[xt.Expr] = Option.when(hasEpoch(sym))(xt.ValDef.fresh("epoch", Obj).toVariable)

  private val timeless = LinkedHashMap.empty[Symbol, Boolean]

  /** Whether the result of the method `sym`, which can't be overridden, only depends on its arguments and on immutable fields. */
  private def isTimeless(sym: Symbol): Boolean = timeless.getOrElse(sym, {
    timeless(sym) = false // recursive functions are not
    timeless(sym) = isFinal(sym) && hasPureBody(sym, None)
    timeless(sym)
  })

  private def isStable(sym: Symbol): Boolean =
    nameOf(sym) == "java.nio.ByteOrder.nativeOrder" || !isProperty(sym) && (
    !isVariable(sym) && !sym.is(Method) || sym.is(StableRealizable) && !isVariable(sym) || sym.is(ParamAccessor) && !sym.is(Mutable) || sym.is(CaseAccessor) && !sym.is(Mutable))

  private def isPure(sym: Symbol): Boolean = isStable(sym) || !isVariable(sym) && (isAnnotated(sym, "pure") || isAnnotated(sym, "stable")) || isTransparent(sym)

  private def classesIn(tpe: Type): List[Symbol] = tpe.widenExpr.widen.dealias match {
    case t: TypeRef if !t.symbol.isClass => classesIn(t.info.hiBound)
    case t => t.classSymbols
  }

  /** The members of the classes of the program that implement the `@pure` or `@stable` method that has this symbol, and tell
    * more than it does about its result: a contract, or an immutable value. */
  private lazy val implementations: Map[Symbol, List[Symbol]] = {
    val res = LinkedHashMap.empty[Symbol, List[Symbol]]
    def in(td: tpd.TypeDef): Unit = td.rhs match {
      case impl: tpd.Template => impl.body.foreach {
        case inner: tpd.TypeDef => in(inner)
        case d: (tpd.ValDef | tpd.DefDef) if !d.symbol.is(Synthetic) && !isVariable(d.symbol) && !td.symbol.is(ModuleClass) && !ContractsExtraction.isModel(td.symbol) =>
          val sym = d.symbol
          val overridden = sym.allOverriddenSymbols.toList.filter(s => !isScala(s) && isPure(s) && hasEpoch(s)).lastOption
          val hasContract = d match { case dd: tpd.DefDef => bodySpecs(dd.rhs)._2.nonEmpty case _ => fieldSpecs(sym).nonEmpty }
          overridden.filter(s => (!hasEpoch(sym) || hasContract) && !isPlaceholder(sym) && formals(s).map(repOf) == formals(sym).map(repOf) && repOf(resultOf(s)) == repOf(resultOf(sym)))
            .foreach(s => res(s) = res.getOrElse(s, Nil) :+ sym)
        case _ =>
      }
      case _ =>
    }
    topLevelClasses.foreach(in)
    res.toSeq.toOrderedMap
  }
  private lazy val implementing: Set[Symbol] = implementations.values.flatten.map(_.owner).toSet

  /** What the members of the classes of the program that implement `sym` tell about its result `res` for `self`, if it is an
    * instance of these classes. */
  private def implementationFacts(sym: Symbol, self: xt.Expr, args: Seq[xt.Expr], res: xt.Expr, ctx: Env)(using pos: SourcePosition): Seq[xt.Expr] =
    implementations.getOrElse(sym, Nil).flatMap { m =>
      val inside = ctx.copy(thiss = List(m.owner -> self))
      val value = if (hasEpoch(m)) Nil else Seq(same(res, applyPure(m, self, args, repOf(resultOf(m)))(using inside)))
      val pre = requires(m, args, inside)
      val post = value ++ ensures(m, args, res, inside, inherited = false).flatten
      if (post.isEmpty || pre.contains(None)) Nil
      else Seq(xt.Implies(and(isInstance(m.owner, self) +: pre.flatten), and(post)).setPos(pos))
    }

  private def hasReceiver(sym: Symbol): Boolean = sym.owner.isClass && !sym.isConstructor

  /** The function for the pure method or the immutable field `sym`, or the first one that it overrides. */
  private def pureFunction(sym0: Symbol)(using pos: SourcePosition): (xt.FunDef, Symbol) = {
    val sym = if (isTransparent(sym0)) sym0 else sym0.allOverriddenSymbols.toList.filter(s => isPure(s) && hasEpoch(s) == hasEpoch(sym0)).lastOption.getOrElse(sym0)
    val hasThis = hasReceiver(sym)
    val withEpoch = hasEpoch(sym)
    val result = resultOf(sym)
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
        if (sym.is(ParamAccessor) && !sym.is(Mutable)) constructorRequires(sym.owner).filterNot(fieldSpecs(sym).contains(_)).map(specify(_)(using ctx)).flatten
        else Nil
      val contract =
        if (pre.contains(None) || post.isEmpty) Nil // what the method requires is unknown
        else if (pre.isEmpty) post
        else Seq(xt.Implies(and(pre.flatten), and(post)).setPos(pos))
      contract ++ definition ++ outer ++ inv ++ initialFacts(sym, res, ctx) ++ (if (hasThis) implementationFacts(sym, xs.head, args, res, ctx) else Nil)
    }
    (fd, sym)
  }

  /** The value of the pure method or of the immutable field `sym`, whose arguments have the types of its parameters. */
  private def applyPure(sym: Symbol, receiver: => xt.Expr, args: Seq[xt.Expr], rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = {
    // A constant is better known to the solver than a function that is equal to it
    constantOf(sym) match {
      case Some(c) => return convert(literal(c), repOf(c.tpe), rep)
      case None =>
    }
    val (fd, target) = pureFunction(sym)
    val time = if (hasEpoch(target)) Seq(env.epoch.getOrElse(throw new Unspecifiable)) else Nil
    val values = (args zip (formals(sym) zip formals(target))).map { case (e, (from, to)) => convert(e, repOf(from), repOf(to)) }
    if (target == sym || env.isSpec || !hasReceiver(target))
      convert(apply(fd, (if (hasReceiver(target)) Seq(receiver) else Nil) ++ time ++ values), fd.returnType, rep)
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

  /** The number or boolean that the immutable field `sym` always has. */
  private def constantOf(sym: Symbol): Option[Constant] =
    if (sym.is(Method) && !sym.is(StableRealizable) || sym.is(Lazy) || !isTransparent(sym)) None
    else {
      def of(t: tpd.Tree): Option[Constant] = t match {
        case Trees.Typed(e, _) => of(e)
        case Trees.Literal(c) if (c.isNumeric || c.tag == BooleanTag) && repOf(c.tpe) == repOf(sym.info.finalResultType) => Some(c)
        case _ => None
      }
      body(sym).filter(_._1.isEmpty).flatMap((_, rhs) => of(rhs))
    }

  private def same(a: xt.Expr, b: xt.Expr)(using pos: SourcePosition): xt.Expr = xt.Equals(a, b).setPos(pos)

  /** The length of the array or sequence that this call creates. */
  private def createdLength(t: tpd.Tree)(using env: Env, pos: SourcePosition): Option[xt.Expr] = {
    val sym = tpd.methPart(t).symbol
    val args = tpd.termArgss(t).flatten
    val name = sym.name.decode.toString
    def ofInt(n: tpd.Tree): Option[xt.Expr] =
      if (repOf(n.tpe) != xt.Int32Type()) None
      else specify(n)(using if (env.isSpec) env else env.copy(proc = None)).map(l =>
        xt.IfExpr(xt.LessThan(l, int(0)).setPos(pos), int(0), l).setPos(pos))
    def literal(t: tpd.Tree): Option[Int] = t match {
      case Trees.Typed(e, _) => literal(e)
      case Trees.SeqLiteral(es, _) => Some(es.size)
      case _ => None
    }
    if (!sym.exists || !hasFixedLength(t.tpe)) None
    else if (sym.isConstructor && sym.owner == defn.ArrayClass && args.size == 1) ofInt(args.head)
    else if (nameOf(sym.owner) == "java.util.Arrays" && name == "copyOf" && args.size == 2) ofInt(args(1))
    else if (!isScala(sym) || !sym.owner.is(ModuleClass)) None
    else (name, args) match {
      case ("fill" | "tabulate", n :: _) if sym.info.paramInfoss.exists(_.size == 1) && !t.tpe.widen.argInfos.exists(a => a.derivesFrom(defn.ArrayClass) && name == "ofDim") => ofInt(n)
      case ("empty", _) => Some(int(0))
      case ("apply", elems :: _) if literal(elems).isDefined => literal(elems).map(int(_))
      case ("apply", List(_, rest)) if sym.owner == defn.ArrayModuleClass => literal(rest).map(n => int(n + 1))
      case _ => None
    }
  }

  /** The number of cases of an enumeration. */
  private def casesOf(cls: Symbol): Option[Int] =
    if (!cls.exists || !cls.isClass || !cls.is(Enum) || cls.is(ModuleClass) || isScala(cls)) None
    else Some(cls.children.size).filter(_ > 0)

  /** The array `values` of an enumeration, which is a new one each time, of the same length. */
  private def enumValues(cls: Symbol)(using pos: SourcePosition): xt.FunDef =
    function(cls, "values_" + nameOf(cls), Nil, Obj)((_, res) => Seq(same(length(res), int(casesOf(cls).get))))

  private val inferring = LinkedHashSet.empty[Symbol]

  /** What is known of the value `res` of the expression `t`, whatever the state is. `locals` are the local values. */
  private def factsOf(t: tpd.Tree, res: xt.Expr, locals: Map[Symbol, tpd.Tree])(using env: Env, pos: SourcePosition): Seq[xt.Expr] = t match {
    case Trees.Typed(e, _) => factsOf(e, res, locals)
    case Trees.NamedArg(_, e) => factsOf(e, res, locals)
    case Trees.Inlined(_, Nil, e) => factsOf(e, res, locals)
    case Trees.Block(stats, e) =>
      factsOf(e, res, locals ++ stats.collect { case vd: tpd.ValDef if !vd.symbol.is(Mutable) && !vd.symbol.is(Lazy) => vd.symbol -> vd.rhs })
    case id: tpd.Ident if locals.contains(id.symbol) => factsOf(locals(id.symbol), res, locals - id.symbol)
    case Trees.Select(q, _) if t.symbol.exists && !t.symbol.is(Method) && isStable(t.symbol) && hasFixedLength(t.tpe) =>
      ensures(t.symbol, Nil, res, Env(None, thiss = specify(q).toList.map(v => t.symbol.owner -> convert(v, repOf(q.tpe), Obj)))).flatten
    case _: tpd.Apply | _: tpd.TypeApply | _: tpd.Select | _: tpd.Ident
        if tpd.methPart(t).symbol.is(Method) && repOf(t.tpe) == repOf(tpd.methPart(t).symbol.info.finalResultType) && res.asInstanceOf[xt.Variable].tpe == repOf(t.tpe) =>
      val sym = tpd.methPart(t).symbol
      val created = createdLength(t).map(same(length(res), _)).toSeq ++ (tpd.methPart(t) match {
        // `xs.map(f)`
        case Trees.Select(q, _) if isScala(sym) && sameLength(sym.name.decode.toString) && hasFixedLength(t.tpe) && hasFixedLength(underlying(q).tpe) =>
          specify(underlying(q)).toSeq.map(xs => same(length(res), length(xs)))
        case _ => Nil
      })
      if (created.nonEmpty || isScala(sym) || sym.isConstructor) created
      else {
        // The contract of the method, where it does not depend on the state
        val receiver = tpd.methPart(t) match { case Trees.Select(q, _) => specify(q).map(convert(_, repOf(q.tpe), Obj)) case _ => None }
        val args = tpd.termArgss(t).flatten.map(specify(_))
        val contract =
          if (args.contains(None)) Nil
          else {
            val types = formals(sym)
            val vs = args.flatten.zip(tpd.termArgss(t).flatten).zip(types).map { case ((v, a), f) => convert(v, repOf(a.tpe), repOf(f)) }
            val ctx = Env(None, thiss = receiver.toList.map(sym.owner -> _))
            if (types.size != vs.size || requires(sym, vs, ctx).contains(None)) Nil
            else ensures(sym, vs, res, ctx).flatten
          }
        contract ++ resultFacts(sym, res)
      }
    case _ => Nil
  }

  /** What the body of `sym`, which can't be overridden, tells about its result, for the length of what it returns. */
  private def resultFacts(sym: Symbol, res: xt.Expr)(using pos: SourcePosition): Seq[xt.Expr] =
    if (!sym.is(Method) || !isFinal(sym) || !hasFixedLength(sym.info.finalResultType) || inferring.contains(sym)) Nil
    else body(sym) match {
      case Some((_, rhs)) if !rhs.existsSubTree(_.isInstanceOf[Trees.Return[?]]) =>
        inferring += sym
        try factsOf(rhs, res, OrderedMap())(using Env(None)) finally inferring -= sym
      case _ => Nil
    }

  /** What the initial value of an immutable field tells about it. */
  private def initialFacts(sym: Symbol, res: xt.Expr, ctx: Env)(using pos: SourcePosition): Seq[xt.Expr] =
    if (sym.is(Method) || sym.is(ParamAccessor) || sym.is(Lazy) || !sym.owner.isClass || !(isFinal(sym) || sym.owner.is(Final)) || isTransparent(sym)) Nil
    else body(sym).toSeq.flatMap((_, rhs) => factsOf(rhs, res, OrderedMap())(using ctx))

  private def outerFunction(cls: Symbol)(using SourcePosition): xt.FunDef =
    function(cls, "outer_" + cls.name.show, Seq(Obj), Obj)((_, _) => Seq.empty)

  /** The objects differ from each other. */
  private val modules = LinkedHashMap.empty[Symbol, Int]
  private lazy val objectNumber = function(NoSymbol, "object_number", Seq(Obj), Obj)((_, _) => Seq.empty)(using util.NoSourcePosition)

  private def moduleValue(sym: Symbol)(using pos: SourcePosition): xt.Expr = {
    val number = modules.getOrElseUpdate(if (sym.is(ModuleVal)) sym.moduleClass else sym, modules.size)
    apply(function(sym, "object_" + sym.name.show, Seq.empty, Obj)((_, res) =>
      same(apply(objectNumber, Seq(res)), xt.IntegerLiteral(number).setPos(pos)) +: (
        if (nameOf(sym) == "scala.None") Seq(xt.Not(isDefined(res)).setPos(pos))
        else if (isNil(sym)) Seq(same(length(res), int(0)))
        else Seq.empty)), Seq.empty)
  }

  private def isNil(sym: Symbol): Boolean = nameOf(sym) == "scala.collection.immutable.Nil"

  private def thisValue(cls0: Symbol)(using env: Env, pos: SourcePosition): xt.Expr = {
    val cls = modelTraits.collectFirst { case (target, `cls0`) => target }.getOrElse(cls0)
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

  /** What holds of the variable `sym` of `self`, or of `this`, whatever the other variables. */
  private def invariant(sym: Symbol, value: xt.Expr, self: Option[xt.Expr] = None)(using env: Env): Seq[Option[xt.Expr]] = {
    val thiss = if (self.isDefined) List(sym.owner -> self.get) else if (sym.owner.isClass) env.thiss.filter(_._1.derivesFrom(sym.owner)).take(1).map(sym.owner -> _._2) ++ env.thiss else env.thiss
    // Those of a local variable may refer to the values in scope
    (sym +: sym.allOverriddenSymbols.toList).flatMap(s => fieldSpecs(s).filter(c => (variablesIn(c) - s).isEmpty).map { c =>
      specify(c)(using env.copy(proc = None, vals = env.vals + (s -> convert(value, repOf(sym.info.finalResultType), repOf(s.info.finalResultType))(using c.sourcePos)), thiss = thiss, epoch = None))
    } ++ inheritedContract(s, convert(value, repOf(sym.info.finalResultType), repOf(s.info.finalResultType))(using sym.sourcePos), thiss))
  }

  /** What the contract of the method `method`, which a field implements, says about the value of the field, at any time. */
  private def inheritedContract(method: Symbol, value: xt.Expr, thiss: List[(Symbol, xt.Expr)])(using env: Env): Seq[Option[xt.Expr]] =
    if (!method.is(Method) || method.is(Accessor)) Nil
    else definitionOf(method) match {
      case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty && paramSymbols(dd).isEmpty =>
        given SourcePosition = dd.sourcePos
        val posts = bodySpecs(dd.rhs)._2
        if (posts.isEmpty) Nil
        else {
          val epoch = if (env.isSpec) None else Some(unknown(Obj, "epoch"))
          posts.flatMap {
            case Function(List(r), body) => conjuncts(body).map(specify(_)(using env.copy(proc = None, vals = env.vals + (r.symbol -> value), thiss = thiss, epoch = epoch)))
            case _ => Nil
          }
        }
      case _ => Nil
    }

  /** The variables that a specification depends on: local ones, and those of `this`. */
  private def variablesIn(t: tpd.Tree): Set[Symbol] = {
    val res = LinkedHashSet.empty[Symbol]
    new tpd.TreeTraverser {
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match {
          case id: tpd.Ident if id.symbol.exists && isVariable(id.symbol) => res += id.symbol
          case Trees.Select(_: tpd.This, _) if isVariable(t.symbol) => res += t.symbol
          case _ =>
        }
        traverseChildren(t)
      }
    }.traverse(t)
    res.toOrderedSet
  }

  private def relationsOf(sym: Symbol): List[Relation] = fieldSpecs(sym).flatMap { c =>
    val vars = variablesIn(c)
    Option.when((vars - sym).nonEmpty)(Relation(sym, c, (vars + sym).filter(_.owner.isClass)))
  }

  private val classRelations = LinkedHashMap.empty[Symbol, List[Relation]]

  /** The relations between the variables of `cls` and of its parents. */
  private def relationsIn(cls: Symbol): List[Relation] = classRelations.getOrElseUpdate(cls,
    cls.asClass.baseClasses.filterNot(isScala(_)).flatMap(_.info.decls.toList.filter(isVariable(_)).flatMap(relationsOf(_))))

  /** The current values of the variables of `this`, or of the instance of the enclosing class `cls`. */
  private def stateOf(cls: Symbol => Boolean)(using env: Env): Map[Symbol, xt.Expr] =
    env.proc.toSeq.flatMap(_.heap.toSeq).collect { case ((field, th), vd) if cls(th) => field -> (vd.toVariable: xt.Expr) }
      .groupBy(_._1).toSeq.collect { case (_, Seq(one)) => one }.toOrderedMap

  private def currentValue(r: Relation, state: Map[Symbol, xt.Expr])(using env: Env): Option[xt.Expr] =
    if (r.sym.owner.isClass) state.get(r.sym) else env.vars.get(r.sym)

  private def specified(r: Relation, th: Symbol => Boolean)(using env: Env, pos: SourcePosition): Option[xt.Expr] = {
    val state = stateOf(th)
    if (!r.sym.exists) specify(r.pred)(using env.copy(proc = None, epoch = None, state = state))
    else currentValue(r, state).flatMap { v =>
      specify(r.pred)(using env.copy(proc = None, epoch = None, state = state, vals = env.vals + (r.sym -> v)))
    }
  }

  private def relationsHere(withLocals: Boolean, toCheck: Boolean)(using env: Env, pos: SourcePosition): Seq[(Relation, Option[xt.Expr])] = {
    val fields = env.proc.toSeq.flatMap(p => p.relations.filter((r, _) => !toCheck || r.fields.exists(p.assignedFields)))
    fields.map((r, th) => r -> specified(r, _ == th)) ++ (if (withLocals) env.relations.map(r => r -> specified(r, _ => true)) else Nil)
  }

  private def checkRelations(withLocals: Boolean)(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    if (env.isSpec) Nil
    else relationsHere(withLocals, toCheck = true).map((r, p) => checkAll(Seq(p), if (r.sym.exists) s"invariant of ${r.sym.name.show}" else "loop invariant", xt.UnitLiteral().setPos(pos)))

  private def assumeRelations(withLocals: Boolean)(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    relationsHere(withLocals, toCheck = false).flatMap(_._2).map(p => xt.Assume(p, xt.UnitLiteral().setPos(pos)).setPos(pos))

  /** Unknown code runs, which keeps the relations of the fields. */
  private def unknownCode()(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    checkRelations(withLocals = false) ++ havoc() ++ assumeRelations(withLocals = false)

  /** The start of any iteration of a loop that runs `ts`. Each one has to end with `checkRelations(withLocals = true)`. */
  private def loopHead(ts: Seq[tpd.Tree])(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    checkRelations(withLocals = true) ++ (if (ts.forall(isQuiet(_, NoSymbol))) newContents() else havoc()) ++ havocLocals(ts) ++ assumeRelations(withLocals = true)

  private def anyValueOf(sym: Symbol)(using env: Env, pos: SourcePosition): xt.Expr = {
    val v = unknown(repOf(sym.info), sym.name.show)
    assume(invariant(sym, v).flatten, v)
  }

  /** The variable `sym` of the object `obj`, in the state `version`. */
  private def fieldAt(sym: Symbol, obj: xt.Expr, version: xt.Expr)(using pos: SourcePosition): xt.Expr = {
    val rep = repOf(sym.info.finalResultType)
    apply(function(sym, "field_" + nameOf(sym), Seq(Obj, Obj), rep)((xs, res) =>
      invariant(sym, res, Some(xs.head))(using Env(None)).flatten), Seq(obj, version))
  }

  /** The variable `sym` of the value of `q`, now. */
  private def readField(q: tpd.Tree, sym: Symbol)(using env: Env, pos: SourcePosition): xt.Expr =
    let("object", Obj, convert(tr(q), repOf(q.tpe), Obj)) { obj =>
      assume(relationsOfOther(sym.owner, Set(sym), obj), fieldAt(sym, obj, env.proc.get.version.toVariable.setPos(pos)))
    }

  /** The relations of these variables of the object `obj`, of the class `cls`. They hold for another object, but may not
    * for `this`: there are none if `obj` may be this object. */
  private def relationsOfOther(cls: Symbol, fields: Symbol => Boolean, obj: xt.Expr)(using env: Env, pos: SourcePosition): Seq[xt.Expr] = {
    val proc = env.proc.get
    val now = proc.version.toVariable.setPos(pos)
    def mayBeThis(owner: Symbol) = env.thiss.exists(_._1.derivesFrom(owner)) || proc.classes.exists(_.derivesFrom(owner))
    if (!cls.isClass) Nil
    else relationsIn(cls).filter(r => r.fields.exists(fields) && !mayBeThis(r.sym.owner)).flatMap { r =>
      specify(r.pred)(using Env(None, thiss = List(r.sym.owner -> obj), version = Some(now),
        vals = OrderedMap(r.sym -> fieldAt(r.sym, obj, now))))
    }
  }

  private def checkInvariant(sym: Symbol, value: xt.Expr, self: Option[xt.Expr] = None)(using env: Env, pos: SourcePosition): xt.Expr =
    let("value", repOf(sym.info), value)(v => checkAll(invariant(sym, v, self), s"invariant of ${sym.name.show}", v))

  private def checkAll(preds: Seq[Option[xt.Expr]], what: String, body: xt.Expr)(using SourcePosition): xt.Expr =
    preds.foldRight(body) {
      case (Some(p), b) => check(p, what, b)
      case (None, b) => check(xt.BooleanLiteral(false).setPos(summon[SourcePosition]), what + " (it depends on the state)", b)
    }

  /** Unknown code may have changed the fields of `this` that satisfy `p`, and the local variables that are shared with
    * code that may run later. */
  private def havoc(p: Symbol => Boolean = _ => true)(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    env.proc.toSeq.flatMap(_.heap.toSeq).collect { case ((field, _), vd) if p(field) => xt.Assignment(vd.toVariable, anyValueOf(field)).setPos(pos) } ++
      env.vars.toSeq.collect { case (sym, v) if env.shared(sym) && p(sym) => xt.Assignment(v, anyValueOf(sym)).setPos(pos) } ++ newState()

  private def newState()(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    env.proc.toSeq.map(p => xt.Assignment(p.version.toVariable, unknown(Obj, "state")).setPos(pos)) ++ newContents()

  private def newContents()(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    env.proc.toSeq.map(p => xt.Assignment(p.contents.toVariable, unknown(Obj, "contents")).setPos(pos)) ++ newElements()

  private def newElements()(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    env.proc.toSeq.map(p => xt.Assignment(p.elements.toVariable, unknown(Obj, "elements")).setPos(pos)) ++ newEpoch()

  /** The results of the `@stable` methods may have changed. */
  private def newEpoch()(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    env.proc.toSeq.flatMap(_.epoch).map(e => xt.Assignment(e.toVariable, unknown(Obj, "epoch")).setPos(pos))

  /** The element `i` of `xs`, now. */
  private def elementAt(xs: xt.Expr, i: xt.Expr, isArray: Boolean, rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr =
    if (isArray) apply(function(NoSymbol, "element_" + repName(rep), Seq(Obj, xt.Int32Type(), Obj), rep)((_, _) => Seq.empty), Seq(xs, i, env.proc.get.elements.toVariable.setPos(pos)))
    else apply(function(NoSymbol, "item_" + repName(rep), Seq(Obj, xt.Int32Type()), rep)((_, _) => Seq.empty), Seq(xs, i))

  /** The size, now, of the value `xs` of a collection that may be mutable. */
  private def sizeNow(xs: xt.Expr)(using env: Env, pos: SourcePosition): xt.Expr =
    apply(function(NoSymbol, "size", Seq(Obj, Obj), xt.Int32Type())((_, res) => Seq(xt.LessEquals(int(0), res).setPos(pos))),
      Seq(xs, env.proc.get.contents.toVariable.setPos(pos)))

  private lazy val iterable = requiredClass("scala.collection.Iterable")
  private def hasSize(t: tpd.Tree)(using env: Env): Boolean =
    !env.isSpec && t.tpe.widenExpr.widen.derivesFrom(iterable) && repOf(t.tpe) == Obj && !isCode(t.tpe, "size")

  /** The methods of the collections that change none. */
  private val readers = Set("size", "length", "isEmpty", "nonEmpty", "apply", "contains", "head", "last", "headOption", "lastOption",
    "get", "indexWhere", "indexOf", "lastIndexWhere", "lastIndexOf", "exists", "forall", "find", "foreach", "indices")

  /** The methods of the collections that keep the elements they are given, and run nothing of them: these may be functions. */
  private val storers = Set("::", ":+", "+:", "prepended", "appended", "updated", "+=", "addOne", "append", "prepend", "update")
  private def stores(q: tpd.Tree, sym: Symbol): Boolean = isScala(sym) && storers(sym.name.decode.toString) && {
    val t = q.tpe.widenExpr.widen
    !t.derivesFrom(defn.ArrayClass) && storing.exists(t.derivesFrom(_))
  }
  private lazy val storing = Seq("scala.collection.immutable.Vector", "scala.collection.immutable.List", "scala.collection.mutable.ArrayBuffer").map(requiredClass(_))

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
      // The variables of `code`, which may run later, except for its own ones
      def collect(code: tpd.Tree): Unit = {
        val own = LinkedHashSet.empty[Symbol]
        code.foreachSubTree { case vd: tpd.ValDef => own += vd.symbol case _ => }
        code.foreachSubTree { case id: tpd.Ident if writes(id.symbol) && !own(id.symbol) => res += id.symbol case _ => }
        inside(code)
      }
      def inside(code: tpd.Tree): Unit = new tpd.TreeTraverser {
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
      }.traverse(code)
      inside(t match { case dd: tpd.DefDef => dd.rhs case _ => t })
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
    isAnnotated(sym, "immediate") || sym.exists && nameOf(sym.owner) == "stainless.lang.StaticChecks" || isScala(sym) && !iterator.exists(receiver(call).derivesFrom(_)) &&
      // A function that is not known may keep those that it takes
      !(sym.name == nme.apply && defn.isFunctionType(receiver(call)))
  }

  private def isScala(sym: Symbol): Boolean = {
    val name = sym.fullName.toString
    // That of Scala.js is JavaScript's, whose code may run that of the program
    name.startsWith("scala.") && !name.startsWith("scala.concurrent") && !name.startsWith("scala.scalajs") || name.startsWith("java.lang.") || name.startsWith("java.util.Arrays") ||
      name.startsWith("java.util.Random")
  }

  /* ==== Expressions ==== */

  /** Code that runs any number of times with this state (`isLoop`), or later. */
  private def region(isLoop: Boolean)(code: Env ?=> xt.Expr)(using env: Env, pos: SourcePosition): xt.Expr = {
    if (env.isSpec) throw new Unspecifiable
    val before = if (isLoop) Seq.empty else havoc() ++ assumeRelations(withLocals = false)
    // `havoc` changes that of a `@changesStable` method
    val inner = if (isLoop || env.proc.exists(_.epoch.isDefined)) env else env.copy(epoch = Some(unknown(Obj, "epoch")))
    val runs = unknown(xt.BooleanType(), "runs")
    runs match { case v: xt.Variable => env.proc.foreach(_.regions += v) case _ => }
    xt.IfExpr(runs, seq((before :+ code(using inner)) ++ checkRelations(withLocals = isLoop), end(xt.UnitType())), xt.UnitLiteral().setPos(pos)).setPos(pos)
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
      case Trees.WhileDo(c, body) if loopInvariants.containsKey(t) =>
        val invariants = loopInvariants.remove(t)
        try tr(t)(using env.copy(relations = invariants.map(c => Relation(NoSymbol, c, variablesIn(c).filter(_.owner.isClass))) ++ env.relations))
        finally loopInvariants.put(t, invariants)
      case Trees.WhileDo(c, body) =>
        counters(c, body) { facts =>
          val changed = loopHead(Seq(c, body)) ++ facts
          val cond = if (c.isEmpty) xt.BooleanLiteral(true).setPos(pos) else tr(c)
          seq(changed, ifThenElse(cond, seq(tr(body) +: checkRelations(withLocals = true), end(xt.UnitType())), xt.UnitLiteral().setPos(pos)))
        }
      case Trees.Return(e, _) =>
        val value = if (e.isEmpty) xt.UnitLiteral().setPos(pos) else tr(e)
        if (env.isSpec) throw new Unspecifiable
        val checked = env.onReturn.getOrElse((e: xt.Expr, _: Type) => e)(value, if (e.isEmpty) defn.UnitType else e.tpe)
        seq(Seq(checked), end(Obj))
      case Trees.Try(e, cases, fin) =>
        val handlers = cases.map(cd => region(isLoop = false) {
          seq(havocLocals(Seq(e)), matchExpr(None, List(cd), xt.UnitType()))
        })
        val changed = if (cases.isEmpty) Nil else havocLocals(Seq(e) ++ cases) ++ unknownCode()
        let("result", rep, branch(e, rep))(v => seq(handlers ++ changed ++ (if (fin.isEmpty) Nil else Seq(tr(fin))),
          if (cases.isEmpty) v else xt.IfExpr(unknown(xt.BooleanType()), v, unknown(rep)).setPos(pos)))
      case Trees.Assign(lhs, rhs) => assign(lhs, rhs)
      case Trees.This(_) => thisValue(t.symbol)
      case Trees.Super(_, _) => thisValue(t.tpe match { case SuperType(tt: ThisType, _) => tt.cls case _ => NoSymbol })
      // Whoever calls it has to know what it requires
      case _: tpd.Ident | _: tpd.Select if !env.isSpec && functionRequires(t.symbol).nonEmpty =>
        check(xt.BooleanLiteral(false).setPos(pos), s"require of ${t.symbol.name.show}, which may be called from elsewhere", unknown(rep))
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

  /** The bounds of the local variables that a loop counts with, at the start of any iteration, given to `loop`:
    *  - `i` is at least its value before the loop, when the condition has `i < n` and the body increments it by 1, at most once.
    *  - `i` is at most its value before the loop, when the condition has `i > n` or `i >= 0` and the body decrements it so.
    *  - `j` counts some of the iterations, when each one increments `i` as above, and may increment `j` once.
    * There is no overflow: a variable is only changed once after the condition has bounded it. */
  private def counters(cond: tpd.Tree, body: tpd.Tree)(loop: Seq[xt.Expr] => xt.Expr)(using env: Env, pos: SourcePosition): xt.Expr = {
    // The steps of the variables that are assigned, in the order of the code
    val steps = ListBuffer.empty[(Symbol, Option[Int])]
    def isRef(t: tpd.Tree, sym: Symbol) = t match { case id: tpd.Ident => id.symbol == sym case _ => false }
    def step(sym: Symbol, rhs: tpd.Tree): Option[Int] = rhs match {
      case Trees.Apply(Trees.Select(l, op), List(Trees.Literal(k))) if isRef(l, sym) && k.tag == IntTag && k.intValue == 1 =>
        op.decode.toString match { case "+" => Some(1) case "-" => Some(-1) case _ => None }
      case _ => None
    }
    def visit(t: tpd.Tree, repeated: Boolean): Unit = new tpd.TreeTraverser {
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = t match {
        case Trees.Assign(id: tpd.Ident, rhs) if id.symbol.owner.isTerm =>
          steps += id.symbol -> (if (repeated) None else step(id.symbol, rhs))
          traverse(rhs)
        case Trees.WhileDo(c, b) => visit(c, true); visit(b, true)
        case Function(_, b) => visit(b, true)
        case dd: tpd.DefDef => visit(dd.rhs, true)
        case td: tpd.TypeDef if td.isClassDef => visit(td.rhs, true)
        case app: tpd.Apply =>
          traverse(app.fun)
          // An argument by name may run several times
          (app.args zip app.fun.tpe.widen.firstParamTypes.map(Some(_)).padTo(app.args.size, None)).foreach {
            case (a, Some(_: ExprType)) if !Set("&&", "||")(tpd.methPart(app).symbol.name.decode.toString) => visit(a, true)
            case (a, _) => traverse(a)
          }
        case _ => traverseChildren(t)
      }
    }.traverse(t)
    visit(cond, true)
    visit(body, false)
    val once = steps.groupBy(_._1).collect { case (sym, ListBuffer((_, Some(k)))) => sym -> k }
    def isLocal(sym: Symbol) = env.vars.contains(sym) && !env.shared(sym) && repOf(sym.info) == xt.Int32Type()
    val inOrder = steps.toList.map(_._1).distinct.filter(s => once.contains(s) && isLocal(s))
    def isBounded(sym: Symbol, k: Int) = conjuncts(cond).exists {
      case Trees.Apply(Trees.Select(l, op), List(r)) if isRef(l, sym) && repOf(r.tpe) == xt.Int32Type() => (op.decode.toString, r) match {
        case ("<", _) => k > 0
        case (">", _) => k < 0
        case (">=", Trees.Literal(c)) => k < 0 && c.intValue > Int.MinValue
        case _ => false
      }
      case _ => false
    }
    // Those that each complete iteration changes
    def statements(t: tpd.Tree): List[tpd.Tree] = t match { case Trees.Block(ss, e) => ss ++ statements(e) case _ => List(t) }
    val always = statements(body).collect { case Trees.Assign(id: tpd.Ident, _) => id.symbol }.toSet
    val bounded = inOrder.filter(s => isBounded(s, once(s)))
    val main = bounded.find(s => once(s) > 0 && always(s))
    val others = if (main.isEmpty) Nil else inOrder.filter(s => !bounded.contains(s) && once(s) > 0)
    val used = bounded ++ others
    // Their values before the loop
    val starts = used.map(s => s -> xt.ValDef.fresh(s.name.show + "Start", xt.Int32Type()).setPos(pos)).toOrderedMap
    def start(s: Symbol): xt.Expr = starts(s).toVariable.setPos(pos)
    def le(a: xt.Expr, b: xt.Expr) = xt.LessEquals(a, b).setPos(pos)
    def wide(e: xt.Expr) = numeric(e, xt.Int32Type(), xt.Int64Type())
    val quiet = Seq(cond, body).forall(isQuiet(_, NoSymbol))
    val changing = assigned(Seq(cond, body))
    def isUnchanged(v: Symbol) = quiet && !changing(v) && (v.owner.isClass || !env.shared(v))
    // `i < n` where nothing changes `n`, and `i > k` or `i >= k` for a literal, also bound the last value
    def last(s: Symbol): Seq[xt.Expr] = conjuncts(cond).collectFirst {
      case Trees.Apply(Trees.Select(l, op), List(r)) if isRef(l, s) && repOf(r.tpe) == xt.Int32Type() && Set("<", ">", ">=")(op.decode.toString) =>
        val v = env.vars(s)
        (op.decode.toString, r) match {
          case ("<", _) if once(s) > 0 && variablesIn(r).forall(isUnchanged) =>
            specify(r)(using env.copy(proc = None, epoch = None, state = stateOf(_ => true))).toSeq.map(n => xt.Implies(le(start(s), n), le(v, n)).setPos(pos))
          case (">", Trees.Literal(k)) if once(s) < 0 => Seq(xt.Implies(le(int(k.intValue), start(s)), le(int(k.intValue), v)).setPos(pos))
          case (">=", Trees.Literal(k)) if once(s) < 0 && k.intValue > Int.MinValue =>
            Seq(xt.Implies(le(int(k.intValue - 1), start(s)), le(int(k.intValue - 1), v)).setPos(pos))
          case _ => Nil
        }
    }.getOrElse(Nil)
    val facts = bounded.flatMap { s =>
      val v = env.vars(s)
      (if (once(s) > 0) le(start(s), v) else le(v, start(s))) +: last(s)
    } ++ (for (s <- others; m <- main) yield {
      val (v, i) = (env.vars(s), env.vars(m))
      def steps(v: xt.Expr, from: xt.Expr) = xt.Minus(wide(v), wide(from)).setPos(pos)
      xt.Implies(le(start(s), start(m)), and(Seq(le(start(s), v), le(v, i), le(steps(v, start(s)), steps(i, start(m)))))).setPos(pos)
    })
    used.foldRight(loop(facts.map(f => xt.Assume(f, xt.UnitLiteral().setPos(pos)).setPos(pos)))) { (s, e) =>
      xt.Let(starts(s), env.vars(s), e).setPos(pos)
    }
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
    // In a condition about this field
    else if (env.isSpec && q.forall(_.isInstanceOf[tpd.This]) && env.vals.contains(sym)) convert(env.vals(sym), field, rep)
    else if (isModuleRef(sym) && sym.isStatic) moduleValue(sym)
    // `scala.Nil` is a value of its own
    else if (isScala(sym) && !sym.is(Method) && isNil(sym.info.widen.classSymbol)) moduleValue(sym.info.widen.classSymbol)
    else if (sym.isStatic && q.forall(_.symbol.is(Package))) convert(unknown(field), field, rep)
    else if ((isProperty(sym) || isModelled(sym) && isVariable(sym)) && q.isDefined && (!env.isSpec || isPure(sym))) let("object", Obj, convert(tr(q.get), repOf(q.get.tpe), Obj)) { obj =>
      if (isPure(sym)) applyPure(sym, obj, Nil, rep)
      else let("property", field, if (isProperty(sym)) unknown(field, sym.name.show) else fieldAt(sym, obj, env.proc.get.version.toVariable.setPos(pos))) { v =>
        assume(ensures(sym, Nil, v, Env(None, thiss = List(sym.owner -> obj))).flatten, convert(v, field, rep))
      }
    }
    else if (isProperty(sym)) { if (env.isSpec) throw new Unspecifiable else unknown(rep) }
    else if (isVariable(sym)) heapField(q, sym) match {
      case Some(vd) => vd.toVariable.setPos(pos)
      case None if env.state.contains(sym) && q.exists(_.isInstanceOf[tpd.This]) => env.state(sym)
      case None if env.isSpec && env.version.isDefined && sym.owner.isClass =>
        val obj = q.map(e => convert(tr(e), repOf(e.tpe), Obj)).getOrElse(thisValue(sym.owner))
        convert(fieldAt(sym, obj, env.version.get), field, rep)
      case None if !env.isSpec && sym.owner.isClass && q.isDefined => convert(readField(q.get, sym), field, rep)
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
    val value0 = branch(rhs, repOf(sym.info.finalResultType))
    if (env.isSpec) throw new Unspecifiable
    val q = lhs match {
      case Trees.Select(q, _) => Some(q)
      case id: tpd.Ident if sym.owner.isClass => tpd.desugarIdent(id) match { case Trees.Select(q, _) => Some(q) case _ => None }
      case _ => None
    }
    def assigned(self: Option[xt.Expr], v: xt.Expr): xt.Expr = setters.get(sym) match {
      case Some(dd) =>
        val args = Seq((self.getOrElse(unknown(Obj)), Obj: xt.Type), (v, repOf(sym.info.finalResultType)))
        checkAll(bodySpecs(dd.rhs)._1.flatMap(conjuncts).map(specify(_)(using bind(Env(None), paramSymbols(dd), args))), s"require of ${sym.name.show}", v)
      case None => v
    }
    if (isProperty(sym)) return let("object", Obj, q.map(e => convert(tr(e), repOf(e.tpe), Obj)).getOrElse(unknown(Obj)))(self =>
      let("assigned", repOf(sym.info.finalResultType), value0)(v => seq(Seq(assigned(Some(self), v)) ++ newState(), xt.UnitLiteral().setPos(pos))))
    val value = if (setters.contains(sym)) let("assigned", repOf(sym.info.finalResultType), value0)(assigned(None, _)) else value0
    env.vars.get(sym) match {
      case Some(v) => xt.Assignment(v, checkInvariant(sym, value)).setPos(pos)
      case None => heapField(q, sym) match {
        case Some(vd) => seq(xt.Assignment(vd.toVariable, checkInvariant(sym, value)).setPos(pos) +: newState(), xt.UnitLiteral().setPos(pos))
        // Another object, which may be `this`
        case None => let("object", Obj, q.map(e => convert(tr(e), repOf(e.tpe), Obj)).getOrElse(moduleValue(defn.NullClass)))(self => seq(
          (if (sym.owner.isClass) relationsIn(sym.owner).filter(_.fields(sym)) else relationsOf(sym)).map(_ => checkAll(Seq(None), s"invariant of ${sym.name.show}", xt.UnitLiteral().setPos(pos))) ++
          Seq(if (!sym.owner.isClass) checkInvariant(sym, value)
            else let("assigned", repOf(sym.info), checkInvariant(sym, value, Some(self))) { v =>
              seq(havoc(s => s.owner.isClass && s.name == sym.name),
                assume(Seq(same(fieldAt(sym, self, env.proc.get.version.toVariable.setPos(pos)), v)), xt.UnitLiteral().setPos(pos)))
            }), xt.UnitLiteral().setPos(pos)))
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
            if (sym.is(Mutable)) xt.LetVar(v, checkInvariant(sym, rhs), block(rest, last)(using
              env.copy(vars = env.vars + (sym -> v.toVariable), relations = relationsOf(sym) ++ env.relations))).setPos(pos)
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
    def inside(using e: Env): Env = e.copy(thiss = self :: e.thiss, changesStable = false)
    val init = region(isLoop = false)(constructor(impl)(using inside))
    val methods = impl.body.collect { case dd: tpd.DefDef if !dd.rhs.isEmpty => region(isLoop = false)(method(dd)(using inside)) }
    val classes = impl.body.collect {
      case inner: tpd.TypeDef if inner.isClassDef && Seq("extern", "ignore").forall(annotationsOf(inner.symbol, _).isEmpty) =>
        localClass(inner)(using inside, inner.sourcePos)
    }
    seq((init +: methods) ++ classes, xt.UnitLiteral().setPos(pos))
  }

  /** `_`, the default value of a type. */
  private def isDefault(t: tpd.Tree): Boolean = t match { case id: tpd.Ident => id.name == nme.WILDCARD case _ => false }

  private def default(tpe: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = tpe match {
    case xt.BVType(_, _) | xt.FPType(_, _) => numeric(int(0), xt.Int32Type(), tpe)
    case xt.BooleanType() => xt.BooleanLiteral(false).setPos(pos)
    case Obj => moduleValue(defn.NullClass)
    case _ => unknown(tpe)
  }

  /** Whether the body of `sym` is `AbstractMethodBody()`, possibly with a contract: `sym` is then abstract. */
  private def isPlaceholder(sym: Symbol): Boolean = definitionOf(sym) match {
    case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty => !isModelled(sym) && isPlaceholder(dd)
    case _ => false
  }
  private def isPlaceholder(dd: tpd.DefDef): Boolean = {
    def call(t: tpd.Tree): Boolean = t match {
      case Trees.Block(Nil, e) => call(e)
      case Trees.Inlined(_, Nil, e) => call(e)
      case Trees.Typed(e, _) => call(e)
      case _: tpd.Apply | _: tpd.TypeApply => nameOf(tpd.methPart(t).symbol).matches("stainless\\.lang\\.(.*\\.)?AbstractMethodBody")
      case _ => false
    }
    call(bodySpecs(dd.rhs)._3)
  }

  /** The methods with the body `AbstractMethodBody()` that the concrete class `cls` inherits. The Scala compiler does not
    * report them, since they have a body. */
  private def missingImplementations(cls: Symbol): Seq[Symbol] =
    if (!cls.isClass || cls.isOneOf(Trait | Abstract)) Nil
    else for {
      parent <- cls.asClass.baseClasses.drop(1)
      if !isScala(parent)
      sym <- parent.info.decls.toList
      if sym.is(Method) && !sym.isOneOf(Deferred | Private | Synthetic | Accessor) && !sym.isConstructor
      if sym.matchingMember(cls.thisType) == sym && isPlaceholder(sym)
    } yield sym

  private def constructor(impl: tpd.Template)(using env: Env): xt.Expr = {
    given pos: SourcePosition = impl.sourcePos
    val params = impl.constr.termParamss.flatten.map(p => p.symbol -> unknown(repOf(p.symbol.info), p.name.show))
    // The fields that implement a `@pure` method must be constant, and satisfy its contract
    val fields = impl.body.collect { case vd: tpd.ValDef if vd.symbol.allOverriddenSymbols.nonEmpty =>
      val sym = vd.symbol
      // The argument, of which the preconditions of the constructor are known, but not that the field has its contract
      val value = params.find((p, _) => sym.is(ParamAccessor) && p.name == sym.name) match {
        case Some((_, arg)) => assume(classRequires(sym.owner, params.map(_._2)).flatten, checkInvariant(sym, arg)(using env, vd.sourcePos))
        case None => xt.UnitLiteral().setPos(pos)
      }
      val name = if (isAnnotated(sym, "pure")) "pure" else "stable"
      checkAll(if (isVariable(sym) && isAnnotated(sym, name)) Seq(None) else Nil, s"@$name of ${sym.name.show}", value)(using vd.sourcePos)
    }
    // The variables have their default values until they are initialized
    val cls = impl.constr.symbol.owner
    def cell(sym: Symbol) = env.proc.flatMap(_.heap.get((sym, cls)))
    def initialize(sym: Symbol, value: xt.Expr)(using SourcePosition): xt.Expr = cell(sym) match {
      case Some(vd) => seq(xt.Assignment(vd.toVariable, value).setPos(summon[SourcePosition]) +: newState(), xt.UnitLiteral().setPos(pos))
      case None if isVariable(sym) => seq(value +: newState(), xt.UnitLiteral().setPos(pos))
      case None => value
    }
    val defaults = env.proc.toSeq.flatMap(_.heap.toSeq).collect { case ((field, `cls`), vd) if field.owner == cls && !field.is(ParamAccessor) =>
      xt.Assignment(vd.toVariable, default(repOf(field.info))).setPos(pos)
    }
    val stats = impl.body.flatMap {
      case _: tpd.DefDef | _: tpd.TypeDef | _: tpd.Import => None
      case vd: tpd.ValDef if vd.symbol.is(ParamAccessor) || vd.rhs.isEmpty || vd.symbol.is(Module) || annotationsOf(vd.symbol, "extern").nonEmpty => None
      case vd: tpd.ValDef if vd.rhs.symbol == defn.Compiletime_uninitialized || vd.rhs.symbol.name.toString == "uninitialized" || isDefault(vd.rhs) =>
        Some(initialize(vd.symbol, checkInvariant(vd.symbol, default(repOf(vd.symbol.info)))(using env, vd.sourcePos))(using vd.sourcePos))
      case vd: tpd.ValDef =>
        Some(initialize(vd.symbol, checkInvariant(vd.symbol, branch(vd.rhs, repOf(vd.symbol.info)))(using env, vd.sourcePos))(using vd.sourcePos))
      // What is about the fields is checked when they are initialized
      case t: tpd.Apply if isRequire(tpd.methPart(t).symbol) => conjuncts(t.args.head).filter(c => Callable.unapply(c).isEmpty && (!isErasedRequire(t) || isAboutParameters(cls, c))).map(c =>
        xt.Assume(tr(c), xt.UnitLiteral().setPos(pos)).setPos(pos))
      case t => Some(tr(t))
    }
    val missing = missingImplementations(impl.constr.symbol.owner).map(sym =>
      check(xt.BooleanLiteral(false).setPos(pos), s"implementation of ${sym.name.show} of ${sym.owner.name.show}, which is missing", xt.UnitLiteral().setPos(pos)))
    seq(defaults ++ impl.parents.filter(_.isTerm).map(p => tr(p)(using env.copy(vals = env.vals ++ params))) ++ fields ++ missing ++ stats ++
      checkRelations(withLocals = false), xt.UnitLiteral().setPos(pos))
  }

  /** Conditions that do not hold. */
  private def failed(what: Seq[String], body: xt.Expr)(using pos: SourcePosition): xt.Expr =
    what.foldRight(body)((w, b) => check(xt.BooleanLiteral(false).setPos(pos), w, b))

  /** The body of a method, for any arguments that satisfy its precondition. */
  private def method(dd: tpd.DefDef)(using env: Env): xt.Expr = {
    given pos: SourcePosition = dd.sourcePos
    if (isPlaceholder(dd)) return xt.UnitLiteral().setPos(pos)
    val sym = dd.symbol
    val params = dd.termParamss.flatten.map(p => p.symbol -> unknown(repOf(p.symbol.info), p.name.show))
    val args = params.map(_._2)
    val changes = if (sym.owner.isClass) isAnnotated(sym, "changesStable") else env.changesStable
    val inner = env.copy(vals = env.vals ++ params, changesStable = changes)
    // The annotations of a local method may refer to the values in scope
    val ctx = env.copy(proc = None, state = stateOf(th => !sym.owner.isClass || th == sym.owner),
      version = env.proc.map(_.version.toVariable))
    val pre = requires(sym, args, ctx)
    val inherited = sym.allOverriddenSymbols.toList.iterator.map(s => requires(s, (args zip (formals(sym) zip formals(s))).map { case (e, (a, b)) => convert(e, repOf(a), repOf(b)) }, ctx)).find(_.nonEmpty).getOrElse(Nil)
    val resRep = repOf(sym.info.finalResultType)
    def finish(value: xt.Expr, tpe: Type): xt.Expr =
      let("result", resRep, convert(value, repOf(tpe), resRep))(v => checkAll(ensures(sym, args, v, ctx), s"ensuring of ${sym.name.show}",
        seq(checkRelations(withLocals = false), xt.UnitLiteral().setPos(pos))))
    val rhs = bodySpecs(dd.rhs)._3
    val run = given_Env(inner.copy(onReturn = Some(finish)))
    val pure =
      if (sym.owner.isClass && isAnnotated(sym, "pure") && !hasPureBody(sym, anyEpoch(sym))) Seq(None) else Nil
    val unstable = if (sym.owner.isClass && !isAnnotated(sym, "pure") && isAnnotated(sym, "stable") && !hasPureBody(sym, anyEpoch(sym))) instability(sym, Set.empty) else None
    // Those that call the methods of the program that it overrides do not expect it
    val unexpected = if (!changes || !sym.owner.isClass) None
      else sym.allOverriddenSymbols.toList.find(s => definitionOf(s).isDefined && !isAnnotated(s, "changesStable"))
    val body = checkAll(pure, s"@pure of ${sym.name.show}", failed(unstable.map(why => s"@stable of ${sym.name.show}: $why").toSeq ++
      unexpected.map(s => s"@changesStable of ${sym.name.show}: the method of ${s.owner.name.show} is not"),
      finish(branch(rhs, resRep)(using run), sym.info.finalResultType)))
    val overrides = sym.allOverriddenSymbols.nonEmpty && inherited.nonEmpty && inherited != pre
    if (overrides) assume(inherited.flatten, checkAll(pre, s"require of ${sym.name.show}, which has to hold when that of the method it overrides does", body))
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
      case _ if p.tpe.widen.isRef(defn.NullClass) && rep == Obj => (Seq(same(v, moduleValue(defn.NullClass))), Nil)
      case _ if p.tpe.widen.isRef(defn.NullClass) => (Seq(unknown(xt.BooleanType(), "matches")), Nil)
      case _ => (Seq(equal(v, rep, tr(p), repOf(p.tpe), hasIdentity(p.tpe))), Nil)
    }
  }

  private def isInstance(cls: Symbol, v: xt.Expr)(using SourcePosition): xt.Expr =
    apply(function(cls, "is_" + cls.name.show, Seq(Obj), xt.BooleanType())((_, _) => Seq.empty), Seq(v))

  /** Whether the values of this type are only equal to themselves: objects, and cases of enumerations without fields. */
  private def hasIdentity(tpe: Type): Boolean = {
    val sym = tpe.termSymbol
    sym.is(Module) || sym.isAllOf(EnumValue) || tpe.widen.classSymbol.is(ModuleClass) || tpe.widen.isRef(defn.NullClass) || {
      // The instances of a class that can't be extended, and that does not redefine `equals`
      val cls = tpe.widen.classSymbol
      cls.isClass && cls.is(Final) && !cls.is(Case) && !cls.derivesFrom(defn.AnyValClass) &&
        cls.asClass.baseClasses.forall(c => c == defn.ObjectClass || c == defn.AnyClass || !c.info.decls.lookup(nme.equals_).exists)
    }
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

  /** An operation on numbers in code, with facts that are hard to find for the solvers. */
  private def compute(op: String, a: xt.Expr, ta: xt.Type, b: xt.Expr, tb: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = {
    val t = promoted(ta, tb)
    t match {
      case t: xt.FPType if Set("+", "-", "*", "/")(op) =>
        lets(Seq((numeric(a, ta, t), t), (numeric(b, tb, t), t))) { case Seq(l, r) =>
          def lit(d: Double) = numeric(xt.Float64Literal(d).setPos(pos), xt.FPType(11, 53), t)
          val zero = lit(0)
          val most = if (t == xt.FPType(11, 53)) lit(Double.MaxValue) else lit(Float.MaxValue.toDouble)
          def le(x: xt.Expr, y: xt.Expr) = xt.FPLessEquals(x, y).setPos(pos)
          def lt(x: xt.Expr, y: xt.Expr) = xt.FPLessThan(x, y).setPos(pos)
          def or(x: xt.Expr, y: xt.Expr) = xt.Or(x, y).setPos(pos)
          def implies(x: Seq[xt.Expr], y: xt.Expr) = xt.Implies(and(x), y).setPos(pos)
          // The quotient of two unknown Doubles is out of reach of the solvers: only the facts below are known
          def isKnown(e: xt.Expr) = !xt.exprOps.exists { case _: xt.Variable | _: xt.FunctionInvocation => true case _ => false } (e)
          val isHard = t == xt.FPType(11, 53) && op == "/" && !isKnown(r)
          val value =
            if (!isHard) arithmetic(op, l, t, r, t)
            else apply(function(NoSymbol, "quotient", Seq(t, t), t)((_, _) => Seq.empty), Seq(l, r))
          let("result", t, value) { res =>
            // It may be NaN
            def neverNegative = implies(Seq(le(zero, l), le(zero, r)), xt.Not(lt(res, zero)).setPos(pos))
            val facts = op match {
              case "+" => Seq(implies(Seq(le(zero, l), le(zero, r)), le(zero, res)))
              case "-" => Seq(implies(Seq(le(r, l), le(xt.FPUMinus(most).setPos(pos), r), le(r, most)), le(zero, res)))
              // NaN is only the product of 0 and an infinity
              case "*" => Seq(implies(Seq(le(zero, l), le(zero, r), or(le(l, most), lt(zero, r)), or(le(r, most), lt(zero, l))), le(zero, res)), neverNegative,
                // Rounding keeps the order, and 16 times a number is exact. An infinity times 0 is NaN
                implies(Seq(le(zero, l), le(l, lit(16)), le(zero, r), le(r, most)), le(res, xt.FPMul(rm.setPos(pos), lit(16), r).setPos(pos))),
                implies(Seq(le(zero, r), le(r, lit(16)), le(zero, l), le(l, most)), le(res, xt.FPMul(rm.setPos(pos), lit(16), l).setPos(pos))))
              case _ => Seq(neverNegative, implies(Seq(le(zero, l), le(l, most), lt(zero, r)), le(zero, res)),
                implies(Seq(le(zero, l), le(l, r), lt(zero, r), le(r, most)), le(res, lit(1))),
                // Rounding keeps the order, and twice a number is exact
                implies(Seq(le(zero, l), le(l, most), le(lit(0.5), r)), le(res, xt.FPAdd(rm.setPos(pos), l, l).setPos(pos))))
            }
            assume(facts, res)
          }
          case _ => unknown(t)
        }
      case _ => arithmetic(op, a, ta, b, tb)
    }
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
      case "%" if isFP => unknown(t)
      // The remainder of two Longs is out of reach of the solvers: only what matters for indices is known
      case "%" if t == xt.Int64Type() && !r.isInstanceOf[xt.Literal[?]] => let("divisor", t, r)(d => {
        val e = apply(remainder, Seq(l, d))
        if (env.isSpec) e else check(xt.Not(same(d, xt.Int64Literal(0).setPos(pos))).setPos(pos), "remainder by zero", e)
      })
      case "%" => divisor(xt.Remainder(l, _), r)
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

  private def remainder(using pos: SourcePosition): xt.FunDef =
    function(NoSymbol, "remainder", Seq(xt.Int64Type(), xt.Int64Type()), xt.Int64Type()) { case (Seq(a, b), res) =>
      val zero = xt.Int64Literal(0).setPos(pos)
      def le(x: xt.Expr, y: xt.Expr) = xt.LessEquals(x, y).setPos(pos)
      def lt(x: xt.Expr, y: xt.Expr) = xt.LessThan(x, y).setPos(pos)
      Seq(xt.Implies(lt(zero, b), and(Seq(lt(xt.UMinus(b).setPos(pos), res), lt(res, b)))).setPos(pos),
        xt.Implies(le(zero, a), and(Seq(le(zero, res), le(res, a)))).setPos(pos),
        xt.Implies(le(a, zero), and(Seq(le(res, zero), le(a, res)))).setPos(pos))
      case _ => Nil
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

  /** The parts and the values of `s"..."`, when its result only depends on them: they are strings and numbers. */
  private def interpolated(context: tpd.Tree, args: tpd.Tree): Option[(List[tpd.Tree], List[tpd.Tree])] = {
    def elements(t: tpd.Tree): Option[List[tpd.Tree]] = t match {
      case Trees.Typed(e, _) => elements(e)
      case Trees.SeqLiteral(es, _) => Some(es)
      case _ => None
    }
    for {
      parts <- context match { case Trees.Apply(_, List(ps)) => elements(ps) case _ => None }
      values <- elements(args)
      if parts.forall(_.isInstanceOf[tpd.Literal]) && values.forall(v => repOf(v.tpe) != Obj && !repOf(v.tpe).isInstanceOf[xt.TupleType])
    } yield (parts, values)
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
      case ("apply", _) if !env.isSpec && qual.exists(f => functionRequires(f.symbol).nonEmpty) =>
        val f = qual.get.symbol
        lets(args.map(a => (branch(a, repOf(a.tpe)), repOf(a.tpe)))) { vs =>
          val pre = functionRequires(f).flatMap(_(vs zip args.map(a => repOf(a.tpe))))
          checkAll(pre, s"require of ${f.name.show}", seq(unknownCode(), unknown(rep, f.name.show)))
        }
      case ("&&", List(b)) if q == xt.BooleanType() => both(tr(qual.get), tr(b))
      case ("||", List(b)) if q == xt.BooleanType() =>
        val (l, r) = (tr(qual.get), tr(b))
        if (hasAssignment(l) || hasAssignment(r)) ifThenElse(l, xt.BooleanLiteral(true).setPos(pos), r) else xt.Or(l, r).setPos(pos)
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
        if (env.isSpec) arithmetic(op, tr(qual.get), q, tr(b), repOf(b.tpe)) else compute(op, tr(qual.get), q, tr(b), repOf(b.tpe))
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
      case ("s", List(a)) if owner == "scala.StringContext" && interpolated(qual.get, a).isDefined =>
        val (parts, values) = interpolated(qual.get, a).get
        lets(values.map(v => (tr(v), repOf(v.tpe)))) { vs =>
          val types = parts.map(_ => xt.StringType()) ++ values.map(v => repOf(v.tpe))
          val name = "interpolate_" + parts.size + values.map(v => repName(repOf(v.tpe))).mkString("_", "_", "")
          apply(function(NoSymbol, name, types, xt.StringType())((_, _) => Seq.empty), parts.map(tr) ++ vs)
        }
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
          seq(loopHead(Seq(body)) :+ closure(List(p), body, isLoop = true, vs => Seq(
            xt.LessEquals(bounds(0), vs.head).setPos(pos),
            (if (isInclusive) xt.LessEquals(vs.head, bounds(1)) else xt.LessThan(vs.head, bounds(1))).setPos(pos))), unknown(rep))
        }
      // `for(x <- Vector(1, 2, 3))`
      case ("foreach" | "map" | "flatMap" | "exists" | "forall" | "filter" | "withFilter", List(Function(List(p), body))) if qual.exists(constants(_).nonEmpty) && !env.isSpec =>
        val values = constants(qual.get)
        seq(loopHead(Seq(body)) :+ closure(List(p), body, isLoop = true, vs =>
          if (repOf(p.symbol.info) != repOf(values.head.tpe)) Nil
          else Seq(values.map(v => same(vs.head, tr(v))).reduceLeft((a, b) => xt.Or(a, b).setPos(pos)))), unknown(rep))
      case ("size" | "length", _) if qual.exists(e => hasFixedLength(underlying(e).tpe)) => seq(forced(underlying(qual.get)), length(tr(underlying(qual.get))))
      case ("isEmpty" | "nonEmpty", Nil) if qual.exists(e => hasFixedLength(underlying(e).tpe)) =>
        val e = seq(forced(underlying(qual.get)), same(length(tr(underlying(qual.get))), int(0)))
        if (decoded == "isEmpty") e else xt.Not(e).setPos(pos)
      case ("size" | "length", Nil) if isScala(sym) && qual.exists(hasSize(_)) => sizeNow(tr(qual.get))
      case ("isEmpty" | "nonEmpty", Nil) if isScala(sym) && qual.exists(hasSize(_)) =>
        val e = same(sizeNow(tr(qual.get)), int(0))
        if (decoded == "isEmpty") e else xt.Not(e).setPos(pos)
      case ("length", Nil) if q == xt.StringType() =>
        apply(function(NoSymbol, "string_length", Seq(q), xt.Int32Type())((_, r) => Seq(xt.LessEquals(int(0), r).setPos(pos))), Seq(tr(qual.get)))
      case ("apply", List(i)) if qual.exists(e => hasFixedLength(e.tpe)) && repOf(i.tpe) == xt.Int32Type() && !env.isSpec => element(qual.get, i, rep)
      case ("update", List(i, v)) if qual.exists(_.tpe.widen.derivesFrom(defn.ArrayClass)) && !env.isSpec => update(qual.get, i, v)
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
      case ("values", Nil) if casesOf(sym.owner.linkedClass).isDefined && sym.owner.is(ModuleClass) && hasFixedLength(t.tpe) =>
        apply(enumValues(sym.owner.linkedClass), Nil)
      case ("ordinal", Nil) if qual.exists(e => casesOf(e.tpe.widen.typeSymbol).isDefined) =>
        val cls = qual.get.tpe.widen.typeSymbol
        apply(function(cls, "ordinal_" + nameOf(cls), Seq(Obj), xt.Int32Type())((_, res) =>
          Seq(xt.LessEquals(int(0), res).setPos(pos), xt.LessThan(res, int(casesOf(cls).get)).setPos(pos))), Seq(convert(tr(qual.get), q, Obj)))
      case ("throw", List(e)) if sym == defn.throwMethod => seq(tr(e) +: checkRelations(withLocals = false), end(rep))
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

  private def isWrapper(sym: Symbol): Boolean =
    sym.exists && Set("scala.Predef", "scala.LowPriorityImplicits", "scala.runtime.ScalaRunTime")(nameOf(sym.owner)) && {
      val name = sym.name.decode.toString
      name.startsWith("wrap") || name.endsWith("ArrayOps") || name == "copyArrayToImmutableIndexedSeq"
    }

  /** The array of an expression that wraps it in a collection. */
  private def underlying(t: tpd.Tree): tpd.Tree = t match {
    case Trees.Apply(f, List(x)) if x.tpe.widen.derivesFrom(defn.ArrayClass) && isWrapper(tpd.methPart(f).symbol) => x
    case _ => t
  }

  /** The elements of `xs` may be computed when they are used, as those of a `LazyList` are: a `Seq` may be one. */
  private def forced(xs: tpd.Tree)(using env: Env, pos: SourcePosition): Seq[xt.Expr] =
    if (env.isSpec || !isCode(xs.tpe)) Nil else unknownCode()

  private def element(xs: tpd.Tree, i: tpd.Tree, rep: xt.Type)(using env: Env, pos: SourcePosition): xt.Expr = seq(forced(xs),
    lets(Seq((tr(xs), Obj), (tr(i), xt.Int32Type()))) { vs =>
      check(and(Seq(xt.LessEquals(int(0), vs(1)).setPos(pos), xt.LessThan(vs(1), length(vs(0))).setPos(pos))), "index within bounds", if (rep == xt.UnitType()) xt.UnitLiteral().setPos(pos) else elementAt(vs(0), vs(1), xs.tpe.widenExpr.widen.derivesFrom(defn.ArrayClass), rep))
    })

  /** `xs(i) = e` for an array. */
  private def update(xs: tpd.Tree, i: tpd.Tree, e: tpd.Tree)(using env: Env, pos: SourcePosition): xt.Expr = {
    val rep = xs.tpe.widenExpr.widen.dealias.baseType(defn.ArrayClass).argInfos match { case List(t) => repOf(t) case _ => repOf(e.tpe) }
    lets(Seq((tr(xs), Obj), (tr(i), xt.Int32Type()))) { vs =>
      val checked = check(and(Seq(xt.LessEquals(int(0), vs(1)).setPos(pos), xt.LessThan(vs(1), length(vs(0))).setPos(pos))), "index within bounds", branch(e, rep))
      let("element", rep, checked)(v => seq(newElements(), assume(Seq(same(elementAt(vs(0), vs(1), isArray = true, rep), v)), xt.UnitLiteral().setPos(pos))))
    }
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
      case ("fold", List(d, Function(List(p), body))) =>
        let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), on(p, body, v, rep), branch(d, rep)).setPos(pos))
      case ("foreach", List(Function(List(p), body))) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), seq(Seq(on(p, body, v, repOf(body.tpe))), xt.UnitLiteral().setPos(pos)), xt.UnitLiteral().setPos(pos)).setPos(pos))
      case ("forall", List(Function(List(p), body))) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), on(p, body, v, rep), xt.BooleanLiteral(true).setPos(pos)).setPos(pos))
      case ("exists", List(Function(List(p), body))) => let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), on(p, body, v, rep), xt.BooleanLiteral(false).setPos(pos)).setPos(pos))
      case ("map", List(Function(List(p), body))) =>
        let("option", Obj, tr(o))(v => xt.IfExpr(isDefined(v), let("mapped", repOf(body.tpe), on(p, body, v, repOf(body.tpe)))(some(_, repOf(body.tpe))), moduleValue(requiredModule("scala.None"))).setPos(pos))
      case _ => general(t, Some(o), sym, args, rep)
    }
  }

  private def caseClassOf(sym: Symbol, args: Int): Option[ClassSymbol] = {
    val cls = if (sym.isConstructor) sym.owner else if (sym.name == nme.apply && sym.is(Synthetic) && sym.owner.is(ModuleClass)) sym.owner.linkedClass else NoSymbol
    if (cls.isClass && cls.is(Case) && !cls.is(ModuleClass) && (!sym.isConstructor || sym.isPrimaryConstructor) &&
        cls.asClass.caseAccessors.size == args && cls.asClass.caseAccessors.forall(!_.is(Mutable))) Some(cls.asClass) else None
  }

  /** Whether the only fields of `cls` in `cond` are the parameters of its constructor. */
  private def isAboutParameters(cls: Symbol, cond: tpd.Tree): Boolean =
    subject(cond, s => s.owner == cls && isField(s) && !s.is(ParamAccessor)).isEmpty

  /** What the callers of the constructor of `cls` have to satisfy. */
  private def constructorRequires(cls: Symbol): List[tpd.Tree] =
    requiresIn(cls).collect { case (c, isErased) if Callable.unapply(c).isEmpty && (!isErased || isAboutParameters(cls, c)) => c }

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
        constructorRequires(cls).map(specify(_)(using ctx))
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
    if (env.isSpec && !pure && !isGetter(sym)) throw new Unspecifiable
    val immediate = sym.exists && isImmediate(sym, t)
    val receiver = qual.filterNot(q => q.isType || q.symbol.is(Package) || q.isInstanceOf[tpd.New]).map(underlying).map(q => (convert(tr(q), repOf(q.tpe), Obj), Obj: xt.Type))
    val isLocal = sym.exists && sym.owner.isTerm

    // The arguments that are code, and may run
    val code = ListBuffer.empty[xt.Expr]
    val paramSyms = if (sym.exists) sym.paramSymss.flatten.filter(_.isTerm) else Nil
    def required(i: Int): List[Callable] = if (paramSyms.size == args.size) functionRequires(paramSyms(i)) else Nil
    val values = args.zipWithIndex.map { (a, i) =>
      val formal = types.lift(i)
      val r = formal.map(repOf).getOrElse(repOf(a.tpe))
      a match {
        case _ if formal.exists(isByName) && !env.isSpec =>
          code += (if (immediate) seq(loopHead(Seq(a)), region(isLoop = true)(tr(a))) else region(isLoop = false)(tr(a)))
          (unknown(r), r)
        case Function(params, body) if !env.isSpec =>
          def assumed(vs: Seq[xt.Expr]) = required(i).flatMap(_(vs zip params.map(p => repOf(p.symbol.info)))).flatten
          code += (if (immediate) seq(loopHead(Seq(body)), closure(params, body, isLoop = true, assumed)) else closure(params, body, isLoop = false, assumed))
          (unknown(Obj, "closure"), Obj)
        // Another parameter with the same contract
        case _ if !env.isSpec && a.symbol.exists && functionRequires(a.symbol).nonEmpty && functionRequires(a.symbol).size == required(i).size &&
            functionRequires(a.symbol).zip(required(i)).forall(_.isSameAs(_)) =>
          (unknown(r), r)
        case _ => (branch(a, r), r)
      }
    }
    lets(receiver.toSeq ++ values) { all =>
      val (recv, vs) = if (receiver.isDefined) (all.headOption, all.tail) else (None, all)
      // The contracts of a local method may refer to the values in scope
      val state =
        if (env.isSpec) env.state
        else if (isLocal) stateOf(_ => true)
        else qual match { case Some(th: tpd.This) => stateOf(_ == th.symbol) case _ => OrderedMap[Symbol, xt.Expr]() }
      val ctx = Env(None, vals = if (isLocal) env.vals else OrderedMap(), epoch = env.epoch, state = state,
        version = if (env.isSpec) env.version else env.proc.map(_.version.toVariable),
        thiss = recv.toList.map(sym.owner -> _) ++ (if (isLocal || recv.isEmpty) env.thiss else Nil))
      val isInit = sym.exists && sym.isConstructor
      val name = sym.name.decode.toString
      val pre = if (!sym.exists) Nil else if (isInit) classRequires(sym.owner, vs) ++ requires(sym, vs, ctx) else requires(sym, vs, ctx)
      val what = if (isInit) s"require of ${sym.owner.name.show}" else s"require of ${sym.name.decode.show}"
      val result = repOfResult(sym, rep)
      val value =
        if (pure && (!isInit || isModelled(sym))) {
          applyPure(sym, recv.getOrElse(thisValue(sym.owner)), vs, rep)
        } else if (isGetter(sym) && valueNow(sym, vs, ctx).isDefined) {
          let("result", result, valueNow(sym, vs, ctx).get) { res =>
            val reads = body(sym).toList.flatMap((_, rhs) => variablesIn(rhs)).toSet
            val relations = if (env.isSpec || state.nonEmpty) Nil else recv.toSeq.flatMap(relationsOfOther(sym.owner, reads, _))
            assume(if (env.isSpec) Nil else relations ++ ensures(sym, vs, res, ctx).flatten, convert(res, result, rep))
          }
        } else if (env.isSpec) throw new Unspecifiable
        else {
          val changed =
            if (isQuiet(sym)) newContents()
            // The code of the functions that are literals was extracted above, if they are only called before the method returns
            else if (isScala(sym) && !qual.exists(q => !q.isType && isCode(q.tpe, sym.name.toString)) &&
                !args.zipWithIndex.exists((a, i) => isCode(a.tpe) && !(immediate && Function.unapply(a).isDefined) || types.lift(i).exists(isByName) && !immediate) ||
                qual.exists(stores(_, sym)))
              if (readers(name) || isInit) Nil else newContents()
            else if (isInit && sym.isPrimaryConstructor && isQuietClass(sym.owner)) newContents()
            else unknownCode()
          val res = unknown(result, sym.name.decode.show)
          val post = if (!sym.exists || isInit && !isModelled(sym)) Nil else ensures(sym, vs, res, ctx).flatten
          val lengths =
            if (rep != Obj || result != Obj || !sym.exists) Nil
            else if (isScala(sym) && name == "empty") createdLength(t).map(same(length(res), _)).toSeq
            else if (isScala(sym) && hasFixedLength(t.tpe) && args.nonEmpty && repOf(args.head.tpe) == xt.Int32Type() && args.size <= 3 &&
                (isInit && sym.owner == defn.ArrayClass || sym.owner.is(ModuleClass) && Set("fill", "tabulate", "ofDim")(name)))
              Seq(same(length(res), xt.IfExpr(xt.LessThan(vs.head, int(0)).setPos(pos), int(0), vs.head).setPos(pos)))
            else if (nameOf(sym.owner) == "java.util.Arrays" && name == "copyOf")
              Seq(xt.Implies(xt.LessEquals(int(0), vs(1)).setPos(pos), same(length(res), vs(1))).setPos(pos))
            else if (!isScala(sym) && hasFixedLength(t.tpe)) resultFacts(sym, res)
            else lengthFacts(sym, recv.map(_ -> underlying(qual.get).tpe), args, t.tpe, res)
          val indices = (name, receiver) match {
            case ("indexWhere" | "indexOf" | "lastIndexWhere" | "lastIndexOf", Some(_)) if isScala(sym) && result == xt.Int32Type() && hasFixedLength(underlying(qual.get).tpe) =>
              Seq(xt.LessEquals(int(-1), res).setPos(pos), xt.LessThan(res, length(recv.get)).setPos(pos))
            case _ => Nil
          }
          seq(changed, assume(post ++ lengths ++ indices, convert(res, result, rep)))
        }
      val misplaced = sym.exists && !env.isSpec && !env.changesStable && !isInit && isAnnotated(sym, "changesStable")
      val checked = if (env.isSpec) value else checkAll(pre, what, seq(code.toSeq,
        failed(Option.when(misplaced)(s"call of ${sym.name.decode.show}, which is @changesStable, from a method that is not").toSeq, value)))
      if (isNothing(t.tpe) && !env.isSpec) seq(Seq(checked), end(rep)) else checked
    }
  }

  private val quiet = LinkedHashMap.empty[Symbol, Boolean]

  /** Whether `sym` can't change the variable of an object: it only calls such methods, and those of Scala's library, and
    * runs no code that it is given. */
  private def isQuiet(sym: Symbol): Boolean = quiet.getOrElse(sym, {
    quiet(sym) = false // recursive methods are not
    quiet(sym) = sym.exists && sym.is(Method) && !sym.isConstructor && isFinalMethod(sym) && !isScala(sym) &&
      !sym.info.paramInfoss.flatten.exists(isCode(_)) && ContractsExtraction.this.body(sym).exists((_, rhs) => isQuiet(rhs, sym))
    quiet(sym)
  })

  /** Whether calling `method` on a value of this type may run code that is not known: that of a function, or of a
    * collection that computes its elements when they are used. */
  private def isCode(tpe: Type, method: String = "apply"): Boolean = isByName(tpe) || {
    val w = tpe.widenExpr.widen
    def is(cs: Seq[Symbol]) = cs.exists(w.derivesFrom(_))
    if (is(iterator)) true
    else if (w.derivesFrom(defn.ArrayClass) || is(strict)) false
    else if (is(maps)) method == "apply" // which may have a default value, computed by a function
    else defn.isFunctionType(w) || w.derivesFrom(defn.PartialFunctionClass)
  }
  private lazy val strict = Seq("scala.collection.immutable.Vector", "scala.collection.immutable.List", "scala.collection.immutable.ArraySeq",
    "scala.collection.immutable.Range", "scala.collection.mutable.Seq", "scala.collection.Set").map(requiredClass(_))
  private lazy val maps = Seq(requiredClass("scala.collection.Map"))

  /** Whether running `t` can't change the variable of an object, nor a local variable from outside of the method `within`. */
  private def isQuiet(t: tpd.Tree, within: Symbol): Boolean = !t.existsSubTree {
    case Trees.Assign(lhs, _) => !lhs.symbol.owner.isTerm || within.exists && !lhs.symbol.ownersIterator.contains(within)
    case Function(_, _) => false // its body is part of the tree
    case n: tpd.New => !(isScala(n.tpe.typeSymbol) || isPlainCaseClass(n.tpe.typeSymbol) || isQuietClass(n.tpe.typeSymbol))
    case s: (tpd.Ident | tpd.Select) if s.symbol.exists && s.symbol.is(Lazy) && !s.symbol.is(Module) => !isScala(s.symbol)
    case s: (tpd.Ident | tpd.Select) if s.symbol.exists && s.symbol.is(Method) && !s.symbol.isConstructor =>
      val m = s.symbol
      !(isStable(m) || isScala(m) && !(s match { case Trees.Select(q, _) => isCode(q.tpe, m.name.toString) case _ => false }) ||
        isPure(m) && !m.is(Deferred) || !isScala(m) && m.owner.isClass && m.is(Synthetic) && m.name == nme.apply && isPlainCaseClass(m.owner.linkedClass) || isQuiet(m))
    case _ => false
  }

  /** Whether the instances of the case class `cls` have no other code to run than their preconditions. */
  private def isPlainCaseClass(cls: Symbol): Boolean = cls.isClass && cls.is(Case) && (definitionOf(cls) match {
    case Some(Trees.TypeDef(_, impl: tpd.Template)) => impl.body.forall {
      case _: tpd.DefDef | _: tpd.TypeDef => true
      case vd: tpd.ValDef => vd.symbol.is(ParamAccessor)
      case _ => false
    } && impl.parents.forall(p => isScala(p.tpe.typeSymbol) || p.tpe.typeSymbol == defn.ObjectClass || nameOf(p.tpe.typeSymbol) == "java.io.Serializable")
    case _ => false
  })

  private val quietClasses = LinkedHashMap.empty[Symbol, Boolean]

  /** Whether creating an instance of the class `cls` can't change the variable of another object, as `isQuiet` for a method. */
  private def isQuietClass(cls: Symbol): Boolean = cls.isClass && quietClasses.getOrElse(cls, {
    quietClasses(cls) = false
    quietClasses(cls) = !isScala(cls) && !cls.primaryConstructor.info.paramInfoss.flatten.exists(isByName) && (definitionOf(cls) match {
      case Some(Trees.TypeDef(_, impl: tpd.Template)) =>
        impl.parents.forall(p => p.tpe.typeSymbol == defn.ObjectClass || nameOf(p.tpe.typeSymbol) == "java.io.Serializable") && impl.body.forall {
          case _: tpd.DefDef | _: tpd.TypeDef => true
          case vd: tpd.ValDef => vd.symbol.is(Lazy) || isQuiet(vd.rhs, NoSymbol)
          case t => isQuiet(t, NoSymbol)
        }
      case _ => false
    })
    quietClasses(cls)
  })

  private val getting = LinkedHashSet.empty[Symbol]
  private val getters = LinkedHashMap.empty[Symbol, Boolean]

  /** Whether `sym` can't be overridden, and only computes its result from the state. */
  private def isGetter(sym: Symbol): Boolean = sym.exists && sym.is(Method) && getters.getOrElse(sym, {
    getters(sym) = false // recursive functions are not
    def size(t: tpd.Tree) = { var n = 0; t.foreachSubTree(_ => n += 1); n }
    getters(sym) = !sym.isConstructor && isFinalMethod(sym) && !isScala(sym) && repOf(sym.info.finalResultType) != xt.UnitType() &&
      body(sym).exists { (params, rhs) =>
        size(rhs) <= 60 && {
          given SourcePosition = rhs.sourcePos
          val vals = params.map(p => xt.ValDef.fresh(p.name.show, repOf(p.info)).toVariable)
          def any(name: String) = xt.ValDef.fresh(name, Obj).toVariable
          valueNow(sym, vals, Env(None, thiss = if (sym.owner.isClass) List(sym.owner -> any("this")) else Nil, version = Some(any("state")))).isDefined
        }
      }
    getters(sym)
  })

  private def isFinalMethod(sym: Symbol): Boolean = isFinal(sym) || sym.owner.isClass && sym.owner.is(Final)

  /** The value of the getter `sym` in the state of `ctx`. */
  private def valueNow(sym: Symbol, args: Seq[xt.Expr], ctx: Env): Option[xt.Expr] =
    if (!getting.add(sym)) None
    else try body(sym).flatMap { (params, rhs) =>
      val rep = repOf(sym.info.finalResultType)
      specify(rhs)(using ctx.copy(vals = ctx.vals ++ (params zip args))).map(convert(_, repOf(rhs.tpe), rep)(using rhs.sourcePos))
    } finally getting -= sym

  private def repOfResult(sym: Symbol, rep: xt.Type): xt.Type =
    if (!sym.exists || sym.isConstructor && !isModelled(sym)) rep else if (sym.isConstructor) Obj else repOf(sym.info.finalResultType)

  /* ==== Stable methods ==== */

  /** Why the result of the `@stable` method `sym` may change while no `@changesStable` method runs, or None if it can't.
    * `seen` are the methods that are being checked. */
  private def instability(sym: Symbol, seen: Set[Symbol]): Option[String] = body(sym) match {
    case _ if seen(sym) => None
    case None => Some(s"the body of ${sym.name.show} is not known")
    case Some((_, rhs)) => instability(rhs, seen + sym)
  }

  private def firstOf(ts: List[tpd.Tree], seen: Set[Symbol]): Option[String] = ts.iterator.map(instability(_, seen)).find(_.isDefined).flatten

  private def instability(t: tpd.Tree, seen: Set[Symbol]): Option[String] = t match {
    case _ if t.isType || t.isEmpty => None
    case _: tpd.Literal | _: tpd.This | _: tpd.Super | _: tpd.Import => None
    case Trees.Typed(e, _) => instability(e, seen)
    case Trees.NamedArg(_, e) => instability(e, seen)
    case Trees.Inlined(_, bindings, e) => firstOf(bindings :+ e, seen)
    case Trees.Block(stats, e) if Function.unapply(t).isEmpty => firstOf(stats :+ e, seen)
    case vd: tpd.ValDef if !vd.symbol.is(Lazy) => instability(vd.rhs, seen)
    case Trees.If(c, a, b) => firstOf(List(c, a, b), seen)
    case Trees.Match(sel, cases) => firstOf(sel :: cases.flatMap(cd => List(cd.guard, cd.body)), seen)
    case Trees.WhileDo(c, b) => firstOf(List(c, b), seen)
    case Trees.SeqLiteral(es, _) => firstOf(es, seen)
    case Trees.Return(e, _) => instability(e, seen)
    case Trees.Assign(lhs, rhs) if lhs.symbol.owner.isTerm => instability(rhs, seen)
    case Trees.Assign(lhs, _) => Some(s"it changes ${lhs.symbol.name.show}")
    case id: tpd.Ident if id.symbol.owner.isTerm && !id.symbol.is(Method) => None
    case _: tpd.Ident | _: tpd.Select | _: tpd.Apply | _: tpd.TypeApply =>
      val fun = tpd.methPart(t)
      val sym = fun.symbol
      val qual = (fun match {
        case Trees.Select(q, _) => Some(q)
        case id: tpd.Ident => tpd.desugarIdent(id) match { case Trees.Select(q, _) => Some(q) case _ => None }
        case _ => None
      }).filterNot(q => q.isType || q.isInstanceOf[tpd.New] || q.symbol.is(Package))
      val name = sym.name.decode.toString
      def rest = firstOf(qual.toList ++ tpd.termArgss(t).flatten.map { case Function(_, body) => body case a => a }, seen)
      if (!sym.exists) Some(s"${t.show} is not known")
      else if (isVariable(sym)) (if (sym.owner.isClass) changesOf(sym, ofContents = false) else None).orElse(firstOf(qual.toList, seen))
      else if (isScala(sym) && sym.is(Method) && qual.exists(q => hasContents(q.tpe))) qual.get match {
        case q: (tpd.Ident | tpd.Select) if q.symbol.owner.isClass && !q.symbol.is(Method) && (readers(name) || name == "getOrElse") && !tpd.termArgss(t).flatten.exists(a => isCode(a.tpe)) =>
          changesOf(q.symbol, ofContents = true).orElse(rest)
        case q => Some(s"${q.show} may change")
      }
      else if (isPure(sym) || caseClassOf(sym, tpd.termArgss(t).flatten.size).isDefined) rest
      else if (isScala(sym) && isValue(qual, sym)) rest
      else if (!isScala(sym) && isFinalMethod(sym) && body(sym).isDefined) instability(sym, seen).orElse(rest)
      else Some(s"it calls ${sym.name.decode.show}, which is not @stable")
    case _ => Some("it has code that is not supported")
  }

  /** Whether the method `sym` of Scala's library or of `java.lang` only computes with immutable values. */
  private def isValue(qual: Option[tpd.Tree], sym: Symbol): Boolean =
    Set("scala.math.package", "java.lang.Math", "scala.Predef")(nameOf(sym.owner)) && !Set("println", "print", "printf")(sym.name.toString) || qual.exists { q =>
      val t = q.tpe.widenExpr.widen
      repOf(t) != Obj && repOf(t) != xt.UnitType() || t.derivesFrom(defn.OptionClass) || t.derivesFrom(requiredClass("scala.collection.immutable.Iterable")) && !isCode(t, "size")
    }

  /** Whether the values of this type of Scala's library have elements that may change. */
  private def hasContents(tpe: Type): Boolean = {
    val t = tpe.widenExpr.widen
    t.derivesFrom(defn.ArrayClass) || t.derivesFrom(requiredClass("scala.collection.IterableOnce")) && !t.derivesFrom(requiredClass("scala.collection.immutable.Iterable")) && !t.derivesFrom(defn.OptionClass)
  }

  /** Why the variable `sym`, or the elements of this collection, may change outside of the `@changesStable` methods. */
  private def changesOf(sym: Symbol, ofContents: Boolean): Option[String] = {
    val name = sym.name.show
    if (!sym.is(Private)) return Some(s"$name is not private")
    var found = Option.empty[String]
    // Those that may see a private field: the top-level class and its companion
    val top = sym.topLevelClass
    val roots = List(top, top.linkedClass).filter(_.exists).flatMap(sourceTrees.get(_).orElse(treeOf(top)))
    if (roots.isEmpty) return Some(s"the class of $name is not known")
    def isField(t: tpd.Tree) = t match { case _: tpd.Ident | _: tpd.Select => t.symbol == sym case _ => false }
    def visit(t: tpd.Tree, allowed: Boolean, in: String): Unit = {
      def children(t: tpd.Tree): Unit = new tpd.TreeTraverser {
        override def traverse(c: tpd.Tree)(using DottyContext): Unit = if (c eq t) traverseChildren(c) else visit(c, allowed, in)
      }.traverse(t)
      def change(what: String) = if (!allowed && found.isEmpty) found = Some(s"$what in $in, which is not @changesStable")
      t match {
        case dd: tpd.DefDef if dd.symbol.owner.isClass && !dd.symbol.isConstructor =>
          visit(dd.rhs, isAnnotated(dd.symbol, "changesStable"), dd.symbol.name.show)
        case Trees.Assign(lhs, rhs) if isField(lhs) => change(s"$name is assigned"); children(lhs); visit(rhs, allowed, in)
        case Trees.Select(q, m) if ofContents && isField(q) && t.symbol.is(Method) =>
          if (!readers(m.decode.toString) && m.decode.toString != "getOrElse") change(s"${m.decode} may change $name")
          children(q)
        case vd: tpd.ValDef if vd.symbol == sym => children(vd)
        case _ if ofContents && isField(t) => if (found.isEmpty) found = Some(s"$name may be changed through another reference, from $in")
        case _ => children(t)
      }
    }
    roots.foreach(visit(_, allowed = false, top.name.show))
    found
  }

  /* ==== Units ==== */

  private def procedure(sym: Symbol, name: String, cls: Symbol, tree: tpd.Tree)(code: Env ?=> xt.Expr): Unit = {
    given pos: SourcePosition = tree.sourcePos
    val proc = new Procedure
    val shared = sharedVariables(tree)
    val self = xt.ValDef.fresh("this", Obj).setPos(pos)
    proc.classes = cls.ownersIterator.filter(o => o.isClass && !o.is(Package)).toList
    val changes = sym.is(Method) && isAnnotated(sym, "changesStable")
    if (changes) proc.epoch = Some(xt.ValDef.fresh("epoch", Obj).setPos(pos))
    given env: Env = Env(Some(proc), shared = shared, thiss = List(cls -> self.toVariable), changesStable = changes,
      epoch = Some(proc.epoch.getOrElse(self).toVariable)) // any value: only the later ones have to differ
    // The variables of the classes that enclose the method, which it uses through `this`
    def add(s: Symbol, th: Symbol): Unit =
      if (s.exists && isVariable(s) && s.owner.isClass && !proc.heap.contains((s, th)) && (th == cls || cls.ownersIterator.contains(th)) && th.derivesFrom(s.owner))
        proc.heap((s, th)) = xt.ValDef.fresh(s.name.show, repOf(s.info.finalResultType)).setPos(pos)
    new tpd.TreeTraverser {
      private def field(t: tpd.Tree, th: Symbol): Unit = add(t.symbol, th)
      // The contract of a method of `this` may depend on its variables
      private def contract(s: Symbol, th: Symbol): Unit =
        if (s.exists && s.is(Method) && !isScala(s)) (s +: s.allOverriddenSymbols.toList).foreach { s =>
          definitionOf(s) match {
            case Some(dd: tpd.DefDef) if !dd.rhs.isEmpty =>
              val (reqs, posts, _) = bodySpecs(dd.rhs)
              (reqs ++ posts).foreach(variablesIn(_).filter(_.owner.isClass).foreach(add(_, th)))
            case _ =>
          }
          if (isFinalMethod(s)) ContractsExtraction.this.body(s).foreach((_, rhs) => variablesIn(rhs).filter(_.owner.isClass).foreach(add(_, th)))
        }
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match {
          case Trees.Select(th: tpd.This, _) => field(t, th.symbol); contract(t.symbol, th.symbol)
          case id: tpd.Ident if id.symbol.exists && id.symbol.owner.isClass => tpd.desugarIdent(id) match {
            case Trees.Select(th: tpd.This, _) => field(id, th.symbol); contract(id.symbol, th.symbol)
            case _ =>
          }
          case Trees.Assign(lhs, _) if lhs.symbol.exists && lhs.symbol.owner.isClass => proc.assignedFields += lhs.symbol
          case vd: tpd.ValDef if vd.symbol.is(Mutable) => relationsOf(vd.symbol).foreach(_.fields.foreach(add(_, cls)))
          case _ =>
        }
        traverseChildren(t)
      }
      if (sym.is(Method)) contract(sym, cls)
    }.traverse(tree)
    if (sym == cls) relationsIn(cls).foreach { r => r.fields.foreach(add(_, cls)); proc.assignedFields ++= r.fields }
    // The variables that are in relation with those
    var size = -1
    while (size != proc.heap.size) {
      size = proc.heap.size
      proc.heap.keys.toSeq.foreach { (s, th) => relationsIn(th).filter(_.fields(s)).foreach(_.fields.foreach(add(_, th))) }
    }
    proc.relations = proc.heap.keys.toSeq.map(_._2).distinct.flatMap(th =>
      relationsIn(th).filter(r => proc.heap.contains((r.sym, th))).map(_ -> th))
    val before = checks
    val isKnown = if (implementing(cls)) Seq(xt.Assume(isInstance(cls, self.toVariable), xt.UnitLiteral().setPos(pos)).setPos(pos)) else Nil
    // A constructor establishes the relations
    val main = seq(isKnown ++ (if (sym == cls) Nil else assumeRelations(withLocals = false)(using env, pos)), code)
    val timed = proc.epoch.foldRight(main)((e, b) => xt.LetVar(e, unknown(Obj, "epoch"), b).setPos(pos))
    val body = proc.heap.toSeq.foldRight(xt.LetVar(proc.version.setPos(pos), unknown(Obj, "state"), xt.LetVar(proc.contents.setPos(pos), unknown(Obj, "contents"),
      xt.LetVar(proc.elements.setPos(pos), unknown(Obj, "elements"), timed).setPos(pos)).setPos(pos)).setPos(pos): xt.Expr) { case (((field, _), vd), b) => xt.LetVar(vd, anyValueOf(field), b).setPos(pos) }
    if (checks > before || vacuity) {
      val whole = seq(Seq(body), endCheck)
      // Each region is verified in a function of its own, where the others are not relevant
      val parts = None +: proc.regions.toSeq.map(Some(_))
      parts.foreach { region =>
        splitNumbers(forgetElements(simplify(select(whole, region, proc.regions))), proc).map(forgetElements).filter(xt.exprOps.exists(isCheck)).foreach { part =>
          val used = xt.exprOps.variablesOf(part)
          val params = (self +: proc.unknowns.toSeq).filter(vd => used(vd.toVariable))
          procedures += xt.exprOps.freshenSignature(new xt.FunDef(stainless.ast.SymbolIdentifier(name), Seq.empty, params,
            xt.UnitType(), part, Seq(xt.Wrapping, frontend.ContractsOnly.Flag)).setPos(pos))
        }
      }
    }
  }

  /** `e` where the values that are computed and never used are others, that are simpler: only their checks matter. */
  private def forgetResults(e: xt.Expr): xt.Expr = {
    def zero(tpe: xt.Type): Option[xt.Expr] = tpe match {
      case xt.FPType(8, 24) => Some(xt.Float32Literal(0f))
      case xt.FPType(11, 53) => Some(xt.Float64Literal(0.0))
      case xt.BVType(true, n) => Some(xt.BVLiteral(true, 0, n))
      case xt.IntegerType() => Some(xt.IntegerLiteral(0))
      case _ => None
    }
    /** Evaluates `args`, of these types, for their checks. */
    def all(args: Seq[(xt.Expr, xt.Type)], last: xt.Expr): xt.Expr = args.filter((a, _) => xt.exprOps.exists(isKept)(a)).foldRight(last) {
      case ((a, tpe), b) => xt.Let(xt.ValDef.fresh("unused", tpe).copiedFrom(a), checksOf(a, tpe).getOrElse(a), b).copiedFrom(a)
    }
    /** An expression of this type with the checks of `e`. None if `e` stays. */
    def checksOf(e: xt.Expr, tpe: xt.Type): Option[xt.Expr] = e match {
      case _: xt.Literal[?] => None
      case _ if !xt.exprOps.exists(isKept)(e) => zero(tpe).map(_.copiedFrom(e))
      case xt.Assert(p, what, b) => checksOf(b, tpe).map(xt.Assert(p, what, _).copiedFrom(e))
      case xt.Assume(p, b) => checksOf(b, tpe).map(xt.Assume(p, _).copiedFrom(e))
      case xt.Let(vd, v, b) => checksOf(b, tpe).map(xt.Let(vd, v, _).copiedFrom(e))
      case xt.LetVar(vd, v, b) => checksOf(b, tpe).map(xt.LetVar(vd, v, _).copiedFrom(e))
      case xt.Block(es, b) => checksOf(b, tpe).map(xt.Block(es, _).copiedFrom(e))
      case xt.IfExpr(c, a, b) => (checksOf(a, tpe), checksOf(b, tpe)) match {
        case (None, None) => None
        case (x, y) => Some(xt.IfExpr(c, x.getOrElse(a), y.getOrElse(b)).copiedFrom(e))
      }
      case xt.FPAdd(_, l, r) => zero(tpe).map(z => all(Seq(l -> tpe, r -> tpe), z.copiedFrom(e)))
      case xt.FPSub(_, l, r) => zero(tpe).map(z => all(Seq(l -> tpe, r -> tpe), z.copiedFrom(e)))
      case xt.FPMul(_, l, r) => zero(tpe).map(z => all(Seq(l -> tpe, r -> tpe), z.copiedFrom(e)))
      case xt.FPDiv(_, l, r) => zero(tpe).map(z => all(Seq(l -> tpe, r -> tpe), z.copiedFrom(e)))
      case fi: xt.FunctionInvocation => functions.valuesIterator.find(_.id == fi.id).flatMap(fd =>
        zero(tpe).map(z => all(fi.args zip fd.params.map(_.tpe), z.copiedFrom(e))))
      case _ => None
    }
    val res = xt.exprOps.postMap {
      case l @ xt.Let(vd, v, body) if !xt.exprOps.variablesOf(body)(vd.toVariable) => checksOf(v, vd.tpe).map(xt.Let(vd, _, body).copiedFrom(l))
      case _ => None
    } (e)
    val simpler = simplify(res)
    if (simpler == e) e else forgetResults(simpler)
  }

  /** `e` without the facts about the elements that are stored in arrays, for the types of elements that are never read, or
    * only to be stored. */
  private def forgetElements(e: xt.Expr): xt.Expr = {
    val ids = functions.collect { case ((NoSymbol, name), fd) if name.startsWith("element_") => fd.id }
    ids.foldLeft(e) { (e, id) =>
      def isStored(pred: xt.Expr) = pred match { case xt.Equals(xt.FunctionInvocation(`id`, _, _), _) => true case _ => false }
      if (!xt.exprOps.exists { case xt.Assume(p, _) => isStored(p) case _ => false } (e)) e
      else {
        val without = forgetResults(simplify(xt.exprOps.postMap { case xt.Assume(p, body) if isStored(p) => Some(body) case _ => None } (e)))
        if (xt.exprOps.exists { case xt.FunctionInvocation(`id`, _, _) => true case _ => false } (without)) e else without
      }
    }
  }

  /** The checks of `e` that are not about floating-point numbers, without what is known of these numbers, which is hard for
    * the solvers and of little use there: only the conditions of the code depend on them, and may be true or false.
    * Then the other checks. */
  private def splitNumbers(e: xt.Expr, proc: Procedure): Seq[xt.Expr] = {
    def isFP(t: xt.Type) = t.isInstanceOf[xt.FPType]
    def isOperation(e: xt.Expr) = e match {
      case _: xt.FPLessThan | _: xt.FPLessEquals | _: xt.FPGreaterThan | _: xt.FPGreaterEquals | _: xt.FPEquals | _: xt.FPIsNaN | _: xt.FPIsInfinite => true
      case _ => false
    }
    // A boolean may be the result of a comparison, and `assert(p)` is `if (!p) assert(false)`
    def isAbout(pred: xt.Expr) = xt.exprOps.exists {
      case v: xt.Variable => isFP(v.tpe) || v.tpe == xt.BooleanType()
      case xt.BooleanLiteral(b) => !b
      case e => isOperation(e)
    } (pred)
    def isFact(pred: xt.Expr) = xt.exprOps.exists(isOperation)(pred) &&
      !xt.exprOps.exists { case v: xt.Variable => !isFP(v.tpe) case _: xt.FunctionInvocation => true case _ => false } (pred)
    val predicates = xt.exprOps.collect[xt.Expr] { case xt.Assert(p, _, _) => Set(p) case _ => Set.empty } (e)
    // An integer that comes from such a number depends on all that is known of it
    val hasConversions = xt.exprOps.exists {
      case xt.FunctionInvocation(id, _, args) => functions.valuesIterator.exists(fd => fd.id == id && fd.params.exists(p => isFP(p.tpe)) && fd.returnType.isInstanceOf[xt.BVType])
      case _ => false
    } (e)
    if (hasConversions || !xt.exprOps.exists(isOperation)(e) || predicates.forall(isAbout)) Seq(e)
    else {
      val others = simplify(xt.exprOps.postMap {
        case xt.Assert(p, _, body) if isAbout(p) => Some(body)
        case xt.Assume(p, body) if isFact(p) => Some(body)
        case _ => None
      } (e))
      val abstracted = simplify(xt.exprOps.postMap {
        case e if isOperation(e) =>
          val any = xt.ValDef.fresh("compared", xt.BooleanType()).setPos(e)
          proc.unknowns += any
          Some(any.toVariable.setPos(e))
        case _ => None
      } (others))
      if (!predicates.exists(isAbout)) Seq(abstracted)
      // What the first part checks is known in the second one: both follow the order of the code
      else Seq(abstracted, xt.exprOps.postMap {
        case a @ xt.Assert(p, _, body) if !isAbout(p) => Some(xt.Assume(p, body).copiedFrom(a))
        case _ => None
      } (e))
    }
  }

  /** Stainless checks that the divisor is not zero. */
  private def divisor(op: xt.Expr => xt.Expr, by: xt.Expr): xt.Expr = {
    by match { case xt.BVLiteral(_, value, _) if value.nonEmpty => case _ => checks += 1 }
    op(by)
  }

  private lazy val vacuity = inoxCtx.options.findOptionOrDefault(frontend.optVacuity)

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

  /** Takes the invariants of the loops, and those of the local variables, out of the code. */
  private object withoutLocalSpecs extends tpd.TreeMap {
    private object Invariant {
      def unapply(t: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = t match {
        case Trees.Apply(Trees.Select(Trees.Apply(_, List(loop)), _), List(cond)) if isOfStainless(t.symbol, "invariant") || isOfStainless(t.symbol, "noReturnInvariant") => Some((loop, cond))
        case _ => None
      }
    }
    override def transform(t: tpd.Tree)(using DottyContext): tpd.Tree = t match {
      case Invariant(loop, cond) =>
        val res = stripped(transform(loop))
        loopInvariants.put(res, conjuncts(cond) ++ Option(loopInvariants.get(res)).getOrElse(Nil))
        res
      case Trees.Block(stats, _) =>
        // Those at the start of a method are its preconditions
        val (first, others) = stats.span(s => isErasedRequire(s) || s.isInstanceOf[tpd.Import])
        val defined = stats.collect { case vd: tpd.ValDef if vd.symbol.is(Mutable) => vd.symbol }.toSet
        val specs = others.collect { case r: tpd.Apply if isErasedRequire(r) => r -> conjuncts(r.args.head).map(c => subject(c, defined).map(_ -> c)) }
          .filter(_._2.forall(_.isDefined)).toMap
        specs.values.flatten.flatten.foreach((s, c) => if (!localSpecs.getOrElse(s, Nil).exists(_.sourcePos == c.sourcePos)) localSpecs(s) = localSpecs.getOrElse(s, Nil) :+ c)
        super.transform(if (specs.isEmpty) t else tpd.cpy.Block(t)(first ++ others.filter { case r: tpd.Apply => !specs.contains(r) case _ => true }, t.asInstanceOf[tpd.Block].expr))
      case _ => super.transform(t)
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

  /** The methods of libraries whose contracts are trusted, by class. */
  def modelled: Seq[(String, Seq[String])] =
    models.keys.toSeq.groupBy(_.owner).toSeq.map((c, ms) => nameOf(c) -> ms.map(m => if (m.isConstructor) "a constructor" else m.name.show))

  /** The functions that verify the definitions of each of these parts of a compilation unit. */
  def extract(unit0: tpd.Tree, parts0: Seq[Seq[tpd.Tree]]): Seq[Seq[xt.FunDef]] = {
    val unit = withoutLocalSpecs.transform(unit0)
    val parts = parts0.map(_.map(withoutLocalSpecs.transform(_)))
    new tpd.TreeTraverser {
      override def traverse(t: tpd.Tree)(using DottyContext): Unit = {
        t match { case d: tpd.MemberDef => sourceTrees(d.symbol) = d; case _ => }
        traverseChildren(t)
      }
    }.traverse(unit)
    val res = parts.map { part =>
      procedures.clear()
      part.foreach { case td: tpd.TypeDef if td.isClassDef => classDef(td) case _ => }
      procedures.toSeq
    }
    res.map(functions.values.toSeq ++ _)
  }
}

object ContractsExtraction {
  /** Whether `sym` has the contracts of a class of a library, or is the companion object of such a trait. */
  def isModel(sym: Symbol)(using DottyContext): Boolean =
    List(sym, sym.linkedClass).exists(s => s.exists && s.annotations.exists(_.symbol.showFullName == "stainless.annotation.contracts.model"))
}
