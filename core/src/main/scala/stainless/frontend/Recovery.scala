package stainless
package frontend

import inox.collections.*

import utils.{StringUtils, XLangDependenciesFinder}
import extraction.xlang.trees as xt
import inox.utils.Position
import stainless.ast.SymbolIdentifier
import stainless.extraction.oo.{DefinitionTraverser, Trees}
import stainless.utils.XLangDependenciesFinder.{DependencyInfo, IdentifierKind}

object DebugSectionRecovery extends inox.DebugSection("recovery")

/** The result of the recovery process, either:
  *
  * - [[RecoveryResult.Success]] with the newly recovered symbols
  * - [[RecoveryResult.Failure]] with a list of irrecoverable definitions and their associated missing dependencies
  */
sealed abstract class RecoveryResult
object RecoveryResult {
  final case class Success(symbols: xt.Symbols) extends RecoveryResult
  // For each definition, the symbol we could not find as well as its occurrences
  final case class Failure(failures: Seq[(xt.Definition, Set[Identifier])]) extends RecoveryResult
}

/** Attempts to use various strategies to recover valid symbols in the presence of missing dependencies */
class Recovery(symbols: xt.Symbols)(using val context: inox.Context) {
  import context.reporter
  private given givenDebugSection: DebugSectionRecovery.type = DebugSectionRecovery
  private given givenPrinterOptions: xt.PrinterOptions = xt.PrinterOptions.fromContext(context)

  import RecoveryResult._

  private val strategy: RecoveryStrategy = RecoverExternTypes

  /** Whether GenC compiles this `@gencVisible` function, whose dependencies thus have to be supported. */
  private def isCompiledByGenC(fd: xt.FunDef): Boolean =
    fd.flags.contains(xt.GencVisible) && !fd.flags.exists(f => f.name == "cCode.function" || f.name == "cCode.drop")

  def recover(missings: Map[Identifier, Set[Identifier]]): RecoveryResult = {
    val definitions = (
      symbols.functions.values ++
      symbols.classes.values ++
      symbols.typeDefs.values
    ).toSeq

    val recovered = definitions map {
      // GenC compiles this function, whose body is thus not dropped
      case fd: xt.FunDef if (missings contains fd.id) && isCompiledByGenC(fd) =>
        Left((fd, missings(fd.id)))

      case d if missings contains d.id =>
        reporter.debug(
          s"\nFound definition with missing dependencies: " +
          s"${d.id.asString} -> ${missings(d.id) map (_.asString) mkString ", "}\n" +
          s" - Attempting recovery..."
        )

        strategy.recover(d, missings(d.id)) match {
          case Left((d, missing)) =>
            reporter.debug(" => FAIL")
            Left((d, missing))

          case Right(result) =>
            reporter.debug(" => SUCCESS")
            reporter.debug(" > Original:")
            reporter.debug(StringUtils.indent(d.asString, 4))
            reporter.debug("")
            reporter.debug(" > Recovered:")
            reporter.debug(StringUtils.indent(result.asString, 4))
            reporter.debug("")
            Right(result)
        }

      case d => Right(d)
    }

    val (errors, defs) = recovered partition (_.isLeft)
    if (errors.nonEmpty) {
      Failure(errors collect { case Left(err) => err })
    } else {
      val classes = defs collect { case Right(cd: xt.ClassDef) => cd }
      val functions = defs collect { case Right(fd: xt.FunDef) => fd }
      val typeDefs = defs collect { case Right(td: xt.TypeDef) => td }

      Success(xt.NoSymbols.withClasses(classes).withFunctions(functions).withTypeDefs(typeDefs))
    }
  }
}

object Recovery {
  /** Flags the definitions of a compiled dependency, read from TASTy. They may refer to what Stainless does not
    * support, and are recovered as if they were `@extern`. */
  val FromDependency: xt.Flag = xt.Annotation("fromDependency", Seq.empty)

  /** Flags the definitions of a compiled dependency that are `@extern` only because Stainless does not support them,
    * and not because their author wrote so. */
  val Opaque: xt.Flag = xt.Annotation("opaqueDependency", Seq.empty)

  def recover(symbols: xt.Symbols)(using ctx: inox.Context): xt.Symbols = {
    val recovered = recoverMissing(symbols)
    checkOpaqueCalls(recovered)
    recovered
  }

  /** Rejects the code that uses the result of an opaque function of a dependency, directly or through other functions
    * of the dependency.
    *
    * An `@extern` function has the same result each time that it is called with the same arguments. Those who write
    * `@extern` are responsible for this, but nobody has checked it for a function that Stainless happens not to
    * support, such as one that reads a clock or a variable. The user has to state it, with a wrapper. */
  private def checkOpaqueCalls(symbols: xt.Symbols)(using ctx: inox.Context): Unit = {
    def isUnpredictable(fd: xt.FunDef): Boolean =
      fd.flags.contains(Opaque) && !fd.flags.contains(xt.IsPure) && fd.returnType != xt.UnitType() &&
        !fd.flags.exists { case xt.IsField(_) => true case _ => false }

    val opaque = symbols.functions.values.filter(isUnpredictable).map(_.id).toOrderedSet
    if (opaque.nonEmpty) {
      def dependencies(d: xt.Definition) = (new XLangDependenciesFinder)(d)
      val (inDependencies, others) =
        (symbols.functions.values ++ symbols.classes.values ++ symbols.typeDefs.values).toSeq
          .partition(_.flags.contains(FromDependency))

      val callers = inDependencies.collect {
        case fd: xt.FunDef if !fd.flags.contains(xt.Extern) => fd.id -> dependencies(fd).keySet
      }
      var unpredictable = opaque
      var changed = true
      while (changed) {
        val more = callers.collect { case (id, deps) if !unpredictable(id) && deps.exists(unpredictable) => id }
        unpredictable = unpredictable ++ more
        changed = more.nonEmpty
      }

      for (d <- others; (id, info) <- dependencies(d).toSeq.sortBy(_._1.fullName) if unpredictable(id)) {
        val reason = if (opaque(id)) "is not supported" else "calls a method that is not supported"
        ctx.reporter.error(info.positions.headOption.getOrElse(d.getPos),
          s"${id.fullName} is a method of a compiled dependency that $reason by Stainless: its result may differ between calls. " +
            "Call it in an @extern function, which is @pure if its result only depends on its arguments.")
      }
      ctx.reporter.terminateIfError()
    }
  }

  private def recoverMissing(symbols: xt.Symbols)(using ctx: inox.Context): xt.Symbols = {
    val allDefs = (
      symbols.functions.values ++
      symbols.classes.values ++
      symbols.typeDefs.values
    ).toSeq

    val missings = allDefs.flatMap { defn =>
      val missingDeps = findMissingDeps(defn, symbols)
      if (missingDeps.isEmpty) None
      else Some(defn.id -> missingDeps)
    }.toOrderedMap

    if (missings.isEmpty) {
      symbols
    } else {
      val recovery = new Recovery(symbols)
      val recovered = recovery.recover(missings.view.mapValues(_.keySet).toOrderedMap) match {
        case RecoveryResult.Success(recovered) =>
          recovered

        case RecoveryResult.Failure(errors) =>
          reportMissingDependencies(errors, missings)
          hintExternClasses(errors, missings)
          ctx.reporter.fatalError(s"Cannot recover from missing dependencies")
      }

      symbols ++ recovered
    }
  }

  private def findMissingDeps(defn: xt.Definition, symbols: xt.Symbols): Map[Identifier, DependencyInfo] = {
    val finder = new XLangDependenciesFinder
    val deps = finder(defn)
    deps.filter { case (dep, _) =>
      !symbols.classes.contains(dep) &&
      !symbols.functions.contains(dep) &&
      !symbols.typeDefs.contains(dep)
    }
  }

  private def reportMissingDependencies(errs: Seq[(xt.Definition, Set[Identifier])], missings: Map[Identifier, Map[Identifier, DependencyInfo]])(using ctx: inox.Context): Unit = {
    for (((definition, unknowns), ix) <- errs.sortBy(_._1.id.fullName).zipWithIndex) {
      val info = missings(definition.id)
      assert(unknowns.subsetOf(info.keySet))
      ctx.reporter.error(definition.getPos, s"${definition.id.name} depends on missing dependencies:")
      val missingInfo = info.filter(p => unknowns(p._1)).toSeq.sortBy(_._1.fullName)
      for ((unknId, info) <- missingInfo) {
        reportMissingDependency(unknId, info)
      }

      if (ix < errs.size - 1) {
        ctx.reporter.error("")
      }
    }
  }

  private def hintExternClasses(errs: Seq[(xt.Definition, Set[Identifier])], missings: Map[Identifier, Map[Identifier, DependencyInfo]])(using ctx: inox.Context): Unit = {
    val missing = errs.flatMap(_._2).toOrderedSet
    val someClass = missings.values.flatten.toSeq
      .sortBy(_._1.fullName)
      .find { case (id, info) => missing(id) && info.kind == IdentifierKind.Class }
      .map(_._1)
    someClass match {
      case Some(cls) =>
        ctx.reporter.error(
          s"""
            |Hint: to use a class reported as unknown, you may create a new class wrapping it in a field, annotated with @extern.
            |For instance:
            |    import stainless.annotation.extern
            |    class ${cls.name}(@extern underlying: ${cls.fullName}) {
            |      // ... methods
            |    }
            |See https://epfl-lara.github.io/stainless/wrap.html for more information.""".stripMargin)
      case None =>
    }
  }

  private def reportMissingDependency(id: Identifier, info: DependencyInfo)(using ctx: inox.Context): Unit = {
    def cap(str: String): String = if (str.isEmpty) str else s"${str(0).toUpper}${str.drop(1)}"

    val kindStr = info.kind match {
      case IdentifierKind.Class => "class"
      case IdentifierKind.TypeDef => "type definition"
      case IdentifierKind.MethodOrFunction => "method"
      case IdentifierKind.TypeSelection => "type selection"
    }
    val hint = {
      id match {
        case s: SymbolIdentifier =>
          val orig = s.symbol.path.headOption.filter(hd => hd == "java" || hd == "scala").map(cap)
          orig.map { orig =>
            s"Hint: this $kindStr comes from the $orig standard library and is currently not supported."
          }
        case _ => None
      }
    }
    ctx.reporter.error(s"${cap(kindStr)} ${id.name}")
    hint.foreach(ctx.reporter.error)
    for (pos <- info.positions) {
      ctx.reporter.error(pos, "")
    }
  }
}

/** A strategy to recover a definition with missing dependencies */
abstract class RecoveryStrategy {
  type Recovered[Def] = Either[(Def, Set[Identifier]), Def]

  protected def recoverFunction(fd: xt.FunDef, missing: Set[Identifier]): Recovered[xt.FunDef]
  protected def recoverClass(cd: xt.ClassDef, missing: Set[Identifier]): Recovered[xt.ClassDef]
  protected def recoverTypeDef(td: xt.TypeDef, missing: Set[Identifier]): Recovered[xt.TypeDef]

  def recover[Def <: xt.Definition](definition: Def, missing: Set[Identifier]): Recovered[Def] = {
    definition match {
      case fd: xt.FunDef   => recoverFunction(fd, missing).asInstanceOf[Recovered[Def]]
      case cd: xt.ClassDef => recoverClass(cd, missing).asInstanceOf[Recovered[Def]]
      case td: xt.TypeDef  => recoverTypeDef(td, missing).asInstanceOf[Recovered[Def]]
      case as: xt.ADTSort  => sys.error("There should never be any ADTSort at this stage")
    }
  }
}

/** References to unknown class types in `extern` definitions are mapped to BigInt */
object RecoverExternTypes extends RecoveryStrategy {

  private case class ExternType(tpe: xt.Type, isPure: Boolean) {
    def collect(missing: Set[Identifier]): Set[ExternType] = {
      collectMissingTypes(tpe, missing).map(ExternType(_, isPure))
    }
  }

  private object ExternType {
    def apply(vd: xt.ValDef): ExternType = ExternType(vd.tpe, vd.flags contains xt.IsPure)
    def apply(td: xt.TypeDef): ExternType = ExternType(td.rhs, td.flags contains xt.IsPure)
  }

  override protected def recoverFunction(fd: xt.FunDef, missing: Set[Identifier]): Recovered[xt.FunDef] = {
    val isDependency = fd.flags.contains(Recovery.FromDependency)
    if (!fd.flags.contains(xt.Extern) && !isDependency)
      return Left(fd -> missing)

    val externTypes = fd.params.map(ExternType(_)) ++ Seq(ExternType(fd.returnType, fd.flags contains xt.IsPure))
    val missingTypes = externTypes flatMap (_.collect(missing))
    val subst: Map[xt.Type, xt.Type] = missingTypes.map {
      case ExternType(tp, isPure) => tp -> replaceMissingType(tp, isPure)
    }.toOrderedMap

    val returnType = replaceTypes(subst, fd.returnType)

    val recovered = fd.copy(
      params = fd.params.map(vd => vd.copy(tpe = replaceTypes(subst, vd.tpe))),
      returnType = returnType,
      fullBody = xt.NoTree(returnType)
    )
    if (!isDependency) Right(recovered)
    else {
      val isDeclared = fd.flags.contains(xt.Extern) && !fd.flags.contains(Recovery.Opaque)
      val opaque = recovered.copy(flags = (fd.flags ++ (if (isDeclared) Seq() else Seq(xt.Extern, Recovery.Opaque))).distinct)
      // Only the body may be at fault: the specification is then kept
      val specced = opaque.copy(fullBody = xt.exprOps.BodyWithSpecs(fd.fullBody).withBody(xt.NoTree(returnType)).reconstructed)
      val finder = new XLangDependenciesFinder
      Right(if (finder(specced).keySet.exists(missing)) opaque else specced)
    }
  }

  override protected def recoverClass(cd: xt.ClassDef, missing: Set[Identifier]): Recovered[xt.ClassDef] = {
    if (cd.flags.contains(Recovery.FromDependency)) return Right(recoverDependencyClass(cd, missing))

    val (externFields, otherFields) = cd.fields.partition(_.flags contains xt.Extern)
    val (externTypes, otherTypes) = (externFields.map(ExternType(_)), otherFields.map(_.tpe))

     val missingExternTypes = externTypes flatMap (_.collect(missing))
     val subst: Map[xt.Type, xt.Type] = missingExternTypes.map {
       case ExternType(tp, isPure) => tp -> replaceMissingType(tp, isPure)
     }.toOrderedMap

    val recovered = cd.copy(
      fields = cd.fields.map(vd => vd.copy(tpe = replaceTypes(subst, vd.tpe)))
    )

    val stillMissing = otherTypes.flatMap(collectMissingTypes(_, missing)).toOrderedSet

    if (stillMissing.isEmpty) Right(recovered)
    else Left(recovered -> stillMissing.map(_.id))
  }

  /** The fields with an unknown type become `@extern`, and the unknown parents are forgotten. */
  private def recoverDependencyClass(cd: xt.ClassDef, missing: Set[Identifier]): xt.ClassDef = {
    val fields = cd.fields.map { vd =>
      val types = collectMissingTypes(vd.tpe, missing)
      if (types.isEmpty) vd
      else {
        val subst: Map[xt.Type, xt.Type] = types.map(tp => tp -> replaceMissingType(tp, isPure = false)).toOrderedMap
        vd.copy(tpe = replaceTypes(subst, vd.tpe), flags = (vd.flags ++ Seq(xt.Extern, xt.IsVar)).distinct).copiedFrom(vd)
      }
    }
    cd.copy(fields = fields, parents = cd.parents.filter(collectMissingTypes(_, missing).isEmpty)).copiedFrom(cd)
  }

  override protected def recoverTypeDef(td: xt.TypeDef, missing: Set[Identifier]): Recovered[xt.TypeDef] = {
    if (!td.flags.contains(xt.Extern) && !td.flags.contains(Recovery.FromDependency))
      return Left(td -> missing)

     val missingExternTypes = ExternType(td).collect(missing)
     val subst: Map[xt.Type, xt.Type] = missingExternTypes.map {
       case ExternType(tp, isPure) => tp -> replaceMissingType(tp, isPure)
     }.toOrderedMap

    val recovered = td.copy(rhs = replaceTypes(subst, td.rhs))
    Right(recovered)
  }

  private def collectMissingTypes(tpe: xt.Type, missing: Set[Identifier]): Set[xt.ClassType] = {
    xt.typeOps.collect[xt.ClassType] {
      case ct @ xt.ClassType(id, _) if missing contains id => OrderedSet(ct)
      case _ => OrderedSet.empty
    } (tpe)
  }

  /** Replaces the outer types first: a missing type may have missing arguments, as in `HashMap[Class[?], A]`. */
  private def replaceTypes(subst: Map[xt.Type, xt.Type], tpe: xt.Type): xt.Type =
    xt.typeOps.preMap(subst.get)(tpe)

  private def replaceMissingType(tpe: xt.Type, isPure: Boolean): xt.Type = {
    xt.UnknownType(isPure).copiedFrom(tpe)
  }
}
