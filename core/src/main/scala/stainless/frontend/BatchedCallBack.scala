/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package frontend

import stainless.extraction.ExtractionFailed
import stainless.extraction.xlang.{TreeSanitizer, trees as xt}
import stainless.extraction.utils.DebugSymbols
import stainless.utils.LibraryFilter

import inox.collections.toOrderedSet

import scala.util.{Failure, Success, Try}
import scala.concurrent.Await
import scala.concurrent.duration.*

class BatchedCallBack(components: Seq[Component])(using val context: inox.Context) extends CallBack with StainlessReports { self =>
  import context.reporter

  private given givenDebugSection: DebugSectionFrontend.type = DebugSectionFrontend

  private case object PreprocessingTag

  private case class ExtractedFile(file: String, classes: Seq[xt.ClassDef], functions: Seq[xt.FunDef], typeDefs: Seq[xt.TypeDef])
  private var currentFiles = Seq[ExtractedFile]()

  // See `ContractsOnly`
  private case class ProgramPart(part: ContractsOnly.Part, extracted: Option[ExtractedFile], contracts: Seq[xt.FunDef])
  private var parts = Seq[ProgramPart]()
  private val unsupportedParts = scala.collection.mutable.LinkedHashMap.empty[ContractsOnly.Part, ContractsOnly.Reason]
  private var rejections = Seq[ContractsOnly.Reason]()

  private def clear(): Unit = {
    currentFiles = Seq()
    parts = Seq()
    unsupportedParts.clear()
    rejections = Seq()
  }

  override def part(part: ContractsOnly.Part,
                    extracted: Either[ContractsOnly.Reason, (Seq[xt.ClassDef], Seq[xt.FunDef], Seq[xt.TypeDef])],
                    contracts: Seq[xt.FunDef]): Unit = synchronized {
    parts :+= ProgramPart(part, extracted.toOption.map((cs, fs, ts) => ExtractedFile(part.file, cs, fs, ts)), contracts)
    extracted.left.foreach(unsupportedParts(part) = _)
  }

  // The parts may not be known yet
  override def unsupported(reason: ContractsOnly.Reason): Unit = synchronized(rejections :+= reason)

  /** The parts where these errors are are not supported, or all of them if this is unknown. */
  private def reject(reasons: Seq[ContractsOnly.Reason]): Unit = {
    val candidates = parts.filterNot(p => unsupportedParts.contains(p.part)).map(_.part)
    for (reason <- reasons; part <- candidates if part.contains(reason._1) && !unsupportedParts.contains(part))
      unsupportedParts(part) = reason
    if (!candidates.exists(unsupportedParts.contains))
      for (reason <- reasons.headOption; part <- candidates) unsupportedParts(part) = reason
  }

  private def symbolsOf(files: Seq[ExtractedFile]): xt.Symbols = xt.NoSymbols
    .withClasses(files.flatMap(_.classes))
    .withFunctions(files.flatMap(_.functions))
    .withTypeDefs(files.flatMap(_.typeDefs))

  /** The definitions that are verified as usual: the parts that are supported, and only depend on such parts and on
    * compiled dependencies. */
  private def supportedDefinitions(): Seq[ExtractedFile] = {
    var res = Seq[ExtractedFile]()
    var failures = Seq[ContractsOnly.Reason]()
    while ({
      val supported = parts.filterNot(p => unsupportedParts.contains(p.part)).flatMap(_.extracted)
      res = if (supported.isEmpty) Seq() else supported ++ reachable(supported)
      failures = if (supported.isEmpty) Seq() else ContractsOnly.failures { ctx =>
        given inox.Context = ctx
        val symbols = UserFiltering().transform(Preprocessing().transform(symbolsOf(res)))
        TreeSanitizer(xt).enforce(symbols)
        ctx.reporter.terminateIfError()
        symbols.ensureWellFormed
        components.foreach(_.run(extraction.pipeline).extract(symbols))
        ctx.reporter.terminateIfError()
      }
      reject(failures)
      failures.nonEmpty
    }) ()
    res
  }

  /** The definitions of the compiled dependencies that these ones use. */
  private def reachable(from: Seq[ExtractedFile]): Seq[ExtractedFile] = {
    val symbols = symbolsOf(from ++ currentFiles)
    val roots = symbolsOf(from)
    val ids = (roots.functions.keys ++ roots.classes.keys ++ roots.typeDefs.keys).toSeq
    val used = ids.flatMap(symbols.dependencies).toOrderedSet
    currentFiles.map(f => ExtractedFile(f.file, f.classes.filter(d => used(d.id)), f.functions.filter(d => used(d.id)),
      f.typeDefs.filter(d => used(d.id))))
  }

  private def reportContractsOnly(): Unit = {
    for (ProgramPart(part, _, _) <- parts; (pos, reason) <- unsupportedParts.get(part))
      reporter.warning(pos, s"${part.name} is verified against contracts only: $reason")
    def names(ps: Seq[ProgramPart]) = if (ps.isEmpty) "none" else ps.map(_.part.name).mkString(", ")
    val (contractsOnly, usual) = parts.partition(p => unsupportedParts.contains(p.part))
    reporter.info(s"Verified as usual: ${names(usual)}")
    reporter.info(s"Verified against contracts only: ${names(contractsOnly)}")
  }

  private var report: AbstractReport[Report] = scala.compiletime.uninitialized

  private val preprocessing = new DebugSymbols {
    val name = "Preprocessing"
    val context = self.context
    val s: xt.type = xt
    val t: xt.type = xt
  }

  private val userFiltering = new DebugSymbols {
    val name = "UserFiltering"
    val context = self.context
    val s: xt.type = xt
    val t: xt.type = xt
  }

  protected val pipeline: extraction.StainlessPipeline = extraction.pipeline
  private val runs = components.map(_.run(pipeline))

  def beginExtractions(): Unit = clear()

  override def apply(
    file: String,
    unit: xt.UnitDef,
    classes: Seq[xt.ClassDef],
    functions: Seq[xt.FunDef],
    typeDefs: Seq[xt.TypeDef]
  ): Unit = {
    reporter.debug(s"Got a unit for $file: ${unit.id} with:")
    reporter.debug(s"\tfunctions -> [${functions.map { _.id }.sorted mkString ", "}]")
    reporter.debug(s"\tclasses   -> [${classes.map { _.id }.sorted mkString ", "}]")
    reporter.debug(s"\ttype defs -> [${typeDefs.map { _.id }.sorted mkString ", "}]")

    this.synchronized {
      currentFiles :+= ExtractedFile(file, classes, functions, typeDefs)
    }
  }

  def endExtractions(): Unit = {
    def reportProgress(msg: String) =
      context.reporter.emit(context.reporter.ProgressMessage(context.reporter.INFO, PreprocessingTag, msg))

    if (reporter.errorCount != 0) {
      reporter.reset()
      throw ExtractionFailed()
    }

    reportProgress("Preprocessing the symbols...")
    rejections.foreach(r => reject(Seq(r)))
    val definitions = if (parts.isEmpty) currentFiles else supportedDefinitions()
    if (parts.nonEmpty) reportContractsOnly()
    val allSymbols = symbolsOf(definitions)
      .withFunctions(parts.filter(p => unsupportedParts.contains(p.part)).flatMap(_.contracts).distinctBy(_.id))

    val symbols =
      userFiltering.debugWithoutSummary(UserFiltering().transform)(
        preprocessing.debugWithoutSummary(Preprocessing().transform)(
          allSymbols
        )._1
      )._1

    val errors = TreeSanitizer(xt).enforce(symbols)
    if (!errors.isEmpty) {
      reportErrorFooter(symbols)
    }

    if (context.reporter.isDebugEnabled(using DebugSectionCallGraph)) {
      CallGraphPrinter(symbols)
    }

    try {
      symbols.ensureWellFormed
    } catch {
      case e: symbols.TypeErrorException =>
        reporter.debug(e)
        reportError(e.pos, e.getMessage, symbols)
      case e @ xt.NotWellFormedException(defn, _) =>
        reporter.debug(e)
        reportError(defn.getPos, e.getMessage, symbols)
    }

    reportProgress("Preprocessing finished")

    val reports = runs map { run =>
      val ids = symbols.functions.keys.toSeq
      val analysis = Await.result(run(ids, symbols), Duration.Inf)
      RunReport(run)(analysis.toReport)
    }
    report = Report(reports)
  }

  def stop(): Unit = clear()

  def join(): Unit = {}

  def getReport = Option(report)

  private def reportError(pos: inox.utils.Position, msg: String, syms: xt.Symbols): Unit = {
    reporter.error(pos, msg)
    reportErrorFooter(syms)
  }

  private def reportErrorFooter(syms: xt.Symbols): Unit = {
    reporter.debug(s"The extracted program is not well formed.")
    reporter.debug(s"Symbols are:")
    reporter.debug(s"functions -> [${syms.functions.keySet.toSeq.sorted mkString ", "}]")
    reporter.debug(s"classes   -> [\n  ${syms.classes.values mkString "\n  "}\n]")
    reporter.debug(s"typedefs  -> [\n  ${syms.typeDefs.values mkString "\n  "}\n]")
    reporter.fatalError(s"Well-formedness check failed after extraction")
  }
}
