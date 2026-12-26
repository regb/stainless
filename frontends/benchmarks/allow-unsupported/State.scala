import stainless.lang.*
import stainless.lang.StaticChecks.*

/** What is known of arrays, of the counters of loops, and of variables that are related to each other.
  * The methods whose name starts with `bad` have a condition that must not be proved. */
trait Listener { def changed(): Unit }

final class Fields(listener: Listener) {
  private val matrix = new Array[Float](16)
  private val copy = java.util.Arrays.copyOf(matrix, 4)
  private val made = make(0f)
  private var other = new Array[Float](16)

  private def make(x: Float): Array[Float] = {
    val res = Array(x, x, x)
    res(2) = 1f
    res
  }

  private def early(x: Float): Array[Float] = {
    if (x < 0f) return new Array[Float](0)
    Array(x, x, x)
  }

  def good(): Float = matrix(15) + copy(3) + made(2) + make(1f)(2)
  def badMatrix(): Float = matrix(16)
  def badCopy(): Float = copy(4)
  def badMade(): Float = made(3)
  def badEarly(): Float = early(-1f)(0)
  def badVariable(): Float = { listener.changed(); other(3) }
  def replace(): Unit = other = new Array[Float](1)
}

class Open {
  val sizes = new Array[Int](4)
  def badOverridden(): Int = sizes(3)
}

object Loops {
  def up(xs: Array[Int]): Int = {
    var (i, sum) = (0, 0)
    while (i < xs.length) { sum += xs(i); i += 1 }
    sum
  }

  def down(xs: Array[Int]): Unit = {
    var i = xs.length - 1
    while (i >= 0) { xs(i) = 0; i -= 1 }
  }

  def compact(xs: Array[Int]): Int = {
    var kept = 0
    var i = 0
    while (i < xs.length) {
      if (xs(i) > 0) { xs(kept) = xs(i); kept += 1 }
      i += 1
    }
    kept
  }

  def nested(xs: Array[Int]): Unit = {
    var i = 0
    while (i < 3) {
      var j = 0
      while (j < 4) { if (xs.length >= 12) xs(i * 4 + j) = 0; j += 1 }
      i += 1
    }
  }

  def badStart(xs: Array[Int], from: Int): Unit = {
    var i = from
    while (i < xs.length) { xs(i) = 0; i += 1 }
  }

  def badTwice(xs: Array[Int]): Unit = {
    var kept = 0
    var i = 0
    while (i < xs.length) { xs(kept) = 1; kept += 1; if (xs(i) > 0) kept += 1; i += 1 }
  }

  def badNested(xs: Array[Int]): Unit = {
    var kept = 0
    var i = 0
    while (i < xs.length) {
      if (kept < 0) xs(-1) = 0
      xs(kept) = 1
      var j = 0
      while (j < 2) { kept += 1; j += 1 }
      i += 1
    }
  }

  def badSometimes(xs: Array[Int]): Unit = {
    var kept = 0
    var i = 0
    while (i < xs.length) { xs(kept) = 1; if (xs(i) > 0) i += 1; kept += 1 }
  }

  def badReset(xs: Array[Int]): Unit = {
    var i = 0
    while (i < xs.length) { xs(i) = 0; if (xs(0) > 5) i = -1; i += 1 }
  }

  def badCondition(xs: Array[Int], n: Int): Unit = {
    var i = 0
    while (i != n) { if (i < xs.length) xs(i) = 0; i += 1 } // wraps around when n < 0
  }

  def badClosure(xs: Array[Int], listener: Listener, later: (() => Unit) => Unit): Unit = {
    var i = 0
    later(() => i = -5)
    while (i < xs.length) { listener.changed(); if (i < xs.length) xs(i) = 0; i += 1 }
  }
}

/** A growing sequence. */
final class Stack(listener: Listener) {
  private var values = new Array[Int](8)
  private var marks = new Array[Int](4)
  private var count = 0
  require(values.length == marks.length * 2)
  require(0 <= count && count <= marks.length)

  private def reserve(n: Int): Unit = {
    require(n >= 0)
    val needed = count.toLong + n
    if (needed > marks.length) {
      if (needed > 1000000) throw new IllegalStateException("too many")
      marks = java.util.Arrays.copyOf(marks, needed.toInt)
      values = java.util.Arrays.copyOf(values, marks.length * 2)
    }
  }.ensuring(_ => n <= marks.length - count)

  def push(x: Int): Unit = {
    reserve(1)
    marks(count) = x
    values(count * 2 + 1) = x
    count += 1
  }

  def pushAll(x: Int, n: Int): Unit = {
    require(n >= 0)
    reserve(n)
    var i = 0
    (while (i < n) { marks(count) = x; count += 1; i += 1 }).invariant(0 <= i && i <= n && n - i <= marks.length - count)
  }

  def last: Int = if (count == 0) 0 else { listener.changed(); if (count == 0) 0 else values(count * 2 - 1) }

  private def truncate(size: Int): Unit = { require(0 <= size && size <= count); count = size }

  def clear(): Unit = truncate(0)
  def half(): Unit = truncate(count / 2)

  def badTruncate(): Unit = truncate(count + 1)
  def badPush(x: Int): Unit = { marks(count) = x }
  def badCount(): Unit = count += 1
  def badBroken(): Unit = { count += 1; listener.changed(); count -= 1 }
  def badThrow(): Unit = { count += 1; if (marks(0) == 0) throw new IllegalStateException("broken"); count -= 1 }
  def badMarks(): Unit = marks = new Array[Int](1)
  def badOther(that: Stack): Unit = that.count = 0
  def badLater(later: (() => Unit) => Unit): Unit = later(() => count += 1)
  def badLoop(x: Int, n: Int): Unit = {
    reserve(1)
    var i = 0
    (while (i < n) { marks(count) = x; count += 1; i += 1 }).invariant(0 <= i && n - i <= marks.length - count)
  }
  def badStale(x: Int): Unit = { val old = count; listener.changed(); if (old > 0) marks(old - 1) = x }
}

final class BadInitial {
  private var count = 5
  private var marks = new Array[Int](4)
  require(0 <= count && count <= marks.length)
  def get: Int = count
  def set(n: Int): Unit = if (0 <= n && n <= marks.length) count = n
}

final class Lines(var lines: Vector[String], var other: Int) {
  private var from = 0
  require(0 <= from && from <= until)
  private var until = 0
  require(until <= 100)
  private var size = 0
  def first: Int = from
  def last: Int = until
  def count: Int = lines.size
  def check(i: Int): Int = { require(i < size); size - i }
  def resize(n: Int): Unit = { val old = size; size = n; assert(old == size || n != old) }.ensuring(_ => size == n)
}

final class Limited(val max: Int) {
  var n: Int = Int.MinValue
  require(n <= max)
  def good(that: Limited): Unit = assert(that.n <= that.max)
  def badThis(that: Limited): Unit = assert(that.n <= max)
  def badAssign(that: Limited): Unit = that.n = n
  def goodAssign(that: Limited): Unit = that.n = that.max
}

/** The variables of other objects. */
final class Reader(listener: Listener) {
  private var unsupported = 0
  def good(a: Lines, use: String => Unit): Unit = {
    var row = 0
    while (row < a.lines.size) { val line = a.lines(row); use(line); row += 1 }
  }
  def goodGetter(a: Lines): Int = { assert(0 <= a.first && a.first <= a.last && a.last <= 100); if (a.count > 2) a.lines(2).length else 0 }
  def goodState(a: Lines): Int = { a.resize(5); a.check(4) }
  def badCall(a: Lines): Unit = if (a.lines.size > 1) { listener.changed(); val _ = a.lines(1) }
  def badAlias(a: Lines, b: Lines): Unit = if (a.lines.size > 1) { b.lines = Vector.empty; val _ = a.lines(1) }
  def badDifferent(a: Lines, b: Lines): Unit = if (a.lines.size > 1) { val _ = b.lines(1) }
  def badState(a: Lines): Int = { a.resize(5); a.check(5) }
  def badStateLater(a: Lines): Int = { a.resize(5); listener.changed(); a.check(4) }
  def badClosure(a: Lines, later: (() => Unit) => Unit): Unit = if (a.lines.size > 1) later(() => { val _ = a.lines(1) })
  def badNull(x: Lines): Unit = if (x == null) assert(x != null)
  def goodNull(x: Lines): Unit = if (x == null) assert(x == null)
}

/** `this` may be read through another reference. */
final class Self {
  private var a = 0
  def bad(that: Self): Unit = { val before = that.a; a = before + 1; assert(that.a == before) }
  private var b = 0
  require(b == c)
  private var c = 0
  def badRelation(that: Self): Unit = { b += 1; assert(that.b == that.c); c += 1 }
  def both(): Unit = { b = 1; c = 1 }
}

final class Callbacks(make: Int => Unit) {
  require(forall((n: Int) => (n > 0) ==> make.pre(n)))
  private var kept: Int => Unit = _ => ()
  def good(n: Int): Unit = if (n > 5) make(n)
  def bad(n: Int): Unit = make(n)
  def each(n: Int)(f: Int => Unit): Unit = { require(forall((i: Int) => (0 <= i && i < 10) ==> f.pre(i))); f(3); if (0 < n && n < 5) f(n) }
  def goodUse(xs: Array[Int]): Unit = if (xs.length == 10) each(4)(i => xs(i) = 0)
  def badUse(xs: Array[Int]): Unit = if (xs.length == 9) each(4)(i => xs(i) = 0)
  def goodForward(f: Int => Unit): Unit = { require(forall((j: Int) => (0 <= j && j < 10) ==> f.pre(j))); each(1)(f) }
  def badForward(f: Int => Unit): Unit = { require(forall((i: Int) => (0 <= i && i < 9) ==> f.pre(i))); each(1)(f) }
  def badEscape(f: Int => Unit): Unit = { require(forall((i: Int) => (0 <= i && i < 9) ==> f.pre(i))); kept = f }
}

enum Face { case Regular, Bold, Italic }

/** Methods that can't change the variables of an object. */
final class Quiet(listener: Listener, map: scala.collection.mutable.HashMap[String, Any]) {
  final case class Entry(value: Any)
  private var n = 0
  private val faces = new Array[Int](Face.values.length)
  private def store(x: Any): Unit = map("x") = Entry(x)
  private def loud(x: Any): Unit = { map("x") = x; listener.changed() }
  private def assigns(): Unit = { store(1); n = 5 }
  private def indirect(): Unit = assigns()
  private def runs(f: () => Unit): Unit = f()
  def good(): Unit = { n = 1; store("y"); assert(n == 1) }
  def badLoud(): Unit = { n = 1; loud("y"); assert(n == 1) }
  def badIndirect(): Unit = { n = 1; indirect(); assert(n == 1) }
  def badRuns(): Unit = { n = 1; runs(() => n = 2); assert(n == 1) }
  def goodCollections(xs: Vector[Int]): Unit = { n = 1; val k = xs.take(3).size; map.remove("x"); assert(n == 1 && k <= 3 || k > 3) }
  def badLazy(xs: LazyList[Int]): Unit = { n = 1; xs.size; assert(n == 1) }
  def badDefault(m: Map[Int, Int]): Unit = { n = 1; m(2); assert(n == 1) }
  def badFunction(xs: Vector[() => Unit]): Unit = { n = 1; xs.foreach(_()); assert(n == 1) }
  def goodFace(f: Face): Int = faces(f.ordinal)
  def badFace(f: Face): Int = faces(f.ordinal + 1)
}

object Exits {
  def good(xs: Array[Int]): Int = {
    var i = 0
    while (i < 3) i += 1
    var j = scala.math.min(xs.length, 7)
    while (j > 0 && xs.length > 5) j -= 1
    assert(i == 3 && j >= 0)
    j
  }
  def badEnd(n: Int): Unit = { var i = 0; while (i < n) i += 1; assert(i == n) }
  def badDown(n: Int): Unit = { var i = n; while (i > 0) i -= 1; assert(i == 0) }
  def goodIndex(xs: Vector[Int]): Int = xs.indexWhere(_ > 3) match { case -1 => 0 case i => xs(i) }
  def badIndex(xs: Vector[Int]): Int = xs(xs.indexWhere(_ > 3))
}

/** Loops and calls that change nothing, or only the local variables. */
final class Unchanged(listener: Listener, random: java.util.Random) {
  private var n = 0
  private var xs = new Array[Int](4)
  private val zs = new Array[Int](4)
  private val items = scala.collection.mutable.ArrayBuffer.empty[Int]
  def goodLoop(): Unit = { n = 1; var i = 0; while (i < 3) { i += random.nextInt(2); xs = xs }; assert(i >= 3) }
  def goodField(): Unit = { n = 1; var i = 0; while (i < 3) { random.nextInt(2); i += 1 }; assert(n == 1) }
  def goodForeach(ys: Vector[Int]): Unit = { n = 1; ys.foreach(y => zs(0) = y + xs.length); assert(n == 1) }
  def badLoopField(): Unit = { n = 1; var i = 0; while (i < 3) { n = i; i += 1 }; assert(n == 1) }
  def badLoopCall(): Unit = { n = 1; var i = 0; while (i < 3) { listener.changed(); i += 1 }; assert(n == 1) }
  def badForeach(ys: Vector[Int]): Unit = { n = 1; ys.foreach(y => n = y); assert(n == 1) }
  def badForeachCall(ys: Vector[Int]): Unit = { n = 1; ys.foreach(_ => listener.changed()); assert(n == 1) }
  def badCaptured(): Unit = { var k = 1; def set(): Unit = k = 2; set(); assert(k == 1) }
  def badCapturedLoop(): Unit = { var k = 1; def set(): Unit = k = 2; var i = 0; while (i < 3) { set(); i += 1 }; assert(k == 1) }
  def badCapturedForeach(ys: Vector[Int]): Unit = { var k = 1; ys.foreach(y => k = y); assert(k == 1) }
  def goodOwn(later: (() => Unit) => Unit, ys: Array[Int]): Unit = later(() => { var i = 0; while (i < ys.length) { listener.changed(); ys(i) = 1; i += 1 } })
  def badNested(later: (() => Unit) => Unit): Unit = later(() => { var i = 0; later(() => i = 1); listener.changed(); assert(i == 0) })
  def badShared(later: (() => Unit) => Unit): Unit = { var i = 0; later(() => i += 1); listener.changed(); assert(i == 0) }
  def goodSize(i: Int): Unit = if (0 <= i && i < items.size) { val a = new Array[Int](items.size); a(i) = items(i); assert(items.nonEmpty) }
  def badSize(i: Int): Unit = if (0 <= i && i < items.size) { items.clear(); val a = new Array[Int](items.size); a(i) = 1 }
  def badSizeCall(i: Int): Unit = if (0 <= i && i < items.size) { listener.changed(); val a = new Array[Int](items.size); a(i) = 1 }
  def badSizeLoop(i: Int): Unit = if (items.size == 3) { var j = 0; while (j < 2) { items += j; j += 1 }; assert(items.size == 3) }
  def badSizeQuiet(i: Int): Unit = if (items.size == 3) { add(); assert(items.size == 3) }
  private def add(): Unit = items += 1
}

trait Limits { @stainless.annotation.pure def most: Int = { AbstractMethodBody[Int]() }.ensuring(_ > 0) }

final class Uses(limits: Limits, other: Int) {
  private val most: Int = limits.most
  private val any: Int = other
  def good(n: Int): Unit = if (n > 0) assert(scala.math.min(most, n) > 0)
  def bad(n: Int): Unit = if (n > 0) assert(scala.math.min(any, n) > 0)
}

/** A private method in a precondition. */
object Parts {
  private var unsupported = 0
  final case class Part(a: Float, b: Float) { require(Part.within(a) && Part.within(b)) }
  object Part { final private[Parts] def within(c: Float): Boolean = c >= 0f && c <= 1f }
  def good: Part = Part(0f, 1f)
  def bad: Part = Part(0f, 2f)
}

/** The elements of arrays, and the fields that were assigned. */
final class Elements(listener: Listener) {
  private var unsupported = 0
  def good(xs: Array[Int], ys: Array[Int]): Int = if (xs.length > 3 && 0 <= xs(2) && xs(2) < ys.length) ys(xs(2)) else 0
  def goodUpdate(xs: Array[Int]): Unit = if (xs.length > 3) { xs(1) = 5; assert(xs(1) == 5) }
  def goodItem(xs: Vector[Int]): Unit = if (xs.nonEmpty) { val x = xs(0); listener.changed(); assert(xs(0) == x) }
  def goodField(that: Lines): Unit = { that.other = 5; assert(that.other == 5) }
  def badOther(xs: Array[Int], ys: Array[Int]): Unit = if (xs.length > 3 && ys.length > 3) { ys(1) = 1; xs(1) = 5; assert(ys(1) == 1) }
  def badLater(xs: Array[Int]): Unit = if (xs.length > 3) { xs(1) = 5; listener.changed(); assert(xs(1) == 5) }
  def badLoop(xs: Array[Int]): Unit = if (xs.length > 3) { xs(1) = 5; var i = 0; while (i < 3) { xs(i) = i; i += 1 }; assert(xs(1) == 5) }
  def badFill(xs: Array[Int]): Unit = if (xs.length > 3) { xs(1) = 5; java.util.Arrays.fill(xs, 1); assert(xs(1) == 5) }
  def badQuiet(xs: Array[Int]): Unit = if (xs.length > 3) { xs(1) = 5; set(xs); assert(xs(1) == 5) }
  private def set(xs: Array[Int]): Unit = if (xs.length > 1) xs(1) = 6
  def badField(that: Lines, other: Lines): Unit = { that.other = 5; other.other = 6; assert(that.other == 5) }
  def badFieldLater(that: Lines): Unit = { that.other = 5; listener.changed(); assert(that.other == 5) }
}

object Numbers {
  private var unsupported = 0
  private val Size = 6
  private var n = 0
  def good(xs: Array[Int], i: Int): Unit = if (xs.length == 60 && 0 <= i && i < 10) xs(i * Size + 5) = 1
  def bad(xs: Array[Int], i: Int): Unit = if (xs.length == 60 && 0 <= i && i < 10) xs(i * Size + 6) = 1
  def goodProduct(a: Float, b: Float): Unit = if (a >= 0f && b >= 0f && b <= 5f && a <= 1e9f) assert(a * b >= 0f)
  def badProduct(a: Float, b: Float): Unit = if (a >= 0f && b >= 0f && b <= 5f) assert(a * b >= 0f)
  def goodRatio(a: Double, b: Double): Unit = if (0.0 <= a && a < b && b < 100.0) assert(a / b <= 1.0 && a / b >= 0.0)
  def badRatio(a: Double, b: Double): Unit = if (0.0 <= a && a <= b && b < 100.0) assert(a / b <= 1.0)
  def goodRemainder(xs: Vector[Int], at: Long): Int = if (xs.nonEmpty && at >= 0) xs((at % xs.size.toLong).toInt) else 0
  def badRemainder(xs: Vector[Int], at: Long): Int = if (xs.nonEmpty) xs((at % xs.size.toLong).toInt) else 0
  def goodAssumed(xs: Array[Int], l: Listener): Unit = { var i = 0; while (i < n) { l.changed(); stainless.lang.StaticChecks.assume(i < xs.length); xs(i) = 1; i += 1 } }
  def goodBoth(xs: Array[Float], i: Int): Unit = if (0 <= i && i < xs.length && xs(i) >= 0f && xs(i) < 1f) { val a = xs(i) * 2f; assert(a >= 0f); xs(i) = a * a }
  def badBoth(xs: Array[Float], i: Int): Unit = if (0 <= i && i <= xs.length) { val a = i * 2f; assert(a >= 0f); xs(i) = a * a }
  def badBothNumber(xs: Array[Float], i: Int): Unit = if (0 <= i && i < xs.length) { val a = xs(i) * 2f; xs(i) = 1f; assert(a >= 0f) }
  def goodConverted(xs: Array[Int], x: Float): Unit = if (x >= 0f && x < 10f && xs.length == 10) { val y = x * 0.5f; assert(y >= 0f); xs(x.toInt) = 1 }
  def badConverted(xs: Array[Int], x: Float): Unit = if (x >= 0f && x <= 10f && xs.length == 10) { val y = x * 0.5f; assert(y >= 0f); xs(x.toInt) = 1 }
  def goodCompared(xs: Array[Float], x: Float): Unit = { var i = 0; while (i < xs.length) { if (xs(i) * x > 2f) xs(i) = x * x; i += 1 } }
  def badCompared(xs: Array[Float], x: Float): Unit = if (x * 2f > 1f) xs(0) = x
  def badQuotient(a: Double, b: Double): Unit = if (a > 0.0 && b > 0.0) assert(a / b > 0.5)
  def goodStep(a: Double, b: Double): Unit = if (a >= 0.0 && b >= 0.0) assert((a / b).toLong >= 0)
  def badStep(a: Double, b: Double): Unit = if (a >= 0.0) assert((a / b).toLong >= 0)
  def badZero(at: Long, by: Long): Long = at % by
  def goodEnd(): Unit = { var i = 0; var kept = 0; while (i < n) { if (i % 2 == 0) kept += 1; i += 1 }; assert(n < 0 || kept <= n) }
  def badEnd(l: Listener): Unit = { var i = 0; while (i < n) { l.changed(); i += 1 }; assert(n < 0 || i <= n) }
}

/** The variables of a method that code which runs later changes. */
final class Shared(listener: Listener, later: (() => Unit) => Unit) {
  def good(xs: Array[Int]): Unit = {
    var at = 0
    require(0 <= at && at < 4)
    later(() => if (at < 3) at += 1)
    listener.changed()
    if (xs.length == 4) xs(at) = 1
  }
  def badChange(): Unit = {
    var at = 0
    require(0 <= at && at < 4)
    later(() => at += 1)
  }
  def badValue(): Unit = {
    var at = 5
    require(0 <= at && at < 4)
    later(() => at = 0)
  }
}

/** The conditions about the parameters of a class are for its callers, the others for the class. */
final class Range(val from: Int, size: Int) {
  require(from >= 0)
  require(size > 0)
  val half: Int = size / 2
  require(half >= 0)
  var last: Int = from
  require(last >= 0)
  def good(xs: Array[Int]): Int = if (from < xs.length) xs(from) + 10 / size else half
  def badLast(): Unit = last -= 1
}
object Ranges {
  def good(): Range = new Range(0, 3)
  def badFrom(n: Int): Range = new Range(n, 3)
  def badSize(): Range = new Range(1, 0)
  def use(r: Range): Unit = assert(r.from >= 0 && r.half >= 0 && r.last >= 0)
  def badUse(r: Range): Unit = assert(r.last >= 1)
}

/** `Predef.require` runs once: it says nothing of the later values. */
final class Checked(var n: Int) {
  scala.Predef.require(n > 0)
  def bad(): Unit = assert(n > 0)
}

/** A list of functions that is empty once it is closed: they are only kept, so none of them can close it, except when they run. */
final class Actions {
  private var open = true
  private var actions: List[() => Unit] = Nil
  require(open || actions.isEmpty)

  def add(action: () => Unit): Unit = if (open) actions = action :: actions
  def badAdd(action: () => Unit): Unit = { action(); actions = action :: actions }
  def clear(): Unit = actions = Nil
  def drop(): Unit = actions = List.empty
  def badKept(): Unit = open = false
  def close(): Unit = { require(actions.isEmpty); open = false }
  def run(): Unit = while (actions.nonEmpty) {
    val action = actions.head
    actions = actions.tail
    action()
  }
  def badClose(): Unit = { val all = actions; actions = Nil; all.foreach(_()); close() }
  def goodClose(): Unit = { while (actions.nonEmpty) run(); close() }
}

/** Creating an object that only has values of its own changes no other one. */
final class Plain(val name: String) { private val names = scala.collection.mutable.ArrayBuffer.empty[String]; private var next: Plain = null }
final class Loud(listener: Listener) { listener.changed() }
final class Counts(listener: Listener) {
  private var n = 0
  def plain(): Unit = { n = 1; new Plain("a"); assert(n == 1) }
  def badLoud(): Unit = { n = 1; new Loud(listener); assert(n == 1) }
}
