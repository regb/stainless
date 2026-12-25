/* Copyright 2009-2026 EPFL, Lausanne */

import stainless.annotation.contracts.*
import stainless.annotation.pure
import stainless.lang.*
import scala.collection.mutable

// The contracts of a library, which are trusted, and methods whose results are stable between the updates of the state.
// The conditions of the methods whose name starts with `bad` do not hold.

@model trait FileModel extends java.io.File {
  override def length(): Long = { AbstractMethodBody[Long]() }.ensuring(res => res >= 0L)
  @pure override def getName(): String = AbstractMethodBody[String]()
  @pure override def hashCode(): Int = AbstractMethodBody[Int]()
  override def setLastModified(time: Long): Boolean = { require(time >= 0L); AbstractMethodBody[Boolean]() }
}
@model trait DateModel extends java.util.Date {
  @pure override def getTime(): Long = AbstractMethodBody[Long]()
}
object DateModel {
  @pure def apply(time: Long): java.util.Date = { AbstractMethodBody[java.util.Date]() }.ensuring(res => res.getTime() == time)
}
@model trait BitSetModel extends java.util.BitSet {
  @pure override def size(): Int = { AbstractMethodBody[Int]() }.ensuring(res => res >= 0 && res >= this.length())
  @pure override def length(): Int = { AbstractMethodBody[Int]() }.ensuring(res => res >= 0)
}
object BitSetModel {
  @pure def apply(bits: Int): java.util.BitSet = { require(bits >= 0); AbstractMethodBody[java.util.BitSet]() }.ensuring(res => res.length() == 0)
  @pure def valueOf(words: Array[Long]): java.util.BitSet = { AbstractMethodBody[java.util.BitSet]() }.ensuring(res => res.length() <= 64)
}

class Library(file: java.io.File) {
  private var unsupported = 0
  def result(): Unit = assert(file.length() >= 0L)
  def badResult(): Unit = assert(file.length() >= 1L)
  def badTwice(): Unit = assert(file.length() == file.length())
  def twice(): Unit = assert(file.hashCode() == file.hashCode())
  def condition(): Unit = { file.setLastModified(3L); () }
  def badCondition(): Unit = { file.setLastModified(-3L); () }
  def constructor(): Unit = assert(new java.util.Date(5L).getTime == 5L)
  def badConstructor(): Unit = assert(new java.util.Date(5L).getTime == 6L)
  def related(b: java.util.BitSet): Unit = { assert(b.length() <= b.size()); assert(new java.util.BitSet(3).length() == 0) }
  def static(words: Array[Long]): Unit = assert(java.util.BitSet.valueOf(words).length() < 65)
  def badBits(): Unit = { new java.util.BitSet(-3); () }
  @pure def pureDate(time: Long): java.util.Date = new java.util.Date(time)
}

// An implementation of the program has to satisfy the contract, which its callers trust
class Subclass extends java.io.File("name") {
  private var unsupported = 0
  override def length(): Long = 3L
}
class BadSubclass extends java.io.File("name") {
  private var unsupported = 0
  override def length(): Long = -3L
}

trait Screen {
  @stable def width: Int = { AbstractMethodBody[Int]() }.ensuring(_ >= 0)
  @stable def isPressed(key: Int): Boolean
  @changesStable def update(): Unit
  def draw(): Unit
}

class Uses(screen: Screen) {
  private var unsupported = 0
  def sameValue(): Unit = { val w = screen.width; screen.draw(); assert(screen.width == w); if (screen.width > 0) assert(100 / screen.width >= 0) }
  @changesStable def updates(): Unit = { val w = screen.width; screen.draw(); assert(screen.width >= 0) }
  @changesStable def badUpdates(): Unit = { val w = screen.width; screen.update(); assert(screen.width == w) }
  @changesStable def badLoop(n: Int): Unit = {
    val w = screen.width
    var i = 0
    while (i < n) { assert(screen.width == w); screen.update(); i += 1 }
  }
  @changesStable def inLoop(n: Int): Unit = {
    var i = 0
    while (i < n) { screen.update(); val w = screen.width; assert(screen.width == w); i += 1 }
  }
  def badCall(): Unit = screen.update()
  def badLater(run: (() => Unit) => Unit): Unit = { val w = screen.width; run(() => assert(screen.width == w)) }
}

class Implementation extends Screen {
  private var size = 0
  private val keys = new mutable.HashMap[Int, Boolean]
  StaticChecks.require(size >= 0)
  override def width: Int = size
  override def isPressed(key: Int): Boolean = keys.getOrElse(key, false)
  @changesStable override def update(): Unit = { resize(3); keys(3) = true }
  @changesStable private def resize(n: Int): Unit = { StaticChecks.require(n >= 0); size = n }
  override def draw(): Unit = println(keys.size)
}
class BadAssignment extends Screen {
  private var size = 0
  private val keys = new mutable.HashMap[Int, Boolean]
  override def width: Int = if (size < 0) 0 else size // changed by `draw`
  override def isPressed(key: Int): Boolean = keys.getOrElse(key, false) // so is it
  override def update(): Unit = ()
  override def draw(): Unit = { size = 3; keys(3) = true }
}
class BadPublic extends Screen {
  var size = 0
  private val keys = new mutable.HashMap[Int, Boolean]
  override def width: Int = if (size < 0) 0 else size
  override def isPressed(key: Int): Boolean = keys.getOrElse(key, false) // escapes
  def escape: mutable.HashMap[Int, Boolean] = keys
  override def update(): Unit = ()
  override def draw(): Unit = ()
}
class BadEffects(read: () => Int, file: java.io.File) extends Screen {
  private var unsupported = 0
  override def width: Int = { val n = read(); if (n < 0) 0 else n }
  override def isPressed(key: Int): Boolean = { unsupported = 1; file.length() == 0L || java.lang.System.nanoTime() == 3L }
  override def update(): Unit = ()
  override def draw(): Unit = ()
}
class BadOverride extends Screen {
  private var unsupported = 0
  override def width: Int = 3
  override def isPressed(key: Int): Boolean = key == width
  override def update(): Unit = ()
  @changesStable override def draw(): Unit = ()
}
