/* Copyright 2009-2026 EPFL, Lausanne */

import stainless.annotation.contracts.*
import stainless.annotation.pure
import stainless.lang.*

// Contracts in the companion object of a model: of fields, and of methods whose first parameter is the object.
// The conditions of the methods whose name starts with `bad` do not hold.

@model trait DimensionModel extends java.awt.Dimension
object DimensionModel {
  def width(self: java.awt.Dimension): Int = { AbstractMethodBody[Int]() }.ensuring(res => 0 <= res && res <= 1000)
  def width_=(self: java.awt.Dimension, value: Int): Unit = { require(0 <= value && value <= 1000); AbstractMethodBody[Unit]() }
  def getHeight(self: java.awt.Dimension): Double = { AbstractMethodBody[Double]() }.ensuring(res => res >= 0.0)
  def setSize(self: java.awt.Dimension, width: Int, height: Int): Unit = { require(width >= 0 && height >= 0); AbstractMethodBody[Unit]() }
}

// A final class, and a sealed one
@model trait OptionalIntModel { this: java.util.OptionalInt => }
object OptionalIntModel {
  def of(value: Int): java.util.OptionalInt = { AbstractMethodBody[java.util.OptionalInt]() }.ensuring(res => res.getAsInt() == value)
  @pure def getAsInt(self: java.util.OptionalInt): Int = AbstractMethodBody[Int]()
}
@model trait BufferModel { this: java.nio.Buffer => }
object BufferModel {
  @pure def capacity(self: java.nio.Buffer): Int = { AbstractMethodBody[Int]() }.ensuring(res => res >= 0)
}
@model trait IntBufferModel { this: java.nio.IntBuffer => }
object IntBufferModel {
  def allocate(size: Int): java.nio.IntBuffer = { require(size >= 0); AbstractMethodBody[java.nio.IntBuffer]() }.ensuring(res => res.capacity() == size)
  def get(self: java.nio.IntBuffer, index: Int): Int = { require(0 <= index && index < self.capacity()); AbstractMethodBody[Int]() }
}

class Finals {
  private var buffer = java.nio.IntBuffer.allocate(3)
  def static(n: Int): Unit = assert(java.util.OptionalInt.of(n).getAsInt() == n)
  def badStatic(n: Int): Unit = assert(java.util.OptionalInt.of(n).getAsInt() == n + 1)
  def index(): Unit = { val b = java.nio.IntBuffer.allocate(8); b.get(7) }
  def badIndex(): Unit = { val b = java.nio.IntBuffer.allocate(8); b.get(8) }
  def badField(): Unit = buffer.get(2)
}

class Fields(size: java.awt.Dimension, other: () => Unit) {
  private var unsupported = 0
  def read(): Unit = assert(size.width >= 0 && size.width + 1 > 0)
  def badRead(): Unit = assert(size.width >= 1)
  def twice(): Unit = assert(size.width == size.width)
  def badTwice(): Unit = { val w = size.width; other(); assert(size.width == w) }
  def badOther(): Unit = assert(size.height >= 0) // it has no contract
  def assign(): Unit = size.width = 3
  def badAssign(): Unit = size.width = -3
  def method(): Unit = { assert(size.getHeight() >= 0.0); size.setSize(1, 2) }
  def badMethod(): Unit = size.setSize(1, -2)
}

trait Numbers {
  private var unsupported = 0
  // An Int is the same after a conversion to Double and back
  def whole(d: Double): Int = { AbstractMethodBody[Int]() }.ensuring(res => res == d.toInt)
  def back(n: Int): Unit = assert(whole(n) == n)
  def badBack(d: Double): Unit = assert(d.toInt.toDouble == d)
  def quotient(x: Double, y: Double): Unit = if (0.0 <= x && x <= 10.0 && 0.75 <= y) assert(x / y <= 20.0)
  def badQuotient(x: Double, y: Double): Unit = if (0.0 <= x && x <= 10.0 && 0.25 <= y) assert(x / y <= 20.0)
  def product(x: Double, y: Double): Unit = if (0.0 <= x && x <= 10.0 && 0.0 <= y && y <= 100.0) assert(x * y <= 1600.0)
  def badProduct(x: Double, y: Double): Unit = if (0.0 <= x && x <= 10.0 && 0.0 <= y && y <= 100.0) assert(x * y <= 900.0)
  def badInfinite(x: Double, y: Double): Unit = if (0.0 <= x && x <= 10.0 && 0.0 <= y) assert(x * y <= 16.0 * y) // NaN for 0 and an infinity
  def interpolated(name: String, n: Int): Unit = assert(s"$name-$n" == s"$name-$n")
  def badInterpolated(name: String, n: Int): Unit = assert(s"$name-$n" == s"$name-${n + 1}")
}
