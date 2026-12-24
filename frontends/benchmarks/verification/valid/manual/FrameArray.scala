import stainless.lang._
import stainless.annotation._

object FrameArray {
  class Engine(val cells: Array[Int], val dist: Array[Int], var steps: BigInt) {
    @opaque
    def step(i: Int): Unit = {
      require(0 <= i && i < cells.length &&
        forall((j: Int) => (0 <= j && j < cells.length) ==> (0 <= cells(j) && cells(j) < dist.length)))
      dist(cells(i)) = 0
      steps += 1
    }.ensuring(_ => cells.length == old(this).cells.length &&
      forall((j: Int) => (0 <= j && j < cells.length) ==> (cells(j) == old(this).cells(j))) && dist.length == old(this).dist.length)

    @opaque
    def run(): Unit = {
      require(32 < cells.length &&
        forall((j: Int) => (0 <= j && j < cells.length) ==> (0 <= cells(j) && cells(j) < dist.length)))
      step(0)
      step(1)
      step(2)
      step(3)
      step(4)
      step(5)
      step(6)
      step(7)
      step(8)
      step(9)
      step(10)
      step(11)
      step(12)
      step(13)
      step(14)
      step(15)
      step(16)
      step(17)
      step(18)
      step(19)
      step(20)
      step(21)
      step(22)
      step(23)
      step(24)
      step(25)
      step(26)
      step(27)
      step(28)
      step(29)
      step(30)
      step(31)
      @ghost val before = snapshot(this)
      var k = 0
      (while (k < cells.length) {
        decreases(cells.length - k)
        step(k)
        k += 1
      }).opaque.invariant(0 <= k && k <= cells.length &&
        forall((j: Int) => (0 <= j && j < cells.length) ==> (0 <= cells(j) && cells(j) < dist.length)) &&
        cells.length == before.cells.length &&
      forall((j: Int) => (0 <= j && j < cells.length) ==> (cells(j) == before.cells(j))) && dist.length == before.dist.length)
    }.ensuring(_ => cells.length == old(this).cells.length &&
      forall((j: Int) => (0 <= j && j < cells.length) ==> (cells(j) == old(this).cells(j))) && dist.length == old(this).dist.length)
  }
}
