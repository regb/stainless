import stainless.lang._
import stainless.annotation._
import stainless.collection.LArray

object FrameLArrayNoLemma {
  class Engine(val cells: LArray[Int], val dist: Array[Int], var steps: BigInt) {
    @opaque
    def step(i: Int): Unit = {
      require(0 <= i && i < cells.isize &&
        forall((j: Int) => (0 <= j && j < cells.isize) ==> (0 <= cells(j) && cells(j) < dist.length)))
      dist(cells(i)) = 0
      steps += 1
    }.ensuring(_ => cells == old(this).cells && dist.length == old(this).dist.length)

    @opaque
    def run(): Unit = {
      require(1 < cells.isize &&
        forall((j: Int) => (0 <= j && j < cells.isize) ==> (0 <= cells(j) && cells(j) < dist.length)))
      step(0)
      @ghost val before = snapshot(this)
      var k = 0
      (while (k < cells.isize) {
        decreases(cells.isize - k)
        step(k)
        k += 1
      }).opaque.invariant(0 <= k && k <= cells.isize &&
        forall((j: Int) => (0 <= j && j < cells.isize) ==> (0 <= cells(j) && cells(j) < dist.length)) &&
        cells == before.cells && dist.length == before.dist.length)
    }.ensuring(_ => cells == old(this).cells && dist.length == old(this).dist.length)
  }
}
