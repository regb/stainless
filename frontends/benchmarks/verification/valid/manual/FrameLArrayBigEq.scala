import stainless.lang._
import stainless.annotation._
import stainless.collection.LArray

object FrameLArrayBigEq {
  class Engine(val cells: LArray[Int], val dist: Array[Int], var steps: BigInt) {
    @opaque
    def step(i: BigInt): Unit = {
      require(0 <= i && i < cells.size &&
        forall((j: BigInt) => (0 <= j && j < cells.size) ==> (0 <= cells(j) && cells(j) < dist.length)))
      dist(cells(i)) = 0
      steps += 1
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
    }.ensuring(_ => cells == old(this).cells && dist.length == old(this).dist.length)

    @opaque
    def run(): Unit = {
      require(32 < cells.size &&
        forall((j: BigInt) => (0 <= j && j < cells.size) ==> (0 <= cells(j) && cells(j) < dist.length)))
      step(0)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(1)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(2)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(3)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(4)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(5)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(6)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(7)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(8)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(9)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(10)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(11)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(12)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(13)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(14)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(15)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(16)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(17)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(18)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(19)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(20)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(21)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(22)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(23)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(24)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(25)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(26)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(27)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(28)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(29)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(30)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      step(31)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
      @ghost val before = snapshot(this)
      var k: BigInt = 0
      (while (k < cells.size) {
        decreases(cells.size - k)
        step(k)
        stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
        k += 1
      }).opaque.invariant(0 <= k && k <= cells.size &&
        forall((j: BigInt) => (0 <= j && j < cells.size) ==> (0 <= cells(j) && cells(j) < dist.length)) &&
        cells == before.cells && dist.length == before.dist.length)
      stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }
    }.ensuring(_ => cells == old(this).cells && dist.length == old(this).dist.length)
  }
}
