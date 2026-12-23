import stainless.lang._
import stainless.annotation._

// `play` changes the board but not its cells, and says so in its postcondition, a frame: rejected,
// as `==` on arrays is rejected everywhere
object ArrayFrame {
  case class Board(cells: Array[Int], var moves: BigInt)

  @opaque
  def play(b: Board): Unit = {
    b.moves += 1
  }.ensuring(_ => b.cells == old(b).cells)

  def twice(b: Board): Unit = {
    require(b.cells.length > 0 && b.cells(0) == 1)
    play(b)
    play(b)
    assert(b.cells(0) == 1)
  }
}
