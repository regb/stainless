import stainless.lang._
import stainless.collection._

object NestedLoopsFieldRead {
  case class Line(walls: Array[Boolean])
  case class State(dist: Array[Int], queue: Array[Int])

  // A breadth-first search on a line of cells, run once per source: the fields of `g` and `st`
  // are first read in the innermost of three nested loops.
  inline def bfs(g: Line, src: Int, st: State): Unit = {
    var head = 0
    var tail = 0
    if (0 <= src && src < st.dist.length && st.queue.length > 0) {
      st.dist(src) = 0
      st.queue(0) = src
      tail = 1
    }
    while (0 <= head && head < tail && head < st.queue.length) {
      val u = st.queue(head)
      head += 1
      var dir = 0
      while (dir < 2) {
        val v = if (dir == 0) u + 1 else u - 1
        if (0 <= v && v < st.dist.length && v < g.walls.length && !g.walls(v) && st.dist(v) == -1 &&
            0 <= tail && tail < st.queue.length) {
          st.dist(v) = 1
          st.queue(tail) = v
          tail += 1
        }
        dir += 1
      }
    }
  }

  def fillShortestPathsFrom(g: Line, sources: List[Int], st: State): Unit = {
    var l = sources
    while (l.nonEmpty) {
      bfs(g, l.head, st)
      l = l.tail
    }
  }
}
