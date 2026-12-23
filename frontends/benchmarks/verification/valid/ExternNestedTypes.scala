import stainless.annotation._
import scala.collection.mutable
import stainless.lang._

object ExternNestedTypes {
  // The unknown type `HashMap` has an unknown type argument
  case class Index(@extern entries: mutable.HashMap[Class[?], BigInt], size: BigInt) {
    require(size >= 0)

    @extern @pure
    def get(key: Class[?]): BigInt = { entries(key) }.ensuring(_ >= 0)

    def grow: Index = Index(entries, size + 1)
  }

  @extern @pure
  def lookup(index: mutable.HashMap[Class[?], BigInt], key: Class[?]): BigInt = index(key)

  def grown(index: Index): Boolean = {
    index.grow.size == index.size + 1
  }.holds
}
