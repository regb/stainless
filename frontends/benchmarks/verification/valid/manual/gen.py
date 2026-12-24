#!/usr/bin/env python3
"""Generates the frame benchmarks of this directory: gen.py <variant> <n> <object name>

An `Engine` holds `cells`, which no method changes, and `dist`, which `step` writes at the
indices that `cells` holds. `step` is `@opaque`, so its callers know of `this` only what its
postcondition, a frame, says. `run` calls `step` n times, then in an `.opaque` loop, and
states the same frame. The precondition of `step` needs a fact on the content of `cells`
(its elements are indices of `dist`), so `run` needs the frames to call it again.

Variants:
  Array          `Array` + a quantifier over the indices
  LArrayEq       `LArray`, `Int` API, `cells == old(this).cells` + `LArray.lemmaEquals`
  LArrayNoLemma  as LArrayEq, without `lemmaEquals`
  LArrayList     `LArray`, `Int` API, `cells.toList() == old(this).cells.toList()`
  LArrayBigEq    as LArrayEq, with the `BigInt` API (`size`, `apply(BigInt)`)
  LArrayBigList  as LArrayList, with the `BigInt` API
  ArrayEquiv     `Array` + `cells.equiv(old(this).cells)` (branch array-equiv only)
"""
import sys

v, n, name = sys.argv[1], int(sys.argv[2]), sys.argv[3]
larray = v.startswith("LArray")
big = v.startswith("LArrayBig")
lst = v.endswith("List")
lemma = v in ("LArrayEq", "LArrayBigEq")

def frame(o):
    if v == "Array":
        f = (f"cells.length == {o}.cells.length &&\n"
             f"      forall((j: Int) => (0 <= j && j < cells.length) ==> (cells(j) == {o}.cells(j)))")
    elif v == "ArrayEquiv":
        f = f"cells.equiv({o}.cells)"
    elif lst:
        f = f"cells.toList() == {o}.cells.toList()"
    else:
        f = f"cells == {o}.cells"
    return f + f" && dist.length == {o}.dist.length"

ix = "BigInt" if big else "Int"
size = "cells.size" if big else "cells.isize" if larray else "cells.length"
inrange = f"forall((j: {ix}) => (0 <= j && j < {size}) ==> (0 <= cells(j) && cells(j) < dist.length))"
L = ["stainless.lang.ghost { LArray.lemmaEquals(cells, cells) }"] if lemma else []

out = ["import stainless.lang._", "import stainless.annotation._"]
if lst: out.append("import stainless.lang.StaticChecks._")
if larray: out.append("import stainless.collection.LArray")
out += ["", f"object {name} {{",
        f"  class Engine(val cells: {'LArray' if larray else 'Array'}[Int], val dist: Array[Int], var steps: BigInt) {{",
        "    @opaque",
        f"    def step(i: {ix}): Unit = {{",
        f"      require(0 <= i && i < {size} &&",
        f"        {inrange})",
        "      dist(cells(i)) = 0",
        "      steps += 1"]
out += ["      " + l for l in L]
out += ["    }.ensuring(_ => " + frame("old(this)") + ")", "",
        "    @opaque",
        "    def run(): Unit = {",
        f"      require({n} < {size} &&",
        f"        {inrange})"]
for s in range(n):
    out.append(f"      step({s})")
    out += ["      " + l for l in L]
out += ["      @ghost val before = snapshot(this)",
        f"      var k{': BigInt' if big else ''} = 0",
        f"      (while (k < {size}) {{",
        f"        decreases({size} - k)",
        "        step(k)"]
out += ["        " + l for l in L]
out += ["        k += 1",
        f"      }}).opaque.invariant(0 <= k && k <= {size} &&",
        f"        {inrange} &&",
        "        " + frame("before") + ")"]
out += ["      " + l for l in L]
out += ["    }.ensuring(_ => " + frame("old(this)") + ")", "  }", "}"]
print("\n".join(out))
