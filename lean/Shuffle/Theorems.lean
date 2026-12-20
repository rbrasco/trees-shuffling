import Shuffle.Count

/-!
# `Shuffle.Theorems`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleTheorems.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleAssoc.lean`
* `ShuffleAssoc2.lean`
* `ShuffleAssoc3.lean`
* `ShuffleBinary.lean`
* `ShuffleBurnside.lean`
* `ShuffleBurnside2.lean`
* `ShuffleBurnsideDendroidal.lean`
* `ShuffleChainBounds.lean`
* `ShuffleChains.lean`
* `ShuffleChains2.lean`
* `ShuffleCoarse.lean`
* `ShuffleCorrelation.lean`
* `ShuffleCorrelationTrees.lean`
* `ShuffleDendroidal.lean`
* `ShuffleFamilies.lean`
* `ShuffleKRank.lean`
* `ShuffleLattice.lean`
* `ShuffleRank.lean`
* `ShuffleSemantics.lean`
* `ShuffleSperner.lean`
* `ShuffleSperner2.lean`
* `ShuffleSymmetry.lean`
* `ShuffleSymmetry2.lean`
* `ShuffleSymmetry3.lean`
* `ShuffleSymmetry4.lean`
* `ShuffleTheorems.lean`
-/

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def size : Tree → Nat
  | node cs => 1 + sumList (cs.map size)

theorem le_sumList_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ sumList l
  | _ :: _, List.Mem.head _ => by simp [sumList]
  | _ :: _, List.Mem.tail _ h => by
    have := le_sumList_of_mem h
    simp [sumList]; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [size]; omega

end Tree
