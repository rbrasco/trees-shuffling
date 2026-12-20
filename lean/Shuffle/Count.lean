/-!
# `Shuffle.Count`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleCount.lean`, where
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
* `ShuffleCount.lean`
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

inductive Tree where
  | node : List Tree → Tree

deriving instance Repr for Tree

namespace Tree

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

/-! ## Linear trees: sh(L_n, L_m) is a binomial coefficient -/

/-- The linear tree with `n+1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

/-! ## Stars: sh(St_a, St_b) = (1 + 2^b)^a + (1 + 2^a)^b -/

/-- A root vertex with `m` corollas on top of it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

theorem prodList_replicate (m x : Nat) : prodList (List.replicate m x) = x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, prodList, ih, Nat.pow_succ, Nat.mul_comm]

end Tree
