import Shuffle.Count

/-!
# `Shuffle.Lattice`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleLattice.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleBurnside.lean`
* `ShuffleBurnside2.lean`
* `ShuffleBurnsideDendroidal.lean`
* `ShuffleChainBounds.lean`
* `ShuffleChains.lean`
* `ShuffleChains2.lean`
* `ShuffleCorrelation.lean`
* `ShuffleCorrelationTrees.lean`
* `ShuffleDendroidal.lean`
* `ShuffleFamilies.lean`
* `ShuffleLattice.lean`
* `ShuffleSemantics.lean`
* `ShuffleSperner.lean`
* `ShuffleSperner2.lean`
-/

section

namespace Tree

/-! ## Vertices as paths from the root -/

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- The vertices of a tree, as paths of child indices from the root. -/
def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)

/-! ## Admissible subsets -/

abbrev Shuffle := List (Vertex × Vertex)

/-- `A ⊆ VS × VT`, down-closed in the first coordinate, up-closed in the second. -/
structure AdmissibleF (VS VT : List Vertex) (A : Shuffle) : Prop where
  sub  : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT
  down : ∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A
  up   : ∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A

/-- The admissible subsets of `V(S) × V(T)`: the "shuffles" of the lattice theorem. -/
def Admissible (S T : Tree) (A : Shuffle) : Prop :=
  AdmissibleF (vertices S) (vertices T) A

end Tree
end
