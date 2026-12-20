import Shuffle.Chains2B

/-!
# `Shuffle.Correlation`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleCorrelation.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleChainBounds.lean`
* `ShuffleCorrelation.lean`
-/

section

namespace Tree

/-! ### The tree instance -/

theorem pre_refl (a : Vertex) : pre a a = true := by
  simp [pre]

theorem pre_trans (a b c : Vertex) (h1 : pre a b = true) (h2 : pre b c = true) :
    pre a c = true := by
  simp only [pre, decide_eq_true_eq] at *
  exact List.IsPrefix.trans h1 h2

theorem pre_antisymm (a b : Vertex) (h1 : pre a b = true) (h2 : pre b a = true) : a = b := by
  simp only [pre, decide_eq_true_eq] at *
  exact h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

end Tree
end
