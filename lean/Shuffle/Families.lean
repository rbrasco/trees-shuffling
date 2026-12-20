import Shuffle.Lattice

/-!
# `Shuffle.Families`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleFamilies.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleChainBounds.lean`
* `ShuffleChains.lean`
* `ShuffleChains2.lean`
* `ShuffleCoarse.lean`
* `ShuffleCorrelation.lean`
* `ShuffleCorrelationTrees.lean`
* `ShuffleFamilies.lean`
* `ShuffleRank.lean`
* `ShuffleSemantics.lean`
* `ShuffleSperner.lean`
* `ShuffleSperner2.lean`
-/

section

namespace Tree

/-! ## The families -/

/-- The corolla / single vertex. -/
def C : Tree := node []

/-! ### Cells -/

abbrev Cell := Vertex × Vertex

def pairs : List Vertex → List Vertex → List Cell
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => (s, t)) ++ pairs ss ts

theorem mem_pairs {ss ts : List Vertex} {p : Cell} :
    p ∈ pairs ss ts ↔ p.1 ∈ ss ∧ p.2 ∈ ts := by
  induction ss with
  | nil => simp [pairs]
  | cons s ss ih =>
    simp only [pairs, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
      · exact Or.inr ⟨h1, h2⟩

/-- All cells `V(S) × V(T)`: the top element of the lattice. -/
def cells (S T : Tree) : List Cell := pairs (vertices S) (vertices T)

theorem mem_cells {S T : Tree} {p : Cell} :
    p ∈ cells S T ↔ p.1 ∈ vertices S ∧ p.2 ∈ vertices T := mem_pairs

/-! ### Existence of a linear extension -/

theorem length_filter_mono {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (xs.filter f).length ≤ (xs.filter g).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := length_filter_mono f g h xs
    by_cases hf : f x = true
    · have hg := h x hf
      simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
    · by_cases hg : g x = true
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem length_filter_lt {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (∃ x ∈ xs, g x = true ∧ f x = false) →
      (xs.filter f).length < (xs.filter g).length
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: xs, ⟨y, hy, hgy, hfy⟩ => by
    rcases List.mem_cons.mp hy with hyx | hy
    · rw [hyx] at hgy hfy
      have hf : ¬ f x = true := by simp [hfy]
      simp only [List.filter_cons, hf, hgy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := length_filter_mono f g h xs; omega
    · have ih := length_filter_lt f g h xs ⟨y, hy, hgy, hfy⟩
      by_cases hf : f x = true
      · have hg := h x hf
        simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
      · by_cases hg : g x = true
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

end Tree
end
