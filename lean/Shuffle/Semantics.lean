import Shuffle.SemanticsB
import ShuffleFamilies

/-!
# `Shuffle.Semantics`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleSemantics.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleChainBounds.lean`
* `ShuffleChains.lean`
* `ShuffleChains2.lean`
* `ShuffleCorrelation.lean`
* `ShuffleCorrelationTrees.lean`
* `ShuffleSemantics.lean`
* `ShuffleSymmetry.lean`
* `ShuffleSymmetry2.lean`
* `ShuffleSymmetry3.lean`
* `ShuffleSymmetry4.lean`
-/

section

namespace Tree

/-! # New material

## G1. The coefficients of `rankPoly` count admissible sets by size -/

theorem sumList_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_add f g l]; omega

theorem sumList_map_zero {α : Type} (f : α → Nat) (h : ∀ x, f x = 0) :
    ∀ l : List α, sumList (l.map f) = 0
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, h x, sumList_map_zero f h l]

/-! ### Counting the entries of a list of shuffles by length -/

theorem length_withIdx : ∀ (i : Nat) (Vs : List (List Vertex)),
    (withIdx i Vs).length = sumList (Vs.map List.length)
  | _, [] => rfl
  | i, V :: Vs => by
    simp only [withIdx, List.length_append, List.length_map, List.map_cons, sumList,
      length_withIdx (i + 1) Vs]

/-- `|V(T)| = T.size`. -/
theorem length_vertices : ∀ T : Tree, (vertices T).length = T.size
  | node cs => by
    rw [vertices, List.length_cons, length_withIdx, List.map_map, size, Nat.add_comm]
    congr 2
    apply List.map_congr_left
    intro c hc
    exact length_vertices c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc

/-! ### Entries of `shuffles S T` are duplicate-free, so length = cardinality -/

theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, hl => by
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    refine ⟨fun hm => ?_, nodup_map_on f l
      (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hl⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he
    rw [this] at hb; exact ha hb

/-! ## G2. `upCounts S` lists `|↑A|` over the genuine ideals `A` of `V(S)`

An ideal of `V(S)` is a down-closed set of vertices. The admissible subsets of
`V(S) × V(C)` (`C = node []`, one vertex `[]`) are exactly `I × {[]}` for the
ideals `I`, so `ideals S` is read off the enumeration `shuffles S (node [])`
and inherits soundness, completeness and injectivity from the lattice theorem. -/

theorem vertices_C : vertices (node []) = [[]] := by simp [vertices, withIdx]

/-! ### Counting the ideals above an ideal -/

theorem sumList_perm {l l' : List Nat} (h : l.Perm l') : sumList l = sumList l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## G3. Maximal chains of the enumeration = linear extensions

`maxChainCount S T` (maximal chains of `shuffles S T` under the one-cell
covering test `coversB`) equals `linExtCount S T` (orderings of the cells all
of whose prefixes are admissible) for all `S`, `T`. The bijection, at each
step, sends a cover `B` of `A` in the enumeration to the unique cell
`newCell A B ∈ B \ A`; its inverse sends an admissible new cell `p` to the
representative of `p :: A` given by the lattice theorem. -/

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem pairs_nodup : ∀ (ss ts : List Vertex), ss.Nodup → ts.Nodup → (pairs ss ts).Nodup
  | [], _, _, _ => List.nodup_nil
  | s :: ss, ts, hs, ht => by
    obtain ⟨hs1, hs2⟩ := List.nodup_cons.mp hs
    rw [pairs, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => by cases e; rfl) ht, pairs_nodup ss ts hs2 ht, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_pairs.mp hb).1
    rw [← hab] at this; exact hs1 this

theorem cells_nodup (S T : Tree) : (cells S T).Nodup :=
  pairs_nodup _ _ (vertices_nodup S) (vertices_nodup T)

theorem length_filter_ne {α : Type} [DecidableEq α] (p : α) :
    ∀ l : List α, l.Nodup → p ∈ l → (l.filter fun c => decide (c ≠ p)).length + 1 = l.length
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, hnd, hp => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with e | e
    · subst e
      have : l.filter (fun c => decide (c ≠ p)) = l :=
        List.filter_eq_self.mpr fun c hc => by
          simp only [decide_eq_true_eq]; intro e; subst e; exact ha hc
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, this, List.length_cons]
    · have hne : a ≠ p := fun e => ha (e ▸ ‹p ∈ l›)
      have := length_filter_ne p l hl e
      simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.length_cons]
      simp only [ne_eq] at this
      omega

theorem remaining_cons (S T : Tree) (A : List Cell) (p : Cell) :
    remaining S T (p :: A) = (remaining S T A).filter fun c => decide (c ≠ p) := by
  unfold remaining
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  simp only [List.mem_cons, not_or, Bool.decide_and, ne_eq]

theorem sumList_map_perm {α : Type} (g : α → Nat) {l l' : List α} (h : l.Perm l') :
    sumList (l.map g) = sumList (l'.map g) :=
  sumList_perm (h.map g)

end Tree
end
