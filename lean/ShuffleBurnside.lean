import Shuffle.Burnside
import Shuffle.SemanticsB

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Shuffles up to automorphisms: Burnside's lemma (Lean 4 core, no Mathlib)

Formalises Proposición `prop:burnside` of `latex/extensiones/extensiones.tex`
(§"Shuffles salvo automorfismos"). Self-contained; the tree definitions of §5,
from `inductive Tree` to `Admissible`, are copied verbatim from
`ShuffleLattice.lean` (a tree is its vertex poset; vertices are root paths,
ordered by the prefix order).

**Proved (no `sorry`; only `propext`, `Classical.choice`, `Quot.sound`):**

* §2 Burnside's lemma, counting form, for a finite group given as a
  duplicate-free list closed under product and inverse (`FinGroup`; the group
  laws are required only on listed elements) acting on a finite list
  (`FinAction`): `burnside : |G| · orbitCount = Σ_g fixCount g`.
  `orbitCount` is the length of a greedy list of orbit representatives, and
  `orbitReps_spec` shows that it counts orbits (representatives in distinct
  orbits, every point in the orbit of one).
* §3 `autGroup`: all automorphisms of a finite relation, as image lists
  (brute force over arrangements), form a `FinGroup` (`mem_autGroup`);
  `FinGroup.prod`, with `length_prod : |G × H| = |G| · |H|`.
* §4 for a finite group acting on a finite relation `(P, ≤)` by automorphisms
  (`PosetAction`):
  (a) `actSet_isIdeal`, `length_actSet`: `g·A` is an order ideal of the same
      size if `A` is; `idealAction` is the induced action on `J(P)`;
  (c) `burnside_ideals`: `|G| · #(G-orbits on J(P)) = Σ_g |Fix g|`;
  (b) `actSet_eq_iff`, `saturated_iff_orbits`, `isIdeal_iff_quotient`,
      `fixed_ideal_iff`: an ideal is fixed by `g` iff it is a union of
      `⟨g⟩`-orbits, and a union of orbits is an ideal iff it is down-closed
      for `O ≤ O' :⟺ ∃ p ∈ O, p' ∈ O', p ≤ p'` (`QLe`), i.e. iff the set of
      orbits it contains is an ideal of `P/⟨g⟩`; `qle_refl`, `qle_trans`,
      `qle_antisymm`: if `≤` is a partial order, `QLe` is a partial order on
      orbits (the paper's "Es un orden").
* §5 for trees `S`, `T`: `autV T` is `Aut V(T)` (`mem_autV`), `shGroup S T`
  is `G = Aut V(S) × Aut V(T)` acting cellwise on `V(S) × V(T)`
  (`shAction`); `admissible_iff_ideal`: the admissible sets of
  `ShuffleLattice.lean` are the order ideals of `V(S) × V(T)^op`;
  `burnside_shuffles`, `fixed_shuffle_iff`, `quotient_order` are (c), (b) and
  the order property for this action.
* §6 (`native_decide` only in `example`s) the seven rows of the table:
  `sh(S,T)`, `|G|`, `Σ_g |Fix g|`, hence the number of orbits (22, 42, 108,
  20, 35, 66, 99) via the proved Burnside lemma (`orbits_of_tableData`);
  cross-checks: direct orbit enumeration on two small rows, `sh` by the
  Hoffbeck–Moerdijk recursion, and `|Fix g| = |J(P/⟨g⟩)|` for every `g` of
  every row with the quotient poset computed separately (`quotIdealCount`).

**Not formalised:**

* the dendroidal side: shuffles as trees, the action of `Aut S × Aut T` on
  them and `B_{(α,β)R} = (α × β)(B_R)`, the reduction to reduced trees
  (Hoffbeck–Moerdijk Cor. 4.5) and `Aut S_red = Aut V(S)`. Here "shuffle"
  means admissible set, and `ShuffleLattice.lean` only proves that these are
  `sh(S,T)` in number;
* the equality of cardinalities `|Fix g| = |J(P/⟨g⟩)|` as a general theorem:
  (b) proves the characterisation of fixed ideals as ideals of the quotient
  (with orbits described by `OrbRel`, not as a type), and the equality of
  counts is checked only on the seven examples.

**Convention.** As in `ShuffleLattice.lean`, admissible sets are down-closed
in `S` and up-closed in `T`, i.e. ideals of `Q = V(S) × V(T)^op = P^op`, where
`P = V(S)^op × V(T)` is the poset of the paper. Complementation `A ↦ P ∖ A`
is a `G`-equivariant bijection `J(P^op) → J(P)`, and `(P/⟨g⟩)^op =
P^op/⟨g⟩`, so orbit and fixed-point counts are the same.
-/

set_option linter.unusedSectionVars false

section

/-! ### Computable quotient `P/⟨g⟩` (used only to check `|Fix g| = |J(P/⟨g⟩)|` on examples) -/

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

/-- Representatives of the `⟨g⟩`-orbits (`g^k`, `k ≤ |P|`, covers each orbit). -/
def quotReps (g : G) : List β :=
  orbitReps (List.range (X.P.length + 1)) (fun k => X.iter g k) X.P

/-- `x, g x, …, g^n x`. -/
def orbitListAux (g : G) : Nat → β → List β
  | 0, x => [x]
  | n + 1, x => x :: orbitListAux g n (X.act g x)

/-- The `⟨g⟩`-orbit of `x` (with repetitions): `g^k x` for `k ≤ |P|`. -/
def orbitList (g : G) (x : β) : List β := X.orbitListAux g X.P.length x

/-- `|J(P/⟨g⟩)|`, computed: the orbits are indexed by `0, …, m-1` and
`i ≤ j` iff some element of orbit `i` is `≤` some element of orbit `j`. -/
def quotIdealCount (g : G) : Nat :=
  let os := (X.quotReps g).map fun x => dedup (X.orbitList g x)
  (ideals (List.range os.length) fun i j =>
    (os.getD i []).any fun a => (os.getD j []).any fun b => X.le a b).length

end PosetAction

namespace Tree

/-! ## Admissible subsets -/

/-- The order of `V(T)` (`v ≤ w` iff `v` is on the path from the root to `w`). -/
def pre (v w : Vertex) : Bool := v.isPrefixOf w

theorem pre_iff {v w : Vertex} : pre v w = true ↔ v <+: w := List.isPrefixOf_iff_prefix

/-- `Aut V(T)`: all order automorphisms of the vertex poset, as image lists. -/
def autV (T : Tree) : FinGroup (List Vertex) := autGroup (vertices_nodup T) pre

/-- The elements of `autV T` are exactly the bijections of `V(T)` that preserve and
reflect the order. -/
theorem mem_autV {T : Tree} {p : List Vertex} :
    p ∈ (autV T).elems ↔ p.Perm (vertices T) ∧ ∀ a ∈ vertices T, ∀ b ∈ vertices T,
      (app (vertices T) p a <+: app (vertices T) p b ↔ a <+: b) := by
  rw [autV, mem_autGroup]
  refine and_congr Iff.rfl ⟨fun h a ha b hb => ?_, fun h a ha b hb => ?_⟩
  · rw [← pre_iff, ← pre_iff, h a ha b hb]
  · apply Bool.eq_iff_iff.mpr
    rw [pre_iff, pre_iff]; exact h a ha b hb

/-- `G = Aut V(S) × Aut V(T)`. -/
def shGroup (S T : Tree) : FinGroup (List Vertex × List Vertex) := (autV S).prod (autV T)

/-- The cells `V(S) × V(T)`. -/
def cells (S T : Tree) : List (Vertex × Vertex) := pairList (vertices S) (vertices T)

/-- `q ≤ p` iff `q.1 ≤ p.1` in `V(S)` and `p.2 ≤ q.2` in `V(T)`: the order of
`V(S) × V(T)^op`, whose ideals are the admissible sets. -/
def cle (q p : Vertex × Vertex) : Bool := pre q.1 p.1 && pre p.2 q.2

/-- `(α, β)·(v, w) = (α v, β w)`. -/
def actCell (S T : Tree) (g : List Vertex × List Vertex) (x : Vertex × Vertex) : Vertex × Vertex :=
  (app (vertices S) g.1 x.1, app (vertices T) g.2 x.2)

theorem mem_shGroup {S T : Tree} {g : List Vertex × List Vertex} :
    g ∈ (shGroup S T).elems ↔ g.1 ∈ (autV S).elems ∧ g.2 ∈ (autV T).elems := mem_pairList

theorem mem_cells {S T : Tree} {x : Vertex × Vertex} :
    x ∈ cells S T ↔ x.1 ∈ vertices S ∧ x.2 ∈ vertices T := mem_pairList

/-- The action of `G` on the poset `V(S) × V(T)^op`. -/
def shAction (S T : Tree) : PosetAction (shGroup S T) (Vertex × Vertex) where
  P := cells S T
  le := cle
  act := actCell S T
  nodup := nodup_pairList (vertices_nodup T) (vertices_nodup S)
  maps := fun g hg x hx => by
    obtain ⟨h1, h2⟩ := mem_shGroup.mp hg
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    exact mem_cells.mpr ⟨app_mem (vertices_nodup S) (mem_autV.mp h1).1 x1,
      app_mem (vertices_nodup T) (mem_autV.mp h2).1 x2⟩
  act_one := fun x hx => by
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    show (app _ (vertices S) x.1, app _ (vertices T) x.2) = x
    rw [app_self (vertices_nodup S) x1, app_self (vertices_nodup T) x2]
  act_mul := fun g hg h hh x hx => by
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    show (app _ (mulP _ g.1 h.1) x.1, app _ (mulP _ g.2 h.2) x.2) = _
    rw [app_mulP (vertices_nodup S) x1, app_mulP (vertices_nodup T) x2]; rfl
  le_act := fun g hg x hx y hy => by
    obtain ⟨h1, h2⟩ := mem_shGroup.mp hg
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    obtain ⟨y1, y2⟩ := mem_cells.mp hy
    have e1 := ((autGroup_le (vertices_nodup S)).mp h1).2 _ x1 _ y1
    have e2 := ((autGroup_le (vertices_nodup T)).mp h2).2 _ y2 _ x2
    simp only [cle, actCell]
    rw [e1, e2]
where
  autGroup_le {B : List Vertex} (hB : B.Nodup) {p : List Vertex} :
      p ∈ (autGroup hB pre).elems ↔ p.Perm B ∧ ∀ a ∈ B, ∀ b ∈ B,
        pre (app B p a) (app B p b) = pre a b := mem_autGroup hB

/-- Admissible sets (the shuffles, by the lattice theorem) are exactly the order
ideals of `V(S) × V(T)^op`. -/
theorem admissible_iff_ideal (S T : Tree) (A : Shuffle) :
    Admissible S T A ↔ A ⊆ cells S T ∧ IsIdeal (cells S T) cle A := by
  constructor
  · intro h
    refine ⟨fun p hp => mem_cells.mpr (h.sub p hp), ?_⟩
    intro x hx y hy hle
    simp only [cle, Bool.and_eq_true, pre_iff] at hle
    have hy' := mem_cells.mp hy
    have h1 : (y.1, x.2) ∈ A := h.down x hx y.1 hy'.1 hle.1
    exact h.up _ h1 y.2 hy'.2 hle.2
  · rintro ⟨hsub, hI⟩
    refine ⟨fun p hp => mem_cells.mp (hsub hp), ?_, ?_⟩
    · intro p hp s' hs' hpre
      have hp' := mem_cells.mp (hsub hp)
      exact hI p hp (s', p.2) (mem_cells.mpr ⟨hs', hp'.2⟩)
        (by simp [cle, pre_iff, hpre])
    · intro p hp t' ht' hpre
      have hp' := mem_cells.mp (hsub hp)
      exact hI p hp (p.1, t') (mem_cells.mpr ⟨hp'.1, ht'⟩)
        (by simp [cle, pre_iff, hpre])

/-- The listed ideals are the admissible sets (each as a sublist of `cells S T`). -/
theorem mem_ideals_cells {S T : Tree} {A : Shuffle} :
    A ∈ ideals (cells S T) cle ↔ A.Sublist (cells S T) ∧ Admissible S T A := by
  rw [mem_ideals, admissible_iff_ideal]
  exact ⟨fun ⟨h, hI⟩ => ⟨h, h.subset, hI⟩, fun ⟨h, _, hI⟩ => ⟨h, hI⟩⟩

theorem cle_refl : ∀ x ∈ cells S T, cle x x = true := by
  intro x _; simp [cle, pre_iff]

theorem cle_trans : ∀ x ∈ cells S T, ∀ y ∈ cells S T, ∀ z ∈ cells S T,
    cle x y = true → cle y z = true → cle x z = true := by
  intro x _ y _ z _ h₁ h₂
  simp only [cle, Bool.and_eq_true, pre_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem cle_antisymm : ∀ x ∈ cells S T, ∀ y ∈ cells S T,
    cle x y = true → cle y x = true → x = y := by
  intro x _ y _ h₁ h₂
  simp only [cle, Bool.and_eq_true, pre_iff] at h₁ h₂
  have a := h₁.1.eq_of_length (Nat.le_antisymm h₁.1.length_le h₂.1.length_le)
  have b := h₂.2.eq_of_length (Nat.le_antisymm h₂.2.length_le h₁.2.length_le)
  exact Prod.ext a b

/-- **Proposition `prop:burnside`, counting form.** With `G = Aut V(S) × Aut V(T)`
acting on the shuffle lattice (admissible sets = ideals of `V(S) × V(T)^op`),
`|Aut V(S)| · |Aut V(T)| · #orbits = Σ_{g ∈ G} |Fix g|`. -/
theorem burnside_shuffles (S T : Tree) :
    (autV S).elems.length * (autV T).elems.length *
        orbitCount (shGroup S T).elems (shAction S T).actSet (ideals (cells S T) cle) =
      ((shGroup S T).elems.map fun g =>
        fixCount (shAction S T).actSet g (ideals (cells S T) cle)).sum := by
  rw [← FinGroup.length_prod]
  exact (shAction S T).burnside_ideals

/-- **Proposition `prop:burnside`, fixed points.** For `g ∈ G`, an admissible set `A`
is fixed by `g` iff it is a union of `⟨g⟩`-orbits of cells that is down-closed for the
quotient order of `P/⟨g⟩`, i.e. an ideal of `P/⟨g⟩`; and that quotient relation is a
partial order on orbits. -/
theorem fixed_shuffle_iff {S T : Tree} {g : List Vertex × List Vertex}
    (hg : g ∈ (shGroup S T).elems) {A : Shuffle} (hA : A ∈ ideals (cells S T) cle) :
    (shAction S T).actSet g A = A ↔
      ((∀ x ∈ cells S T, ∀ y, (shAction S T).OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
        ∀ x ∈ cells S T, ∀ y ∈ A, (shAction S T).QLe g x y → x ∈ A) := by
  obtain ⟨hs, hI⟩ := mem_ideals.mp hA
  have := PosetAction.fixed_ideal_iff (X := shAction S T) hg hs
  exact ⟨fun h => this.mp ⟨h, hI⟩, fun h => (this.mpr h).1⟩

/-- `burnside_shuffles` with `|Fix g|` computed by the cheaper test `stableB`. -/
theorem burnside_shuffles_stableB (S T : Tree) :
    (autV S).elems.length * (autV T).elems.length *
        orbitCount (shGroup S T).elems (shAction S T).actSet (ideals (cells S T) cle) =
      ((shGroup S T).elems.map fun g =>
        ((ideals (cells S T) cle).filter ((shAction S T).stableB g)).length).sum := by
  rw [← FinGroup.length_prod]
  exact (shAction S T).burnside_ideals_stableB

/-- The number of `G`-orbits of shuffles (admissible sets). -/
def orbits (S T : Tree) : Nat :=
  orbitCount (shGroup S T).elems (shAction S T).actSet (ideals (cells S T) cle)

/-- `(#shuffles, |G|, Σ_g |Fix g|)`, computed. -/
def tableData (S T : Tree) : Nat × Nat × Nat :=
  let J := ideals (cells S T) cle
  (J.length, (shGroup S T).elems.length,
    ((shGroup S T).elems.map fun g => (J.filter ((shAction S T).stableB g)).length).sum)

/-- Reading the number of orbits off the computed data, by Burnside. -/
theorem orbits_of_tableData {S T : Tree} {n k o : Nat} (h : tableData S T = (n, k, k * o))
    (hk : 0 < k) : orbits S T = o := by
  have hb : (shGroup S T).elems.length * orbits S T =
      ((shGroup S T).elems.map fun g =>
        ((ideals (cells S T) cle).filter ((shAction S T).stableB g)).length).sum :=
    (shAction S T).burnside_ideals_stableB
  simp only [tableData, Prod.mk.injEq] at h
  obtain ⟨_, h1, h2⟩ := h
  rw [h1, h2] at hb
  exact Nat.eq_of_mul_eq_mul_left hk hb

theorem quotient_order {S T : Tree} {g : List Vertex × List Vertex}
    (hg : g ∈ (shGroup S T).elems) {x y z : Vertex × Vertex}
    (hx : x ∈ cells S T) (hy : y ∈ cells S T) (hz : z ∈ cells S T) :
    (shAction S T).QLe g x x ∧
    ((shAction S T).QLe g x y → (shAction S T).QLe g y z → (shAction S T).QLe g x z) ∧
    ((shAction S T).QLe g x y → (shAction S T).QLe g y x → (shAction S T).OrbRel g x y) :=
  ⟨PosetAction.qle_refl (X := shAction S T) cle_refl hx,
   PosetAction.qle_trans hg cle_trans hx hy hz,
   PosetAction.qle_antisymm hg cle_refl cle_trans cle_antisymm hx hy⟩

end Tree

/-! ## 6. The table of `prop:burnside` (evaluated; `native_decide` only here)

`L n` has `n + 1` vertices (as in the other files), so the paper's `L_2, L_3, L_4`
are `L 1, L 2, L 3`; `St m` is the star with `m` leaves (vertex poset: a root
and `m` maximal vertices); `B2`, `B3` are the complete binary trees with `3` and
`7` vertices. -/

namespace Examples
open Tree

def L : Nat → Tree
  | 0 => .node []
  | n + 1 => .node [L n]

def St (m : Nat) : Tree := .node (List.replicate m (.node []))

def B2 : Tree := .node [.node [], .node []]

def B3 : Tree := .node [B2, B2]

/-- Thesis, Annex A: `S` has two children with three leaves each, `T` two
children with one child with two leaves each (vertex posets). -/
def annexS : Tree := .node [.node [], .node []]

def annexT : Tree := .node [.node [.node []], .node [.node []]]

/-- `|Fix g| = |J(P/⟨g⟩)|` for every `g ∈ G` (the right side computed by
`quotIdealCount`, independently of the general theorem). -/
def fixMatchesQuotient (S T : Tree) : Bool :=
  let J := ideals (cells S T) cle
  (shGroup S T).elems.all fun g =>
    (J.filter ((shAction S T).stableB g)).length == (shAction S T).quotIdealCount g

/-! The table. Each example certifies by `native_decide` that
`tableData S T = (sh(S,T), |G|, |G| · o)` and concludes `orbits S T = o` from
Burnside's lemma (`orbits_of_tableData`). -/

example : orbits (St 2) (St 2) = 22 :=
  orbits_of_tableData (n := 50) (k := 4) (by native_decide) (by decide)

example : orbits (St 3) (St 2) = 42 :=
  orbits_of_tableData (n := 206) (k := 12) (by native_decide) (by decide)

example : orbits (St 3) (St 3) = 108 :=
  orbits_of_tableData (n := 1458) (k := 36) (by native_decide) (by decide)

example : orbits B2 (L 2) = 20 :=
  orbits_of_tableData (n := 30) (k := 2) (by native_decide) (by decide)

example : orbits B2 (L 3) = 35 :=
  orbits_of_tableData (n := 55) (k := 2) (by native_decide) (by decide)

example : orbits B3 (L 1) = 66 :=
  orbits_of_tableData (n := 222) (k := 8) (by native_decide) (by decide)

example : orbits annexS annexT = 99 :=
  orbits_of_tableData (n := 296) (k := 4) (by native_decide) (by decide)

/-! Cross-checks: the orbit count by direct enumeration of orbits (small rows),
the recursion `sh` of Hoffbeck–Moerdijk, and `|Fix g| = |J(P/⟨g⟩)|`. -/

example : orbits (St 2) (St 2) = 22 ∧ orbits B2 (L 2) = 20 := by native_decide

example : sh (St 2) (St 2) = 50 ∧ sh (St 3) (St 2) = 206 ∧ sh (St 3) (St 3) = 1458 ∧
    sh B2 (L 2) = 30 ∧ sh B2 (L 3) = 55 ∧ sh B3 (L 1) = 222 ∧ sh annexS annexT = 296 := by
  native_decide

example : fixMatchesQuotient (St 2) (St 2) ∧ fixMatchesQuotient (St 3) (St 2) ∧
    fixMatchesQuotient (St 3) (St 3) ∧ fixMatchesQuotient B2 (L 2) ∧
    fixMatchesQuotient B2 (L 3) ∧ fixMatchesQuotient B3 (L 1) ∧
    fixMatchesQuotient annexS annexT := by native_decide

end Examples

end
