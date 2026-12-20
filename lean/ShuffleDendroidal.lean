import ShuffleKOrder
import ShuffleLattice

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# The dendroidal half of the lattice theorem for two trees
(Lean 4 core, no Mathlib)

Companion to `latex/extensiones/extensiones.tex`, Thm. `teo:reticulo` and
Cor. `cor:reticulo`, and to `latex/extensiones/borradores/dendroidal_lean.tex`.
Standalone. Everything in the namespaces `KLattice` and `ShuffleLattice` is
copied literally:
* `KLattice`: `ShuffleKOrder.lean` from `namespace KLattice` to the end of
  `step_isCover` (= all of `ShuffleKLatticeTrees.lean`: `PT`, `Sh`, `IsSh`,
  `Step`, `exLe`, `Inv`, `exLe_iff_inv_subset`, faithfulness lemmas
  `mem_allSh_iff`, `inv_iff_invW`, `step_iff_up`, …; then `step_unique`,
  `step_isCover`), plus `inChain_ne_leaf`, `Gall`, `inv_gall` from Part 3;
* `ShuffleLattice`: all of `ShuffleLattice.lean` up to `lattice_theorem`
  (the `#eval`/`native_decide` sanity checks are dropped).
Everything is wrapped in `namespace ShuffleDendroidal` to avoid clashes.

**New part (`ShuffleDendroidal.Dendro`)**, for `k = 2`, `ts = [S, T]`:
* `Copy R j e f` (a vertex of `R` copying a vertex of tree `j`, with output
  edge `(e, f)`) and `BR S T R` = the paper's
  `B_R = {(v, w) : R contains a copy a ⊗ w of w with a ⊑ v}` (`BRt`: relative
  to the current trees); `IsIdeal S T B`: ideals of `V(S)^op × V(T)`.
* `reticulo S T` (Thm. reticulo, **any** trees with leaves, stumps allowed):
  `R ↦ B_R` maps 2-fold shuffles to ideals (`brt_isIdeal`), injectively
  (`brt_injective`) and onto (`brt_surj`).
* `br_iff_inv`, `br_iff_exists_inv`, `inv_shape` (stump-free): `(v, w) ∈ B_R`
  iff `(λ, v, w) ∈ Inv(R)` for one / every branch `λ` through `v` and `w`.
* Cor. reticulo (stump-free): `exLe_iff_br_subset` ((i)); `isCover_iff_step`,
  `step_br_add`, `isCover_iff_add_one` ((ii)); `step_card`, `card_le_card`,
  `card_le_pairs` ((iii), grading by `|B_R|`).
* Count (stumps allowed, `S, T ≠ η`): `prn` prunes the leaves, `vmap` maps
  vertex paths of `S` to the root-path `Vertex` encoding of `prn S`
  (`vmap_mem`, `vmap_surj`, `vmap_prefix`, `vmap_inj`); complementation
  `toA`/`toB` matches ideals with `ShuffleLattice.Admissible` sets;
  `exists_enum_sh`, `card_shuffles_eq_sh`:
  `#(2-fold shuffles of S, T) = sh (prn S) (prn T)`, via `lattice_theorem`.
No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

section

/-! ## Part D (new in `ShuffleDendroidal.lean`): the dendroidal half of Thm. reticulo -/

namespace Dendro
open KLattice

/-! ### Vertices, copies and the set `B_R` -/

/-- `VPath t p`: `p` is the path (sequence of inputs) from the root of `t` to a
vertex of `t`; the output edge of that vertex is the edge at path `p`. -/
inductive VPath : PT → List Nat → Prop
  | root {ds : List PT} : VPath (.node ds) []
  | cons {ds : List PT} {a : Nat} {d : PT} {p : List Nat} :
      ds[a]? = some d → VPath d p → VPath (.node ds) (a :: p)

abbrev Pair := List Nat × List Nat

/-- Copies in a 2-fold shuffle of `(S, T)` (tree `0` is `S`, tree `1` is `T`).
`Copy R j e f` iff `R` has a vertex that is a copy of a vertex of tree `j`
whose output edge is `(e, f)`, the edge of `S` at path `e` and the edge of `T`
at path `f`. For `j = 1` this is the black vertex `e ⊗ w`, `w` the vertex of
`T` at path `f`; for `j = 0` the white vertex `v ⊗ f`, `v` at path `e`.
Crossing a copy of the root of the current `S` (label `0`) through its input
`a` extends the `S`-coordinate by `a`, and similarly for `T`. -/
inductive Copy : Sh → Nat → List Nat → List Nat → Prop
  | here {i : Nat} {cs : List Sh} : Copy (.node i cs) i [] []
  | up0 {cs : List Sh} {a : Nat} {c : Sh} {j : Nat} {e f : List Nat} :
      cs[a]? = some c → Copy c j e f → Copy (.node 0 cs) j (a :: e) f
  | up1 {cs : List Sh} {b : Nat} {c : Sh} {j : Nat} {e f : List Nat} :
      cs[b]? = some c → Copy c j e f → Copy (.node 1 cs) j e (b :: f)

/-- `B_R` relative to the current trees `ts` (`tr ts 0 = S`, `tr ts 1 = T`):
the pairs `(v, w) ∈ V(S) × V(T)` such that `R` contains a copy `a ⊗ w` of `w`
with `a ⊑ v` (the edge `a` lies on the path from the root to `out(v)`, i.e.
its path is a prefix of the path of `v`). -/
def BRt (ts : List PT) (R : Sh) (x : Pair) : Prop :=
  VPath (tr ts 0) x.1 ∧ VPath (tr ts 1) x.2 ∧ ∃ a, a <+: x.1 ∧ Copy R 1 a x.2

/-- The paper's `B_R` for a 2-fold shuffle `R` of `S` and `T` (Thm. reticulo). -/
def BR (S T : PT) (R : Sh) : Pair → Prop := BRt [S, T] R

/-- Order ideals of `V(S)^op × V(T)`: subsets of `V(S) × V(T)` closed upwards
in the `S` coordinate and downwards in the `T` coordinate (the paper's
"admissible" sets). -/
structure IsIdeal (S T : PT) (B : Pair → Prop) : Prop where
  sub : ∀ x, B x → VPath S x.1 ∧ VPath T x.2
  upS : ∀ p q p', B (p, q) → VPath S p' → p <+: p' → B (p', q)
  downT : ∀ p q q', B (p, q) → VPath T q' → q' <+: q → B (p, q')

/-- Only trees `0` and `1` are non-trivial. -/
def H2 (ts : List PT) : Prop := ∀ l, 2 ≤ l → tr ts l = .leaf

theorem h2_pair (S T : PT) : H2 [S, T] := by
  intro l hl
  simp only [tr]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

theorem tr_pair0 (S T : PT) : tr [S, T] 0 = S := rfl

theorem tr_pair1 (S T : PT) : tr [S, T] 1 = T := rfl

theorem h2_descend {ts : List PT} (h : H2 ts) (i a : Nat) : H2 (descend ts i a) := by
  intro l hl
  rw [tr_descend]
  split
  · next e => subst e; rw [h l hl]; rfl
  · exact h l hl

theorem lt_two_of_node {ts : List PT} (h : H2 ts) {i : Nat} {ds : List PT}
    (hi : tr ts i = .node ds) : i = 0 ∨ i = 1 := by
  by_cases hl : 2 ≤ i
  · rw [h i hl] at hi; cases hi
  · omega

theorem not_vpath_leaf {p : List Nat} : ¬ VPath .leaf p := by
  intro h; cases h

theorem vpath_nil {t : PT} {p : List Nat} (h : VPath t p) : VPath t [] := by
  cases h <;> exact .root

theorem vpath_getD {ds : List PT} {a : Nat} {p : List Nat} (h : VPath (ds.getD a .leaf) p) :
    ∃ d, ds[a]? = some d ∧ VPath d p := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : ds[a]? with
  | none => rw [hx] at h; exact absurd h not_vpath_leaf
  | some d => rw [hx] at h; exact ⟨d, rfl, h⟩

theorem vpath_kid {ds : List PT} {a : Nat} {p : List Nat} :
    VPath ((PT.node ds).kid a) p ↔ VPath (.node ds) (a :: p) := by
  constructor
  · intro h
    obtain ⟨d, hd, hp⟩ := vpath_getD (ds := ds) (a := a) h
    exact .cons hd hp
  · intro h
    cases h with
    | cons hd hp => rw [kid_node hd]; exact hp

theorem prefix_cons_cases {b : Nat} {q q' : List Nat} (h : q' <+: b :: q) :
    q' = [] ∨ ∃ q'', q' = b :: q'' ∧ q'' <+: q := by
  cases q' with
  | nil => exact .inl rfl
  | cons c q'' =>
    rw [List.cons_prefix_cons] at h
    obtain ⟨rfl, h⟩ := h
    exact .inr ⟨q'', rfl, h⟩

theorem not_copy_leaf {j : Nat} {e f : List Nat} : ¬ Copy .leaf j e f := by
  intro h; cases h

theorem copy_node0 {cs : List Sh} {e f : List Nat} :
    Copy (.node 0 cs) 1 e f ↔ ∃ a c e', e = a :: e' ∧ cs[a]? = some c ∧ Copy c 1 e' f := by
  constructor
  · intro h
    cases h with
    | up0 hc h => exact ⟨_, _, _, rfl, hc, h⟩
  · rintro ⟨a, c, e', rfl, hc, h⟩
    exact .up0 hc h

theorem copy_node1 {cs : List Sh} {e f : List Nat} :
    Copy (.node 1 cs) 1 e f ↔
      (e = [] ∧ f = []) ∨ ∃ b c f', f = b :: f' ∧ cs[b]? = some c ∧ Copy c 1 e f' := by
  constructor
  · intro h
    cases h with
    | here => exact .inl ⟨rfl, rfl⟩
    | up1 hc h => exact .inr ⟨_, _, _, rfl, hc, h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨b, c, f', rfl, hc, h⟩)
    · exact .here
    · exact .up1 hc h

theorem not_brt_leaf {ts : List PT} {x : Pair} : ¬ BRt ts .leaf x := by
  rintro ⟨_, _, _, _, h⟩; exact not_copy_leaf h

/-- `B_R` at a white root (a copy of the root of `S`): no pair `(r_S, w)`, and
above the input `a` it is `B` of the shuffle there. -/
theorem brt_node0_nil {ts : List PT} {cs : List Sh} {q : List Nat} :
    ¬ BRt ts (.node 0 cs) ([], q) := by
  rintro ⟨_, _, e, he, h⟩
  rw [List.prefix_nil] at he; subst he
  obtain ⟨_, _, _, h, _⟩ := copy_node0.mp h
  cases h

theorem brt_node0_at {ts : List PT} {ds : List PT} {cs : List Sh} {a : Nat} {c : Sh}
    {p q : List Nat} (h0 : tr ts 0 = .node ds) (hc : cs[a]? = some c) :
    BRt ts (.node 0 cs) (a :: p, q) ↔ BRt (descend ts 0 a) c (p, q) := by
  simp only [BRt, tr_descend_self, tr_descend_ne (show (1 : Nat) ≠ 0 by omega), h0, vpath_kid]
  constructor
  · rintro ⟨h1, h2, e, he, h⟩
    obtain ⟨a', c', e', rfl, hc', h⟩ := copy_node0.mp h
    rw [List.cons_prefix_cons] at he
    obtain ⟨rfl, he⟩ := he
    rw [hc] at hc'; cases hc'
    exact ⟨h1, h2, e', he, h⟩
  · rintro ⟨h1, h2, e, he, h⟩
    exact ⟨h1, h2, a :: e, List.cons_prefix_cons.mpr ⟨rfl, he⟩, .up0 hc h⟩

theorem brt_node0_none {ts : List PT} {cs : List Sh} {a : Nat} {p q : List Nat}
    (hc : cs[a]? = none) : ¬ BRt ts (.node 0 cs) (a :: p, q) := by
  rintro ⟨_, _, e, he, h⟩
  obtain ⟨a', c', e', rfl, hc', _⟩ := copy_node0.mp h
  rw [List.cons_prefix_cons] at he
  obtain ⟨rfl, _⟩ := he
  rw [hc] at hc'; cases hc'

/-- `B_R` at a black root (a copy of the root of `T`): the whole row
`V(S) × {r_T}`, and above the input `b` it is `B` of the shuffle there. -/
theorem brt_node1_nil {ts : List PT} {es : List PT} {cs : List Sh} {p : List Nat}
    (h1 : tr ts 1 = .node es) : BRt ts (.node 1 cs) (p, []) ↔ VPath (tr ts 0) p := by
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h
    refine ⟨h, by rw [h1]; exact .root, [], List.nil_prefix, .here⟩

theorem brt_node1_at {ts : List PT} {es : List PT} {cs : List Sh} {b : Nat} {c : Sh}
    {p q : List Nat} (h1 : tr ts 1 = .node es) (hc : cs[b]? = some c) :
    BRt ts (.node 1 cs) (p, b :: q) ↔ BRt (descend ts 1 b) c (p, q) := by
  simp only [BRt, tr_descend_self, tr_descend_ne (show (0 : Nat) ≠ 1 by omega), h1, vpath_kid]
  constructor
  · rintro ⟨h1, h2, e, he, h⟩
    rcases copy_node1.mp h with ⟨_, h⟩ | ⟨b', c', f', hf, hc', h⟩
    · cases h
    · cases hf
      rw [hc] at hc'; cases hc'
      exact ⟨h1, h2, e, he, h⟩
  · rintro ⟨h1, h2, e, he, h⟩
    exact ⟨h1, h2, e, he, .up1 hc h⟩

theorem brt_node1_none {ts : List PT} {cs : List Sh} {b : Nat} {p q : List Nat}
    (hc : cs[b]? = none) : ¬ BRt ts (.node 1 cs) (p, b :: q) := by
  rintro ⟨_, _, e, he, h⟩
  rcases copy_node1.mp h with ⟨_, h⟩ | ⟨b', c', f', hf, hc', _⟩
  · cases h
  · cases hf
    rw [hc] at hc'; cases hc'

theorem brt_node0_root {ts : List PT} {cs : List Sh} :
    ¬ BRt ts (.node 0 cs) ([], []) := brt_node0_nil

theorem brt_node1_root {ts : List PT} {ds es : List PT} {cs : List Sh}
    (h0 : tr ts 0 = .node ds) (h1 : tr ts 1 = .node es) : BRt ts (.node 1 cs) ([], []) :=
  (brt_node1_nil h1).mpr (by rw [h0]; exact .root)

/-! ### `B_R` is an ideal of `V(S)^op × V(T)` -/

theorem brt_downT {ts : List PT} {R : Sh} (h : IsSh ts R) : H2 ts →
    ∀ p q q', BRt ts R (p, q) → VPath (tr ts 1) q' → q' <+: q → BRt ts R (p, q') := by
  induction h with
  | leaf => intro _ p q q' hb; exact absurd hb not_brt_leaf
  | @node ts i ds cs hi hlen hch ih =>
    intro h2 p q q' hb hq' hpre
    rcases lt_two_of_node h2 hi with rfl | rfl
    · cases p with
      | nil => exact absurd hb brt_node0_nil
      | cons a p =>
        cases hc : cs[a]? with
        | none => exact absurd hb (brt_node0_none hc)
        | some c =>
          rw [brt_node0_at hi hc] at hb ⊢
          refine ih a c hc (h2_descend h2 0 a) p q q' hb ?_ hpre
          rwa [tr_descend_ne (show (1 : Nat) ≠ 0 by omega)]
    · cases q with
      | nil =>
        rw [List.prefix_nil] at hpre; subst hpre; exact hb
      | cons b q =>
        rcases prefix_cons_cases hpre with rfl | ⟨q'', rfl, hpre'⟩
        · exact (brt_node1_nil hi).mpr hb.1
        · cases hc : cs[b]? with
          | none => exact absurd hb (brt_node1_none hc)
          | some c =>
            rw [brt_node1_at hi hc] at hb ⊢
            refine ih b c hc (h2_descend h2 1 b) p q q'' hb ?_ hpre'
            rw [tr_descend_self, hi, vpath_kid]; rw [hi] at hq'; exact hq'

/-- Thm. reticulo, first step: `B_R` is admissible (an ideal of `V(S)^op × V(T)`). -/
theorem brt_isIdeal {ts : List PT} {R : Sh} (h : IsSh ts R) (h2 : H2 ts) :
    IsIdeal (tr ts 0) (tr ts 1) (BRt ts R) where
  sub := fun _ hb => ⟨hb.1, hb.2.1⟩
  upS := fun _ _ _ hb hp' hpre =>
    let ⟨_, h2', e, he, hc⟩ := hb
    ⟨hp', h2', e, he.trans hpre, hc⟩
  downT := fun p q q' hb hq' hpre => brt_downT h h2 p q q' hb hq' hpre

/-! ### Injectivity -/

theorem brt_injective {ts : List PT} {R : Sh} (h : IsSh ts R) : H2 ts →
    ∀ R', IsSh ts R' → (∀ x, BRt ts R x ↔ BRt ts R' x) → R = R' := by
  induction h with
  | leaf hl => intro _ R' h' _; exact (h'.eq_leaf hl).symm
  | @node ts i ds cs hi hlen hch ih =>
    intro h2 R' h' hiff
    cases h' with
    | leaf hl => rw [hl] at hi; cases hi
    | @node _ i' ds' cs' hi' hlen' hch' =>
      -- the label of the root is read off from `(r_S, r_T)`
      have hroot : ∀ {j j' : Nat} {cs cs' : List Sh} {d d' : List PT},
          tr ts j = .node d → tr ts j' = .node d' → j = 0 → j' = 1 →
          ¬ (∀ x, BRt ts (.node j cs) x ↔ BRt ts (.node j' cs') x) := by
        intro j j' cs cs' d d' hj hj' e e' hx
        subst e e'
        exact brt_node0_root ((hx _).mpr (brt_node1_root hj hj'))
      rcases lt_two_of_node h2 hi with rfl | rfl <;>
        rcases lt_two_of_node h2 hi' with rfl | rfl
      · rw [hi] at hi'; cases hi'
        congr 1
        apply List.ext_getElem?
        intro a
        cases hc : cs[a]? with
        | none =>
          have : cs.length ≤ a := List.getElem?_eq_none_iff.mp hc
          rw [eq_comm, List.getElem?_eq_none_iff]; omega
        | some c =>
          have ha : a < cs'.length := by have := lt_of_getElem? hc; omega
          rw [List.getElem?_eq_getElem ha]
          congr 1
          refine ih a c hc (h2_descend h2 0 a) _ (hch' a _ (List.getElem?_eq_getElem ha)) ?_
          rintro ⟨p, q⟩
          rw [← brt_node0_at hi hc, ← brt_node0_at hi (List.getElem?_eq_getElem ha)]
          exact hiff _
      · exact absurd hiff (hroot hi hi' rfl rfl)
      · exact absurd (fun x => (hiff x).symm) (hroot hi' hi rfl rfl)
      · rw [hi] at hi'; cases hi'
        congr 1
        apply List.ext_getElem?
        intro b
        cases hc : cs[b]? with
        | none =>
          have : cs.length ≤ b := List.getElem?_eq_none_iff.mp hc
          rw [eq_comm, List.getElem?_eq_none_iff]; omega
        | some c =>
          have hb : b < cs'.length := by have := lt_of_getElem? hc; omega
          rw [List.getElem?_eq_getElem hb]
          congr 1
          refine ih b c hc (h2_descend h2 1 b) _ (hch' b _ (List.getElem?_eq_getElem hb)) ?_
          rintro ⟨p, q⟩
          rw [← brt_node1_at hi hc, ← brt_node1_at hi (List.getElem?_eq_getElem hb)]
          exact hiff _

/-! ### Surjectivity onto the ideals -/

theorem size_kid_lt {ds : List PT} (a : Nat) : ((PT.node ds).kid a).size < (PT.node ds).size := by
  have := size_getD_le ds a
  simp only [PT.kid, PT.size]; omega

theorem brt_surj : ∀ n (ts : List PT), (tr ts 0).size + (tr ts 1).size ≤ n → H2 ts →
    ∀ B, IsIdeal (tr ts 0) (tr ts 1) B → ∃ R, IsSh ts R ∧ ∀ x, BRt ts R x ↔ B x := by
  intro n
  induction n with
  | zero =>
    intro ts hn h2 B hB
    have h0 : tr ts 0 = .leaf := by
      cases e : tr ts 0 with
      | leaf => rfl
      | node _ => rw [e] at hn; simp [PT.size] at hn
    have h1 : tr ts 1 = .leaf := by
      cases e : tr ts 1 with
      | leaf => rfl
      | node _ => rw [e] at hn; simp [PT.size] at hn
    refine ⟨.leaf, .leaf ?_, fun x => ⟨fun h => absurd h not_brt_leaf, fun h => ?_⟩⟩
    · intro l
      rcases Nat.lt_or_ge l 2 with hl | hl
      · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> assumption
      · exact h2 l hl
    · have := (hB.sub x h).1; rw [h0] at this; exact absurd this not_vpath_leaf
  | succ n ih =>
    intro ts hn h2 B hB
    -- Case A: a black root (copy of the root of `T`).
    have caseA : ∀ es, tr ts 1 = .node es → (∀ p, VPath (tr ts 0) p → B (p, [])) →
        ∃ R, IsSh ts R ∧ ∀ x, BRt ts R x ↔ B x := by
      intro es h1 hrow
      have hex : ∀ b, ∃ c : Sh, b < es.length →
          IsSh (descend ts 1 b) c ∧ ∀ x, BRt (descend ts 1 b) c x ↔ B (x.1, b :: x.2) := by
        intro b
        by_cases hb : b < es.length
        · have e0 : tr (descend ts 1 b) 0 = tr ts 0 := tr_descend_ne (by omega)
          have e1 : tr (descend ts 1 b) 1 = (PT.node es).kid b := by rw [tr_descend_self, h1]
          have hsz : (tr (descend ts 1 b) 0).size + (tr (descend ts 1 b) 1).size ≤ n := by
            rw [e0, e1]; have := size_kid_lt (ds := es) b; rw [h1] at hn; omega
          have hI : IsIdeal (tr (descend ts 1 b) 0) (tr (descend ts 1 b) 1)
              (fun x => B (x.1, b :: x.2)) := by
            rw [e0, e1]
            refine ⟨fun x hx => ?_, fun p q p' hx hp' hpre => ?_, fun p q q' hx hq' hpre => ?_⟩
            · obtain ⟨h1', h2'⟩ := hB.sub _ hx
              rw [h1] at h2'
              exact ⟨h1', vpath_kid.mpr h2'⟩
            · exact hB.upS _ _ _ hx hp' hpre
            · refine hB.downT _ _ _ hx ?_ (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
              rw [h1]; exact vpath_kid.mp hq'
          obtain ⟨c, hc1, hc2⟩ := ih _ hsz (h2_descend h2 1 b) _ hI
          exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
        · exact ⟨.leaf, fun h => absurd h hb⟩
      let f := fun b => Classical.choose (hex b)
      have hf := fun b => Classical.choose_spec (hex b)
      have hcs : ∀ b c, ((List.range es.length).map f)[b]? = some c →
          b < es.length ∧ c = f b := fun b c h => getElem?_range_map h
      refine ⟨.node 1 ((List.range es.length).map f), .node h1 (by simp) ?_, ?_⟩
      · intro b c hc
        obtain ⟨hb, rfl⟩ := hcs b c hc
        exact (hf b hb).1
      · rintro ⟨p, q⟩
        cases q with
        | nil =>
          rw [brt_node1_nil h1]
          exact ⟨hrow p, fun h => (hB.sub _ h).1⟩
        | cons b q =>
          by_cases hb : b < es.length
          · rw [brt_node1_at h1 (getElem?_range_map_of f hb)]
            exact (hf b hb).2 (p, q)
          · constructor
            · intro h
              exact absurd h (brt_node1_none (by
                rw [List.getElem?_eq_none_iff]; simp; omega))
            · intro h
              have := (hB.sub _ h).2
              rw [h1] at this
              cases this with
              | cons hd _ => exact absurd (lt_of_getElem? hd) hb
    -- Case B: a white root (copy of the root of `S`).
    have caseB : ∀ ds, tr ts 0 = .node ds → ¬ B ([], []) →
        ∃ R, IsSh ts R ∧ ∀ x, BRt ts R x ↔ B x := by
      intro ds h0 hnot
      have hex : ∀ a, ∃ c : Sh, a < ds.length →
          IsSh (descend ts 0 a) c ∧ ∀ x, BRt (descend ts 0 a) c x ↔ B (a :: x.1, x.2) := by
        intro a
        by_cases ha : a < ds.length
        · have e1 : tr (descend ts 0 a) 1 = tr ts 1 := tr_descend_ne (by omega)
          have e0 : tr (descend ts 0 a) 0 = (PT.node ds).kid a := by rw [tr_descend_self, h0]
          have hsz : (tr (descend ts 0 a) 0).size + (tr (descend ts 0 a) 1).size ≤ n := by
            rw [e0, e1]; have := size_kid_lt (ds := ds) a; rw [h0] at hn; omega
          have hI : IsIdeal (tr (descend ts 0 a) 0) (tr (descend ts 0 a) 1)
              (fun x => B (a :: x.1, x.2)) := by
            rw [e0, e1]
            refine ⟨fun x hx => ?_, fun p q p' hx hp' hpre => ?_, fun p q q' hx hq' hpre => ?_⟩
            · obtain ⟨h1', h2'⟩ := hB.sub _ hx
              rw [h0] at h1'
              exact ⟨vpath_kid.mpr h1', h2'⟩
            · refine hB.upS _ _ _ hx ?_ (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
              rw [h0]; exact vpath_kid.mp hp'
            · exact hB.downT _ _ _ hx hq' hpre
          obtain ⟨c, hc1, hc2⟩ := ih _ hsz (h2_descend h2 0 a) _ hI
          exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
        · exact ⟨.leaf, fun h => absurd h ha⟩
      let f := fun a => Classical.choose (hex a)
      have hf := fun a => Classical.choose_spec (hex a)
      have hcs : ∀ a c, ((List.range ds.length).map f)[a]? = some c →
          a < ds.length ∧ c = f a := fun a c h => getElem?_range_map h
      refine ⟨.node 0 ((List.range ds.length).map f), .node h0 (by simp) ?_, ?_⟩
      · intro a c hc
        obtain ⟨ha, rfl⟩ := hcs a c hc
        exact (hf a ha).1
      · rintro ⟨p, q⟩
        cases p with
        | nil =>
          refine ⟨fun h => absurd h brt_node0_nil, fun h => ?_⟩
          exact absurd (hB.downT _ _ _ h (vpath_nil (hB.sub _ h).2) List.nil_prefix) hnot
        | cons a p =>
          by_cases ha : a < ds.length
          · rw [brt_node0_at h0 (getElem?_range_map_of f ha)]
            exact (hf a ha).2 (p, q)
          · constructor
            · intro h
              exact absurd h (brt_node0_none (by
                rw [List.getElem?_eq_none_iff]; simp; omega))
            · intro h
              have := (hB.sub _ h).1
              rw [h0] at this
              cases this with
              | cons hd _ => exact absurd (lt_of_getElem? hd) ha
    cases e0 : tr ts 0 with
    | leaf =>
      cases e1 : tr ts 1 with
      | leaf =>
        refine ⟨.leaf, .leaf ?_, fun x => ⟨fun h => absurd h not_brt_leaf, fun h => ?_⟩⟩
        · intro l
          rcases Nat.lt_or_ge l 2 with hl | hl
          · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> assumption
          · exact h2 l hl
        · have := (hB.sub x h).1; rw [e0] at this; exact absurd this not_vpath_leaf
      | node es =>
        exact caseA es e1 (fun p hp => by rw [e0] at hp; exact absurd hp not_vpath_leaf)
    | node ds =>
      by_cases hr : B ([], [])
      · have := (hB.sub _ hr).2
        cases e1 : tr ts 1 with
        | leaf => rw [e1] at this; exact absurd this not_vpath_leaf
        | node es => exact caseA es e1 (fun p hp => hB.upS _ _ _ hr hp List.nil_prefix)
      · exact caseB ds e0 hr

/-! ### Thm. reticulo for two trees -/

/-- **Thm. reticulo (dendroidal half).** For any two trees `S`, `T` with leaves
(stumps allowed), `R ↦ B_R` is a bijection from the 2-fold shuffles of `S` and
`T` onto the order ideals of `V(S)^op × V(T)`. -/
theorem reticulo (S T : PT) :
    (∀ R, IsSh [S, T] R → IsIdeal S T (BR S T R)) ∧
    (∀ R R', IsSh [S, T] R → IsSh [S, T] R' → (∀ x, BR S T R x ↔ BR S T R' x) → R = R') ∧
    (∀ B, IsIdeal S T B → ∃ R, IsSh [S, T] R ∧ ∀ x, BR S T R x ↔ B x) :=
  ⟨fun _ h => brt_isIdeal h (h2_pair S T),
   fun _ R' h h' hx => brt_injective h (h2_pair S T) R' h' hx,
   fun B hB => brt_surj _ [S, T] (Nat.le_refl _) (h2_pair S T) B hB⟩

/-- The root of `R` is black (a copy of `r_T`) iff `(r_S, r_T) ∈ B_R`. -/
theorem root_black_iff {S T : PT} {ds es : List PT} {i : Nat} {cs : List Sh}
    (hS : S = .node ds) (hT : T = .node es) (h : IsSh [S, T] (.node i cs)) :
    i = 1 ↔ BR S T (.node i cs) ([], []) := by
  obtain ⟨_, hi, _, _⟩ := h.node_inv
  rcases lt_two_of_node (h2_pair S T) hi with rfl | rfl
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h brt_node0_root⟩
  · exact ⟨fun _ => brt_node1_root (by rw [tr_pair0, hS]) (by rw [tr_pair1, hT]), fun _ => rfl⟩

/-! ### `B_R` and the branch inversions `Inv(R)` for `k = 2` -/

/-- A vertex on a branch: a proper prefix of a leaf path is a vertex path. -/
theorem vpath_of_leafPath {t : PT} {p r : List Nat} (h : LeafPath t (p ++ r)) (hr : r ≠ []) :
    VPath t p := by
  induction p generalizing t with
  | nil =>
    cases h with
    | leaf => exact absurd rfl hr
    | node _ _ => exact .root
  | cons a p ih =>
    cases h with
    | node hd hq => exact .cons hd (ih hq)

/-- Every vertex of a stump-free tree lies on a branch. -/
theorem leafPath_of_vpath {t : PT} {p : List Nat} (h : VPath t p) (hsf : t.SF) :
    ∃ r, r ≠ [] ∧ LeafPath t (p ++ r) := by
  induction h with
  | @root ds =>
    cases hsf with
    | node hne hds =>
      obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨r, hr⟩ := exists_leafPath (hds d (List.mem_cons_self ..))
      exact ⟨0 :: r, by simp, .node (by simp) hr⟩
  | @cons ds a d p hd _ ih =>
    cases hsf with
    | node _ hds =>
      obtain ⟨r, hr, hl⟩ := ih (hds d (List.mem_of_getElem? hd))
      exact ⟨r, hr, .node hd hl⟩

theorem inChain_vpath {ts : List PT} {lam : Br} {u : Letter} (hb : IsBranch ts lam)
    (h : InChain lam u) : VPath (tr ts u.1) u.2 := by
  obtain ⟨r, hr, he⟩ := h
  have := hb u.1
  rw [he] at this
  exact vpath_of_leafPath this hr

/-- A branch through two given vertices of `S` and `T`. -/
theorem exists_branch_through {ts : List PT} (hsf : SFL ts) {p q : List Nat}
    (hp : VPath (tr ts 0) p) (hq : VPath (tr ts 1) q) :
    ∃ lam, IsBranch ts lam ∧ InChain lam (0, p) ∧ InChain lam (1, q) := by
  obtain ⟨lam, hlam⟩ := exists_branch hsf
  obtain ⟨r, hr, hrl⟩ := leafPath_of_vpath hp (hsf 0)
  obtain ⟨r', hr', hrl'⟩ := leafPath_of_vpath hq (hsf 1)
  refine ⟨upd (upd lam 0 (p ++ r)) 1 (q ++ r'), fun l => ?_, ⟨r, hr, ?_⟩, ⟨r', hr', ?_⟩⟩
  · by_cases e1 : l = 1
    · subst e1; rw [upd_same]; exact hrl'
    · rw [upd_ne _ _ e1]
      by_cases e0 : l = 0
      · subst e0; rw [upd_same]; exact hrl
      · rw [upd_ne _ _ e0]; exact hlam l
  · show upd (upd lam 0 (p ++ r)) 1 (q ++ r') 0 = p ++ r
    rw [upd_ne _ _ (by omega), upd_same]
  · show upd (upd lam 0 (p ++ r)) 1 (q ++ r') 1 = q ++ r'
    rw [upd_same]

/-- An inversion `(λ, v, w)` (`v ∈ S`, `w ∈ T`) yields a copy of `w` below `v`. -/
theorem copy_of_inv {ts : List PT} {R : Sh} (h : IsSh ts R) : H2 ts →
    ∀ g, Inv ts R g → g.2.1.1 = 0 → g.2.2.1 = 1 → ∃ e, e <+: g.2.1.2 ∧ Copy R 1 e g.2.2.2 := by
  induction h with
  | leaf => intro _ g hg; exact absurd hg not_inv_leaf
  | @node ts i ds cs hi hlen hch ih =>
    intro h2 g hg hu hu'
    rcases inv_node_iff.mp hg with hr | ⟨a, c, g', hc, rfl, hg'⟩
    · obtain ⟨h1, _⟩ := hr
      rw [h1] at hu' ⊢
      simp only at hu'
      subst hu'
      exact ⟨[], List.nil_prefix, .here⟩
    · obtain ⟨lam, ⟨u1, u2⟩, ⟨w1, w2⟩⟩ := g'
      simp only [liftT, liftL] at hu hu' ⊢
      rcases lt_two_of_node h2 hi with rfl | rfl
      · by_cases e1 : u1 = 0
        · subst e1
          have e2 : w1 ≠ 0 := by intro e; simp [e] at hu'
          simp only [e2, ite_false, ite_true] at hu' ⊢
          subst hu'
          obtain ⟨e, he, hce⟩ := ih a c hc (h2_descend h2 0 a) _ hg' rfl rfl
          exact ⟨a :: e, List.cons_prefix_cons.mpr ⟨rfl, he⟩, .up0 hc hce⟩
        · simp [e1] at hu
      · by_cases e1 : w1 = 1
        · subst e1
          have e2 : u1 ≠ 1 := by intro e; simp [e] at hu
          simp only [e2, ite_false, ite_true] at hu ⊢
          subst hu
          obtain ⟨e, he, hce⟩ := ih a c hc (h2_descend h2 1 a) _ hg' rfl rfl
          exact ⟨e, he, .up1 hc hce⟩
        · simp [e1] at hu'

/-- Conversely, a copy of `w` below `v` gives the inversion `(λ, v, w)` on
every branch `λ` through `v` and `w`. -/
theorem inv_of_copy {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ lam p q e, IsBranch ts lam → InChain lam (0, p) → InChain lam (1, q) →
      e <+: p → Copy R 1 e q → Inv ts R (lam, (0, p), (1, q)) := by
  induction h with
  | leaf => intro _ _ _ _ _ _ _ _ hc; exact absurd hc not_copy_leaf
  | @node ts i ds cs hi hlen hch ih =>
    intro lam p q e hb hp hq he hce
    cases hce with
    | here => exact .root ⟨rfl, hb, by show 0 < 1; omega, hp⟩
    | @up0 _ a c _ e' _ hc hce =>
      obtain ⟨p', rfl, hpre⟩ : ∃ p', p = a :: p' ∧ e' <+: p' := by
        cases p with
        | nil => exact absurd he (by simp)
        | cons a' p' =>
          rw [List.cons_prefix_cons] at he
          exact ⟨p', by rw [he.1], he.2⟩
      obtain ⟨r, hr, hlr⟩ := hp
      simp only at hlr
      obtain ⟨b, p0, hb0, _, hbr⟩ := branch_descend hb hi
      rw [hlr] at hb0
      simp only [List.cons_append, List.cons.injEq] at hb0
      obtain ⟨hba, hp0⟩ := hb0
      subst hba
      have hinv := ih _ c hc (upd lam 0 p0) p' q e' hbr
        ⟨r, hr, by simp only [upd_same]; exact hp0.symm⟩
        (by obtain ⟨r', hr', h'⟩ := hq; exact ⟨r', hr', by rw [upd_ne _ _ (by omega)]; exact h'⟩)
        hpre hce
      have := Inv.lift hc hinv
      have e : liftT 0 a (upd lam 0 p0, (0, p'), (1, q)) = (lam, (0, a :: p'), (1, q)) := by
        simp only [liftT, upd_same, upd_upd, liftL, ite_true]
        rw [upd_eq_self (by rw [hlr, ← hp0]; rfl)]
        simp
      rwa [e] at this
    | @up1 _ b c _ _ q' hc hce =>
      obtain ⟨r, hr, hlr⟩ := hq
      simp only at hlr
      obtain ⟨b', q0, hb0, _, hbr⟩ := branch_descend hb hi
      rw [hlr] at hb0
      simp only [List.cons_append, List.cons.injEq] at hb0
      obtain ⟨hba, hq0⟩ := hb0
      subst hba
      have hinv := ih _ c hc (upd lam 1 q0) p q' e hbr
        (by obtain ⟨r', hr', h'⟩ := hp; exact ⟨r', hr', by rw [upd_ne _ _ (by omega)]; exact h'⟩)
        ⟨r, hr, by simp only [upd_same]; exact hq0.symm⟩
        he hce
      have := Inv.lift hc hinv
      have e : liftT 1 b (upd lam 1 q0, (0, p), (1, q')) = (lam, (0, p), (1, b :: q')) := by
        simp only [liftT, upd_same, upd_upd, liftL, ite_true]
        rw [upd_eq_self (by rw [hlr, ← hq0]; rfl)]
        simp
      rwa [e] at this

/-- For `k = 2`: `(v, w) ∈ B_R` iff `(λ, v, w) ∈ Inv(R)` for one (equivalently,
every) branch `λ` through `v` and `w`; every inversion has this form. -/
theorem br_iff_inv {S T : PT} {R : Sh} (h : IsSh [S, T] R) (lam : Br) (p q : List Nat)
    (hb : IsBranch [S, T] lam) (hp : InChain lam (0, p)) (hq : InChain lam (1, q)) :
    Inv [S, T] R (lam, (0, p), (1, q)) ↔ BR S T R (p, q) := by
  constructor
  · intro hi
    obtain ⟨e, he, hc⟩ := copy_of_inv h (h2_pair S T) _ hi rfl rfl
    exact ⟨inChain_vpath hb hp, inChain_vpath hb hq, e, he, hc⟩
  · rintro ⟨_, _, e, he, hc⟩
    exact inv_of_copy h lam p q e hb hp hq he hc

theorem inv_shape {S T : PT} {R : Sh} (h : IsSh [S, T] R) {g : Tri} (hg : Inv [S, T] R g) :
    ∃ p q, g = (g.1, (0, p), (1, q)) ∧ IsBranch [S, T] g.1 ∧
      InChain g.1 (0, p) ∧ InChain g.1 (1, q) := by
  obtain ⟨hb, hlt, hu, hu'⟩ := inv_gall h g hg
  obtain ⟨lam, ⟨u1, u2⟩, ⟨w1, w2⟩⟩ := g
  have hw := inChain_ne_leaf hb hu'
  simp only at hlt hw hb hu hu' ⊢
  have : w1 < 2 := by
    by_cases e : 2 ≤ w1
    · exact absurd (h2_pair S T w1 e) hw
    · omega
  obtain ⟨rfl, rfl⟩ : u1 = 0 ∧ w1 = 1 := by omega
  exact ⟨u2, w2, rfl, hb, hu, hu'⟩

theorem br_iff_exists_inv {S T : PT} (hS : S.SF) (hT : T.SF) {R : Sh} (h : IsSh [S, T] R)
    (p q : List Nat) : BR S T R (p, q) ↔ ∃ lam, Inv [S, T] R (lam, (0, p), (1, q)) := by
  have hsf : SFL [S, T] := by
    intro l
    rcases Nat.lt_or_ge l 2 with hl | hl
    · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · exact hS
      · exact hT
    · rw [h2_pair S T l hl]; exact .leaf
  constructor
  · intro hbr
    obtain ⟨lam, hb, hp, hq⟩ := exists_branch_through hsf hbr.1 hbr.2.1
    exact ⟨lam, (br_iff_inv h lam p q hb hp hq).mpr hbr⟩
  · rintro ⟨lam, hi⟩
    obtain ⟨p', q', he, hb, hp, hq⟩ := inv_shape h hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, ⟨-, rfl⟩, ⟨-, rfl⟩⟩ := he
    exact (br_iff_inv h lam p q hb hp hq).mp hi

theorem sfl_pair {S T : PT} (hS : S.SF) (hT : T.SF) : SFL [S, T] := by
  intro l
  rcases Nat.lt_or_ge l 2 with hl | hl
  · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact hS
    · exact hT
  · rw [h2_pair S T l hl]; exact .leaf

theorem inv_sub_iff_br_sub {S T : PT} (hS : S.SF) (hT : T.SF) {R R' : Sh}
    (h : IsSh [S, T] R) (h' : IsSh [S, T] R') :
    (∀ g, Inv [S, T] R g → Inv [S, T] R' g) ↔ (∀ x, BR S T R x → BR S T R' x) := by
  constructor
  · rintro hsub ⟨p, q⟩ hx
    obtain ⟨lam, hi⟩ := (br_iff_exists_inv hS hT h p q).mp hx
    exact (br_iff_exists_inv hS hT h' p q).mpr ⟨lam, hsub _ hi⟩
  · intro hsub g hg
    obtain ⟨p, q, he, hb, hp, hq⟩ := inv_shape h hg
    rw [he] at hg ⊢
    exact (br_iff_inv h' _ p q hb hp hq).mpr (hsub _ ((br_iff_inv h _ p q hb hp hq).mp hg))

/-! ### Cor. reticulo: the exchange order, covers -/

/-- An exchange adds at most one pair to `B` (computed on the root exchange,
lifted through `cong`). No stump-freeness is needed here. -/
theorem step_br_upper {R R' : Sh} (hs : Step R R') : ∀ ts, IsSh ts R → H2 ts →
    ∃ x, ∀ y, BRt ts R' y → BRt ts R y ∨ y = x := by
  induction hs with
  | root i j m n G hij hm =>
    intro ts hR h2
    obtain ⟨di, dj, hi, hm', hj, hn⟩ := isSh_lower hR hm (Nat.ne_of_lt hij)
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      rcases lt_two_of_node h2 hi with h | h <;> rcases lt_two_of_node h2 hj with h' | h' <;> omega
    refine ⟨([], []), ?_⟩
    rintro ⟨p, q⟩ hy
    simp only [upperSh] at hy
    simp only [lowerSh]
    cases q with
    | nil =>
      have hp := (brt_node1_nil hj).mp hy
      cases p with
      | nil => exact .inr rfl
      | cons a p =>
        left
        rw [hi] at hp
        obtain ⟨d, hd, hpd⟩ : ∃ d, di[a]? = some d ∧ VPath d p := by
          cases hp with | cons hd hpd => exact ⟨_, hd, hpd⟩
        have ha : a < m := by rw [hm']; exact lt_of_getElem? hd
        rw [brt_node0_at hi (getElem?_range_map_of _ ha),
          brt_node1_nil (by rw [tr_descend_ne (show (1 : Nat) ≠ 0 by omega)]; exact hj),
          tr_descend_self, hi, vpath_kid]
        exact .cons hd hpd
    | cons b q =>
      left
      by_cases hb : b < n
      · rw [brt_node1_at hj (getElem?_range_map_of _ hb)] at hy
        have hi' : tr (descend ts 1 b) 0 = .node di := by
          rw [tr_descend_ne (show (0 : Nat) ≠ 1 by omega)]; exact hi
        cases p with
        | nil => exact absurd hy brt_node0_nil
        | cons a p =>
          by_cases ha : a < m
          · rw [brt_node0_at hi' (getElem?_range_map_of _ ha)] at hy
            rw [brt_node0_at hi (getElem?_range_map_of _ ha),
              brt_node1_at (by rw [tr_descend_ne (show (1 : Nat) ≠ 0 by omega)]; exact hj)
                (getElem?_range_map_of _ hb),
              descend_comm a b (show (0 : Nat) ≠ 1 by omega)]
            exact hy
          · exact absurd hy (brt_node0_none (by rw [List.getElem?_eq_none_iff]; simp; omega))
      · exact absurd hy (brt_node1_none (by rw [List.getElem?_eq_none_iff]; simp; omega))
  | cong i b cs c c' hc hst ih =>
    intro ts hR h2
    obtain ⟨ds, hi, _, hch⟩ := hR.node_inv
    rcases lt_two_of_node h2 hi with rfl | rfl
    · obtain ⟨x₀, hx₀⟩ := ih (descend ts 0 b) (hch b c hc) (h2_descend h2 0 b)
      refine ⟨(b :: x₀.1, x₀.2), ?_⟩
      rintro ⟨p, q⟩ hy
      cases p with
      | nil => exact absurd hy brt_node0_nil
      | cons a p =>
        by_cases e : a = b
        · subst e
          rw [brt_node0_at hi (getElem?_set_of hc)] at hy
          rcases hx₀ _ hy with h | h
          · exact .inl ((brt_node0_at hi hc).mpr h)
          · exact .inr (by rw [← h])
        · have hcs : (cs.set b c')[a]? = cs[a]? := List.getElem?_set_ne (Ne.symm e)
          cases hd : cs[a]? with
          | none => rw [hd] at hcs; exact absurd hy (brt_node0_none hcs)
          | some d =>
            rw [hd] at hcs
            rw [brt_node0_at hi hcs] at hy
            exact .inl ((brt_node0_at hi hd).mpr hy)
    · obtain ⟨x₀, hx₀⟩ := ih (descend ts 1 b) (hch b c hc) (h2_descend h2 1 b)
      refine ⟨(x₀.1, b :: x₀.2), ?_⟩
      rintro ⟨p, q⟩ hy
      cases q with
      | nil => exact .inl ((brt_node1_nil hi).mpr ((brt_node1_nil hi).mp hy))
      | cons a q =>
        by_cases e : a = b
        · subst e
          rw [brt_node1_at hi (getElem?_set_of hc)] at hy
          rcases hx₀ _ hy with h | h
          · exact .inl ((brt_node1_at hi hc).mpr h)
          · exact .inr (by rw [← h])
        · have hcs : (cs.set b c')[a]? = cs[a]? := List.getElem?_set_ne (Ne.symm e)
          cases hd : cs[a]? with
          | none => rw [hd] at hcs; exact absurd hy (brt_node1_none hcs)
          | some d =>
            rw [hd] at hcs
            rw [brt_node1_at hi hcs] at hy
            exact .inl ((brt_node1_at hi hd).mpr hy)

section order
variable {S T : PT}

theorem sf_pair (hS : S.SF) (hT : T.SF) : ∀ t ∈ [S, T], t.SF := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> assumption

/-- Cor. reticulo (i): the exchange order (reflexive-transitive closure of the
ascending exchanges) is inclusion of the sets `B_R`. -/
theorem exLe_iff_br_subset (hS : S.SF) (hT : T.SF) (a b : ShOf [S, T]) :
    exLe [S, T] a b ↔ ∀ x, BR S T a.1 x → BR S T b.1 x :=
  (exLe_iff_inv_subset [S, T] (sf_pair hS hT) a b).trans (inv_sub_iff_br_sub hS hT a.2 b.2)

theorem br_ext (a b : ShOf [S, T]) (h : ∀ x, BR S T a.1 x ↔ BR S T b.1 x) : a = b :=
  Subtype.ext (brt_injective a.2 (h2_pair S T) b.1 b.2 h)

/-- Covers of the exchange order. -/
def IsCover (ts : List PT) (a b : ShOf ts) : Prop :=
  exLe ts a b ∧ a ≠ b ∧ ∀ c, exLe ts a c → exLe ts c b → c = a ∨ c = b

/-- Cor. reticulo (ii), first half (any number of stump-free trees): the
covers are exactly the single ascending exchanges. -/
theorem isCover_iff_step (ts : List PT) (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    IsCover ts a b ↔ Step a.1 b.1 := by
  constructor
  · rintro ⟨hab, hne, hmid⟩
    rcases Le.head_cases hab with e | ⟨d, hd, hdb⟩
    · exact absurd e hne
    · rcases hmid d (.tail (.refl a) hd) hdb with rfl | rfl
      · exact absurd rfl (step_isCover ts hsf _ _ hd).2.1
      · exact hd
  · intro hs
    exact step_isCover ts hsf a b hs

/-- Cor. reticulo (ii), second half: an exchange adds exactly one pair to `B_R`. -/
theorem step_br_add (hS : S.SF) (hT : T.SF) (a b : ShOf [S, T]) (hs : Step a.1 b.1) :
    ∃ x, ¬ BR S T a.1 x ∧ ∀ y, BR S T b.1 y ↔ BR S T a.1 y ∨ y = x := by
  have hsub := (exLe_iff_br_subset hS hT a b).mp (.tail (.refl a) hs)
  have hne := (step_isCover [S, T] (sf_pair hS hT) a b hs).2.1
  obtain ⟨x, hx⟩ := step_br_upper hs [S, T] a.2 (h2_pair S T)
  have hnew : ∃ x₁, BR S T b.1 x₁ ∧ ¬ BR S T a.1 x₁ := by
    refine Classical.byContradiction fun hn => hne (br_ext a b fun y => ⟨hsub y, fun hy => ?_⟩)
    exact Classical.byContradiction fun hy' => hn ⟨y, hy, hy'⟩
  obtain ⟨x₁, hb₁, ha₁⟩ := hnew
  have e : x₁ = x := by
    rcases hx x₁ hb₁ with h | h
    · exact absurd h ha₁
    · exact h
  subst e
  refine ⟨x₁, ha₁, fun y => ⟨hx y, ?_⟩⟩
  rintro (h | rfl)
  · exact hsub y h
  · exact hb₁

/-- Cor. reticulo (ii): `R'` covers `R` iff `B_{R'} = B_R ⊔ {(v, w)}`. -/
theorem isCover_iff_add_one (hS : S.SF) (hT : T.SF) (a b : ShOf [S, T]) :
    IsCover [S, T] a b ↔ ∃ x, ¬ BR S T a.1 x ∧ ∀ y, BR S T b.1 y ↔ BR S T a.1 y ∨ y = x := by
  constructor
  · intro h
    exact step_br_add hS hT a b ((isCover_iff_step [S, T] (sf_pair hS hT) a b).mp h)
  · rintro ⟨x, hx, hiff⟩
    refine ⟨(exLe_iff_br_subset hS hT a b).mpr fun y hy => (hiff y).mpr (.inl hy), ?_, ?_⟩
    · rintro rfl; exact hx ((hiff x).mpr (.inr rfl))
    · intro c hac hcb
      have h1 := (exLe_iff_br_subset hS hT a c).mp hac
      have h2 := (exLe_iff_br_subset hS hT c b).mp hcb
      by_cases hc : BR S T c.1 x
      · right
        refine br_ext c b fun y => ⟨h2 y, fun hy => ?_⟩
        rcases (hiff y).mp hy with h | rfl
        · exact h1 y h
        · exact hc
      · left
        refine br_ext c a fun y => ⟨fun hy => ?_, h1 y⟩
        rcases (hiff y).mp (h2 y hy) with h | rfl
        · exact h
        · exact absurd hy hc

end order

/-! ### Pruning leaves: vertices of `PT` vs the root-path encoding of `ShuffleLattice` -/

/-- Pruning the leaves of a list of trees (`η` children disappear). -/
def prnL : List PT → List _root_.Tree
  | [] => []
  | .leaf :: ds => prnL ds
  | .node es :: ds => .node (prnL es) :: prnL ds

/-- The vertex poset of a tree with leaves, as a `ShuffleLattice.Tree`
(only meaningful for `t ≠ η`). -/
def prn : PT → _root_.Tree
  | .leaf => .node []
  | .node ds => .node (prnL ds)

/-- Index of the input `a` among the non-trivial inputs. -/
def pidx : List PT → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | .leaf :: ds, a + 1 => pidx ds a
  | .node _ :: ds, a + 1 => pidx ds a + 1

/-- A vertex path of `t` as a vertex path of `prn t`. -/
def vmap : PT → List Nat → List Nat
  | .node ds, a :: p => pidx ds a :: vmap (ds.getD a .leaf) p
  | _, _ => []

theorem prnL_get : ∀ (ds : List PT) (a : Nat) (es : List PT), ds[a]? = some (.node es) →
    (prnL ds)[pidx ds a]? = some (prn (.node es)) := by
  intro ds
  induction ds with
  | nil => intro a es h; simp at h
  | cons d ds ih =>
    intro a es h
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp [prnL, pidx, prn]
    | succ a =>
      simp only [List.getElem?_cons_succ] at h
      cases d with
      | leaf => simp only [prnL, pidx]; exact ih a es h
      | node e => simp only [prnL, pidx, List.getElem?_cons_succ]; exact ih a es h

theorem prnL_get_inv : ∀ (ds : List PT) (k : Nat) (t : _root_.Tree),
    (prnL ds)[k]? = some t →
    ∃ a es, ds[a]? = some (.node es) ∧ pidx ds a = k ∧ t = prn (.node es) := by
  intro ds
  induction ds with
  | nil => intro k t h; simp [prnL] at h
  | cons d ds ih =>
    intro k t h
    cases d with
    | leaf =>
      simp only [prnL] at h
      obtain ⟨a, es, h1, h2, h3⟩ := ih k t h
      exact ⟨a + 1, es, by simpa using h1, by simp [pidx, h2], h3⟩
    | node e =>
      cases k with
      | zero =>
        simp only [prnL, List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨0, e, rfl, by simp [pidx], by rw [← h]; rfl⟩
      | succ k =>
        simp only [prnL, List.getElem?_cons_succ] at h
        obtain ⟨a, es, h1, h2, h3⟩ := ih k t h
        exact ⟨a + 1, es, by simpa using h1, by simp [pidx, h2], h3⟩

theorem pidx_inj : ∀ (ds : List PT) (a a' : Nat) (e e' : List PT),
    ds[a]? = some (.node e) → ds[a']? = some (.node e') → pidx ds a = pidx ds a' → a = a' := by
  intro ds
  induction ds with
  | nil => intro a a' e e' h; simp at h
  | cons d ds ih =>
    intro a a' e e' h h' hp
    cases a with
    | zero =>
      cases a' with
      | zero => rfl
      | succ a' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h; simp [pidx] at hp
    | succ a =>
      cases a' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
        subst h'; simp [pidx] at hp
      | succ a' =>
        simp only [List.getElem?_cons_succ] at h h'
        cases d with
        | leaf => simp only [pidx] at hp; rw [ih a a' e e' h h' hp]
        | node _ => simp only [pidx, Nat.add_right_cancel_iff] at hp; rw [ih a a' e e' h h' hp]

theorem mem_withIdx : ∀ (Vs : List (List (List Nat))) (i : Nat) (x : List Nat),
    x ∈ _root_.Tree.withIdx i Vs ↔ ∃ j V w, x = (i + j) :: w ∧ Vs[j]? = some V ∧ w ∈ V := by
  intro Vs
  induction Vs with
  | nil => intro i x; simp [_root_.Tree.withIdx]
  | cons V Vs ih =>
    intro i x
    simp only [_root_.Tree.withIdx, List.mem_append, List.mem_map, ih (i + 1)]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨j, V', w, rfl, hj, hw⟩)
      · exact ⟨0, V, w, rfl, rfl, hw⟩
      · exact ⟨j + 1, V', w, by rw [Nat.add_assoc, Nat.add_comm 1 j], by simpa using hj, hw⟩
    · rintro ⟨j, V', w, rfl, hj, hw⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj; exact .inl ⟨w, hw, rfl⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact .inr ⟨j, V', w, by rw [Nat.add_assoc, Nat.add_comm 1 j], hj, hw⟩

theorem mem_vertices {cs : List _root_.Tree} {x : List Nat} :
    x ∈ _root_.Tree.vertices (.node cs) ↔
      x = [] ∨ ∃ k c w, x = k :: w ∧ cs[k]? = some c ∧ w ∈ _root_.Tree.vertices c := by
  rw [_root_.Tree.vertices, List.mem_cons, mem_withIdx]
  constructor
  · rintro (h | ⟨j, V, w, rfl, hj, hw⟩)
    · exact .inl h
    · rw [List.getElem?_map] at hj
      cases hc : cs[j]? with
      | none => rw [hc] at hj; cases hj
      | some c =>
        rw [hc] at hj; cases hj
        exact .inr ⟨j, c, w, by simp, hc, hw⟩
  · rintro (h | ⟨k, c, w, rfl, hc, hw⟩)
    · exact .inl h
    · exact .inr ⟨k, _, w, by simp, by rw [List.getElem?_map, hc]; rfl, hw⟩

theorem ne_leaf_of_vpath {t : PT} {p : List Nat} (h : VPath t p) : t ≠ .leaf := by
  cases h <;> intro e <;> cases e

theorem vmap_mem {t : PT} {p : List Nat} (h : VPath t p) :
    vmap t p ∈ _root_.Tree.vertices (prn t) := by
  induction h with
  | root => simp only [vmap, prn]; exact mem_vertices.mpr (.inl rfl)
  | @cons ds a d p hd hp ih =>
    cases d with
    | leaf => exact absurd rfl (ne_leaf_of_vpath hp)
    | node es =>
      simp only [vmap, prn]
      rw [List.getD_eq_getElem?_getD, hd, Option.getD_some]
      exact mem_vertices.mpr (.inr ⟨_, _, _, rfl, prnL_get ds a es hd, ih⟩)

theorem vmap_surj : ∀ (x : List Nat) (t : PT), t ≠ .leaf →
    x ∈ _root_.Tree.vertices (prn t) → ∃ p, VPath t p ∧ vmap t p = x := by
  intro x
  induction x with
  | nil =>
    intro t ht _
    cases t with
    | leaf => exact absurd rfl ht
    | node ds => exact ⟨[], .root, by simp [vmap]⟩
  | cons k w ih =>
    intro t ht hx
    cases t with
    | leaf => exact absurd rfl ht
    | node ds =>
      rcases mem_vertices.mp hx with h | ⟨k', c, w', he, hc, hw⟩
      · cases h
      · simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨a, es, hd, hk, rfl⟩ := prnL_get_inv ds k c hc
        obtain ⟨p, hp, hpe⟩ := ih (.node es) (by intro e; cases e) hw
        refine ⟨a :: p, .cons hd hp, ?_⟩
        simp only [vmap]
        rw [List.getD_eq_getElem?_getD, hd, Option.getD_some, hk, hpe]

theorem vmap_prefix {t : PT} {p : List Nat} (h : VPath t p) :
    ∀ p', VPath t p' → (vmap t p <+: vmap t p' ↔ p <+: p') := by
  induction h with
  | root => intro p' _; simp only [vmap]; exact ⟨fun _ => List.nil_prefix, fun _ => List.nil_prefix⟩
  | @cons ds a d p hd hp ih =>
    intro p' hp'
    cases hp' with
    | root =>
      simp [vmap]
    | @cons _ a' d' p'' hd' hp'' =>
      simp only [vmap, List.cons_prefix_cons]
      rw [List.getD_eq_getElem?_getD, hd, Option.getD_some,
        List.getD_eq_getElem?_getD, hd', Option.getD_some]
      cases d with
      | leaf => exact absurd rfl (ne_leaf_of_vpath hp)
      | node e =>
        cases d' with
        | leaf => exact absurd rfl (ne_leaf_of_vpath hp'')
        | node e' =>
          constructor
          · rintro ⟨h1, h2⟩
            obtain rfl := pidx_inj ds a a' e e' hd hd' h1
            rw [hd] at hd'; cases hd'
            exact ⟨rfl, (ih p'' hp'').mp h2⟩
          · rintro ⟨rfl, h2⟩
            rw [hd] at hd'; cases hd'
            exact ⟨rfl, (ih p'' hp'').mpr h2⟩

theorem vmap_inj {t : PT} {p p' : List Nat} (h : VPath t p) (h' : VPath t p')
    (he : vmap t p = vmap t p') : p = p' := by
  have h1 := (vmap_prefix h p' h').mp (he ▸ List.prefix_refl _)
  have h2 := (vmap_prefix h' p h).mp (he ▸ List.prefix_refl _)
  exact h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

/-! ### Ideals of `V(S)^op × V(T)` vs `ShuffleLattice.Admissible` (complements) -/

/-- From a `ShuffleLattice` admissible set (down in `S`, up in `T`) to its
complement, read on the vertices of the trees with leaves. -/
def toB (S T : PT) (A : _root_.Tree.Shuffle) : Pair → Prop :=
  fun x => VPath S x.1 ∧ VPath T x.2 ∧ (vmap S x.1, vmap T x.2) ∉ A

def pairsOf (VS VT : List (List Nat)) : List (List Nat × List Nat) :=
  VS.flatMap fun s => VT.map fun t => (s, t)

/-- From an ideal of `V(S)^op × V(T)` to the complementary `ShuffleLattice` set. -/
noncomputable def toA (S T : PT) (B : Pair → Prop) : _root_.Tree.Shuffle :=
  (pairsOf (_root_.Tree.vertices (prn S)) (_root_.Tree.vertices (prn T))).filter
    fun y => @decide (∃ p q, VPath S p ∧ VPath T q ∧ vmap S p = y.1 ∧ vmap T q = y.2 ∧ ¬ B (p, q))
      (Classical.propDecidable _)

open Classical in
theorem mem_toA {S T : PT} {B : Pair → Prop} {y : List Nat × List Nat} :
    y ∈ toA S T B ↔ ∃ p q, VPath S p ∧ VPath T q ∧ vmap S p = y.1 ∧ vmap T q = y.2 ∧ ¬ B (p, q) := by
  unfold toA
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨p, q, hp, hq, h1, h2, _⟩ := h
    unfold pairsOf
    rw [List.mem_flatMap]
    refine ⟨y.1, h1 ▸ vmap_mem hp, List.mem_map.mpr ⟨y.2, h2 ▸ vmap_mem hq, rfl⟩⟩

theorem toA_admissible {S T : PT} {B : Pair → Prop} (hB : IsIdeal S T B) :
    _root_.Tree.Admissible (prn S) (prn T) (toA S T B) where
  sub := by
    intro y hy
    obtain ⟨p, q, hp, hq, h1, h2, _⟩ := mem_toA.mp hy
    exact ⟨h1 ▸ vmap_mem hp, h2 ▸ vmap_mem hq⟩
  down := by
    intro y hy s' hs' hpre
    obtain ⟨p, q, hp, hq, h1, h2, hn⟩ := mem_toA.mp hy
    obtain ⟨p', hp', rfl⟩ := vmap_surj s' S (ne_leaf_of_vpath hp) hs'
    refine mem_toA.mpr ⟨p', q, hp', hq, rfl, h2, fun hb => hn ?_⟩
    exact hB.upS _ _ _ hb hp ((vmap_prefix hp' p hp).mp (h1 ▸ hpre))
  up := by
    intro y hy t' ht' hpre
    obtain ⟨p, q, hp, hq, h1, h2, hn⟩ := mem_toA.mp hy
    obtain ⟨q', hq', rfl⟩ := vmap_surj t' T (ne_leaf_of_vpath hq) ht'
    refine mem_toA.mpr ⟨p, q', hp, hq', h1, rfl, fun hb => hn ?_⟩
    exact hB.downT _ _ _ hb hq ((vmap_prefix hq q' hq').mp (h2 ▸ hpre))

theorem toB_isIdeal {S T : PT} {A : _root_.Tree.Shuffle}
    (hA : _root_.Tree.Admissible (prn S) (prn T) A) : IsIdeal S T (toB S T A) where
  sub := fun _ h => ⟨h.1, h.2.1⟩
  upS := by
    rintro p q p' ⟨hp, hq, hn⟩ hp' hpre
    refine ⟨hp', hq, fun hin => hn ?_⟩
    exact hA.down _ hin _ (vmap_mem hp) ((vmap_prefix hp p' hp').mpr hpre)
  downT := by
    rintro p q q' ⟨hp, hq, hn⟩ hq' hpre
    refine ⟨hp, hq', fun hin => hn ?_⟩
    exact hA.up _ hin _ (vmap_mem hq) ((vmap_prefix hq' q hq).mpr hpre)

theorem toB_toA {S T : PT} {B : Pair → Prop} (hB : IsIdeal S T B) (x : Pair) :
    toB S T (toA S T B) x ↔ B x := by
  obtain ⟨p, q⟩ := x
  constructor
  · rintro ⟨hp, hq, hn⟩
    exact Classical.byContradiction fun hb => hn (mem_toA.mpr ⟨p, q, hp, hq, rfl, rfl, hb⟩)
  · intro hb
    obtain ⟨hp, hq⟩ := hB.sub _ hb
    refine ⟨hp, hq, fun hin => ?_⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, h1, h2, hn⟩ := mem_toA.mp hin
    rw [vmap_inj hp₁ hp h1, vmap_inj hq₁ hq h2] at hn
    exact hn hb

theorem toA_toB {S T : PT} {A : _root_.Tree.Shuffle}
    (hA : _root_.Tree.Admissible (prn S) (prn T) A) (hS : S ≠ .leaf) (hT : T ≠ .leaf) :
    _root_.Tree.SetEq (toA S T (toB S T A)) A := by
  intro y
  rw [mem_toA]
  constructor
  · rintro ⟨p, q, hp, hq, h1, h2, hn⟩
    have : (vmap S p, vmap T q) ∈ A :=
      Classical.byContradiction fun hin => hn ⟨hp, hq, hin⟩
    rw [h1, h2] at this
    exact this
  · intro hy
    obtain ⟨y1, y2⟩ := y
    obtain ⟨h1, h2⟩ := hA.sub _ hy
    obtain ⟨p, hp, rfl⟩ := vmap_surj _ S hS h1
    obtain ⟨q, hq, rfl⟩ := vmap_surj _ T hT h2
    exact ⟨p, q, hp, hq, rfl, rfl, fun ⟨_, _, hn⟩ => hn hy⟩

theorem setEq_of_toB {S T : PT} {A A' : _root_.Tree.Shuffle}
    (hA : _root_.Tree.Admissible (prn S) (prn T) A)
    (hA' : _root_.Tree.Admissible (prn S) (prn T) A') (hS : S ≠ .leaf) (hT : T ≠ .leaf)
    (h : ∀ x, toB S T A x ↔ toB S T A' x) : _root_.Tree.SetEq A A' := by
  have one : ∀ {A A' : _root_.Tree.Shuffle},
      _root_.Tree.Admissible (prn S) (prn T) A' →
      (∀ x, toB S T A x → toB S T A' x) → ∀ y, y ∈ A' → y ∈ A := by
    intro A A' hA' h y hy
    obtain ⟨h1, h2⟩ := hA'.sub y hy
    obtain ⟨p, hp, e1⟩ := vmap_surj _ S hS h1
    obtain ⟨q, hq, e2⟩ := vmap_surj _ T hT h2
    have e : (vmap S p, vmap T q) = y := by rw [e1, e2]
    exact Classical.byContradiction fun hn =>
      (h (p, q) ⟨hp, hq, by rw [e]; exact hn⟩).2.2 (by rw [e]; exact hy)
  intro y
  exact ⟨one hA (fun x => (h x).mpr) y, one hA' (fun x => (h x).mp) y⟩

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on h.2 fun x hx y hy => hf x (.tail _ hx) y (.tail _ hy)⟩
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    exact h.1 (hf x (.tail _ hx) a (.head _) he ▸ hx)

/-! ### The count: `#(2-fold shuffles of S and T) = sh(S, T)` via `lattice_theorem` -/

/-- **Count.** For trees `S`, `T` with leaves, both different from `η`
(stumps allowed), there is a duplicate-free list of exactly the 2-fold
shuffles of `S` and `T`, of length `sh` of the pruned trees (the vertex
posets, `ShuffleLattice` encoding). It is obtained from `lattice_theorem` via
the bijection `R ↦ B_R` (Thm. reticulo) and complementation. -/
theorem exists_enum_sh (S T : PT) (hS : S ≠ .leaf) (hT : T ≠ .leaf) :
    ∃ U : List Sh, U.Nodup ∧ (∀ R, R ∈ U ↔ IsSh [S, T] R) ∧
      U.length = _root_.Tree.sh (prn S) (prn T) := by
  obtain ⟨hlen, hnd, hsound, hcompl, hinj⟩ := _root_.Tree.lattice_theorem (prn S) (prn T)
  obtain ⟨hI, hinjR, hsurj⟩ := reticulo S T
  have hex : ∀ A : _root_.Tree.Shuffle, ∃ R : Sh,
      _root_.Tree.Admissible (prn S) (prn T) A →
        IsSh [S, T] R ∧ ∀ x, BR S T R x ↔ toB S T A x := by
    intro A
    by_cases hA : _root_.Tree.Admissible (prn S) (prn T) A
    · obtain ⟨R, hR, hx⟩ := hsurj _ (toB_isIdeal hA)
      exact ⟨R, fun _ => ⟨hR, hx⟩⟩
    · exact ⟨.leaf, fun h => absurd h hA⟩
  let f := fun A => Classical.choose (hex A)
  have hf : ∀ A, _root_.Tree.Admissible (prn S) (prn T) A →
      IsSh [S, T] (f A) ∧ ∀ x, BR S T (f A) x ↔ toB S T A x :=
    fun A => Classical.choose_spec (hex A)
  refine ⟨(_root_.Tree.shuffles (prn S) (prn T)).map f, ?_, ?_, ?_⟩
  · refine nodup_map_on hnd fun A hA A' hA' he => ?_
    refine hinj A hA A' hA' (setEq_of_toB (hsound A hA) (hsound A' hA') hS hT fun x => ?_)
    rw [← (hf A (hsound A hA)).2, ← (hf A' (hsound A' hA')).2, he]
  · intro R
    constructor
    · intro hR
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hR
      exact (hf A (hsound A hA)).1
    · intro hR
      obtain ⟨A, hA, hse⟩ := hcompl _ (toA_admissible (hI R hR))
      refine List.mem_map.mpr ⟨A, hA, hinjR _ _ (hf A (hsound A hA)).1 hR fun x => ?_⟩
      rw [(hf A (hsound A hA)).2, ← toB_toA (hI R hR) x]
      unfold toB
      rw [hse]
  · rw [List.length_map, hlen]

/-- Hence every duplicate-free list of the 2-fold shuffles of `S` and `T` has
length `sh(S, T)`. -/
theorem card_shuffles_eq_sh (S T : PT) (hS : S ≠ .leaf) (hT : T ≠ .leaf) (U : List Sh)
    (hU : U.Nodup) (hmem : ∀ R, R ∈ U ↔ IsSh [S, T] R) :
    U.length = _root_.Tree.sh (prn S) (prn T) := by
  obtain ⟨U₀, h₀, hm₀, hl₀⟩ := exists_enum_sh S T hS hT
  rw [← hl₀]
  exact ((List.perm_ext_iff_of_nodup hU h₀).mpr fun R => (hmem R).trans (hm₀ R).symm).length_eq

/-! ### Grading by `|B_R|` (Cor. reticulo (iii)) -/

mutual
/-- The list of vertex paths of a tree with leaves. -/
def vlist : PT → List (List Nat)
  | .leaf => []
  | .node ds => [] :: vlistL 0 ds
def vlistL : Nat → List PT → List (List Nat)
  | _, [] => []
  | a, d :: ds => (vlist d).map (a :: ·) ++ vlistL (a + 1) ds
end

theorem size_lt_of_mem' {d : PT} {ds : List PT} (h : d ∈ ds) : d.size < (PT.node ds).size := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  have := size_getD_le ds j
  rw [List.getD_eq_getElem?_getD, hj, Option.getD_some] at this
  simp only [PT.size]; omega

theorem mem_vlistL : ∀ (ds : List PT), (∀ d ∈ ds, ∀ p, p ∈ vlist d ↔ VPath d p) →
    ∀ i x, x ∈ vlistL i ds ↔ ∃ j d p, x = (i + j) :: p ∧ ds[j]? = some d ∧ VPath d p := by
  intro ds
  induction ds with
  | nil => intro _ i x; simp [vlistL]
  | cons d ds ih =>
    intro hds i x
    have ih' := ih (fun d' hd' => hds d' (.tail _ hd')) (i + 1)
    simp only [vlistL, List.mem_append, List.mem_map, ih', hds d (.head _)]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨j, d', w, rfl, hj, hw⟩)
      · exact ⟨0, d, w, rfl, rfl, hw⟩
      · exact ⟨j + 1, d', w, by rw [Nat.add_assoc, Nat.add_comm 1 j], by simpa using hj, hw⟩
    · rintro ⟨j, d', w, rfl, hj, hw⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj; exact .inl ⟨w, hw, rfl⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact .inr ⟨j, d', w, by rw [Nat.add_assoc, Nat.add_comm 1 j], hj, hw⟩

theorem mem_vlist_aux : ∀ n (t : PT), t.size ≤ n → ∀ p, p ∈ vlist t ↔ VPath t p := by
  intro n
  induction n with
  | zero =>
    intro t ht p
    cases t with
    | leaf => simp only [vlist, List.not_mem_nil, false_iff]; exact not_vpath_leaf
    | node ds => simp [PT.size] at ht
  | succ n ih =>
    intro t ht p
    cases t with
    | leaf => simp only [vlist, List.not_mem_nil, false_iff]; exact not_vpath_leaf
    | node ds =>
      have hds : ∀ d ∈ ds, ∀ p, p ∈ vlist d ↔ VPath d p :=
        fun d hd => ih d (by have := size_lt_of_mem' hd; omega)
      simp only [vlist, List.mem_cons, mem_vlistL ds hds 0, Nat.zero_add]
      constructor
      · rintro (rfl | ⟨j, d, w, rfl, hj, hw⟩)
        · exact .root
        · exact .cons hj hw
      · intro h
        cases h with
        | root => exact .inl rfl
        | cons hj hw => exact .inr ⟨_, _, _, rfl, hj, hw⟩

theorem mem_vlist {t : PT} {p : List Nat} : p ∈ vlist t ↔ VPath t p :=
  mem_vlist_aux _ t (Nat.le_refl _) p

theorem nodup_vlistL : ∀ (ds : List PT), (∀ d ∈ ds, (vlist d).Nodup) →
    ∀ i, (vlistL i ds).Nodup ∧ ∀ x ∈ vlistL i ds, ∃ k w, x = k :: w ∧ i ≤ k := by
  intro ds
  induction ds with
  | nil => intro _ i; simp [vlistL]
  | cons d ds ih =>
    intro hds i
    obtain ⟨h1, h2⟩ := ih (fun d' hd' => hds d' (.tail _ hd')) (i + 1)
    simp only [vlistL]
    refine ⟨List.nodup_append.mpr ⟨?_, h1, ?_⟩, ?_⟩
    · exact nodup_map_on (hds d (.head _)) fun x _ y _ he => by simpa using he
    · intro x hx y hy e
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, w', rfl, hk⟩ := h2 y hy
      simp only [List.cons.injEq] at e
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨i, w, rfl, Nat.le_refl _⟩
      · obtain ⟨k, w, rfl, hk⟩ := h2 x hx
        exact ⟨k, w, rfl, by omega⟩

theorem nodup_vlist_aux : ∀ n (t : PT), t.size ≤ n → (vlist t).Nodup := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | leaf => exact List.nodup_nil
    | node ds => simp [PT.size] at ht
  | succ n ih =>
    intro t ht
    cases t with
    | leaf => exact List.nodup_nil
    | node ds =>
      obtain ⟨h1, h2⟩ := nodup_vlistL ds
        (fun d hd => ih d (by have := size_lt_of_mem' hd; omega)) 0
      simp only [vlist]
      refine List.nodup_cons.mpr ⟨fun h => ?_, h1⟩
      obtain ⟨k, w, e, _⟩ := h2 [] h
      cases e

theorem nodup_vlist (t : PT) : (vlist t).Nodup := nodup_vlist_aux _ t (Nat.le_refl _)

theorem mem_pairsOf {VS VT : List (List Nat)} {y : Pair} :
    y ∈ pairsOf VS VT ↔ y.1 ∈ VS ∧ y.2 ∈ VT := by
  obtain ⟨y1, y2⟩ := y
  simp [pairsOf]

theorem nodup_pairsOf : ∀ {VS : List (List Nat)} {VT : List (List Nat)}, VS.Nodup → VT.Nodup →
    (pairsOf VS VT).Nodup
  | [], _, _, _ => List.nodup_nil
  | s :: VS, VT, hS, hT => by
    rw [List.nodup_cons] at hS
    have : pairsOf (s :: VS) VT = VT.map (fun t => (s, t)) ++ pairsOf VS VT := by
      simp [pairsOf]
    rw [this]
    refine List.nodup_append.mpr ⟨nodup_map_on hT fun x _ y _ he => by simpa using he,
      nodup_pairsOf hS.2 hT, ?_⟩
    intro x hx y hy e
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    have := (mem_pairsOf.mp hy).1
    rw [← e] at this
    exact hS.1 this

section grading
variable {S T : PT}

open Classical in
/-- `|B|` for `B ⊆ V(S) × V(T)`. -/
noncomputable def card (S T : PT) (B : Pair → Prop) : Nat :=
  (pairsOf (vlist S) (vlist T)).countP fun x => decide (B x)

open Classical in
theorem countP_add_one {P Q : Pair → Prop} {x : Pair} :
    ∀ {L : List Pair}, L.Nodup → x ∈ L → ¬ P x → (∀ y, Q y ↔ P y ∨ y = x) →
      L.countP (fun y => decide (Q y)) = L.countP (fun y => decide (P y)) + 1
  | [], _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: L, hnd, hx, hP, hQ => by
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons, List.countP_cons]
    by_cases e : z = x
    · subst e
      have h1 : L.countP (fun y => decide (Q y)) = L.countP (fun y => decide (P y)) := by
        apply List.countP_congr
        intro y hy
        simp only [decide_eq_true_eq, hQ y]
        exact ⟨fun h => h.resolve_right fun e => hnd.1 (e ▸ hy), fun h => .inl h⟩
      rw [h1]
      simp [hP, (hQ z).mpr (.inr rfl)]
    · have hxL : x ∈ L := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm e
        · exact h
      rw [countP_add_one hnd.2 hxL hP hQ]
      have : decide (Q z) = decide (P z) := by
        simp only [hQ z, e, or_false]
      rw [this]; omega

/-- Cor. reticulo (iii): the exchange order is graded by `|B_R|`: every
ascending exchange (= every cover) raises `|B_R|` by exactly one; `|B_R|`
ranges over `[0, |V(S)|·|V(T)|]` (`B = ∅`, `B = V(S) × V(T)` are ideals). -/
theorem step_card (hS : S.SF) (hT : T.SF) (a b : ShOf [S, T]) (hs : Step a.1 b.1) :
    card S T (BR S T b.1) = card S T (BR S T a.1) + 1 := by
  obtain ⟨x, hx, hiff⟩ := step_br_add hS hT a b hs
  have hxb : BR S T b.1 x := (hiff x).mpr (.inr rfl)
  exact countP_add_one (nodup_pairsOf (nodup_vlist S) (nodup_vlist T))
    (mem_pairsOf.mpr ⟨mem_vlist.mpr hxb.1, mem_vlist.mpr hxb.2.1⟩) hx hiff

theorem card_le_card (a b : ShOf [S, T]) (h : ∀ x, BR S T a.1 x → BR S T b.1 x) :
    card S T (BR S T a.1) ≤ card S T (BR S T b.1) := by
  unfold card
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact h x hx

theorem card_le_pairs (B : Pair → Prop) :
    card S T B ≤ (vlist S).length * (vlist T).length := by
  unfold card
  refine Nat.le_trans List.countP_le_length (Nat.le_of_eq ?_)
  clear B
  induction (vlist S) with
  | nil => simp [pairsOf]
  | cons s VS ih =>
    have : pairsOf (s :: VS) (vlist T) = (vlist T).map (fun t => (s, t)) ++ pairsOf VS (vlist T) := by
      simp [pairsOf]
    rw [this, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]; omega

end grading
end Dendro

end
