import ShuffleBurnside2
import ShuffleDendroidal

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Shuffles up to automorphisms, dendroidal side (`prop:burnside` on shuffles as trees)
(Lean 4 core, no Mathlib)

Companion to `latex/extensiones/extensiones.tex`, §"Shuffles salvo automorfismos",
Prop. `prop:burnside`, and to `latex/extensiones/borradores/burnside_dendroidal_lean.tex`.
Standalone. Copied literally (no changes):
* all of `ShuffleDendroidal.lean` (namespace `ShuffleDendroidal`: trees with leaves
  `PT`, 2-fold shuffles `Sh`/`IsSh`, copies `Copy`, `B_R` = `BR`, ideals
  `IsIdeal`, `reticulo`, vertex lists `vlist`, …);
* `ShuffleBurnside2.lean` §1–§4′ (namespace `ShuffleBurnside2`: finite groups,
  Burnside, permutation groups `autGroup`, products, `PosetAction`, the quotient
  `P/⟨g⟩`, `fixCount_eq_quot`, `burnside_quot`, `orbitCount_eq_div`); its §5
  (the leafless `Tree` encoding) is not needed.

**New part (`ShuffleBurnsideDendroidal`):**
1. Edges: `EPath`, `sub`, `elist`. `Aut S` = `autT S`: permutations of the edges
   of `S` preserving "lies below" and "is the output of a vertex" (the
   automorphisms of `S` as a tree in `Ω`); `Aut V(S)` = `autVP S` (poset
   automorphisms of the vertex paths, as `autV` in `ShuffleBurnside2`).
   `IsAut`: an edge-path map with inverse; `isAut_of_mem`; it fixes the root
   (`nil`), sends inputs to inputs (`snoc`, `child`) and preserves arities (`arity`).
2. `rel` / `tact`: the **relabelling** `(α, β)·R` of a 2-fold shuffle (edge
   `(e, f)` ↦ `(α e, β f)`), defined by structural recursion on `R`;
   `rel_isSh`/`tact_isSh` (shuffles go to shuffles), `copy_rel` (copies of `(α,β)R`
   are the images of the copies of `R`), `tact_one`, `tact_mul` (group action).
3. **Equivariance** `B_{(α,β)R} = (α × β)(B_R)`: `br_rel`, `br_tact`, `bset_tact`.
4. `vact`: `G = Aut V(S) × Aut V(T)` acting on shuffles through `reticulo`
   (`br_vact`, `vact_one`, `vact_mul`); `tact_eq_vact`: tree automorphisms act
   through their image `resP` in `G`. Transport (`Equivariant`): orbits and fixed
   points of shuffles correspond to those of ideals of `P = V(S)^op × V(T)`
   (`orbit_iff`, `fix_iff`, `fix_count`, `orbit_count`). Conclusions:
   `prop_burnside_dendroidal` (a list with one shuffle per `G`-orbit has length
   `(Σ_{g ∈ G} |J(P/⟨g⟩)|) / (|Aut V(S)| |Aut V(T)|)`), `fix_shuffles_dendroidal`
   (`|Fix(g)| = |J(P/⟨g⟩)|`), and the same for the relabelling action of
   `Aut S × Aut T` (`burnside_relabel`, `fix_relabel`).
The vertices are the vertex paths of `S` (`vlist`), not the leafless `Tree`
encoding of `ShuffleBurnside2` §5. Not formalised: that `Aut S → Aut V(S)` is onto
for reduced trees (Cor. 4.5 of [HM]).
No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in the `example`s of §8.
-/

set_option linter.unusedSectionVars false

/-! ## New part: the dendroidal side of `prop:burnside` -/

namespace ShuffleBurnsideDendroidal

open KLattice Dendro

/-! ### 1. Edge paths, subtrees, and the list of edges -/

/-- `EPath t p`: `p` is the path of an edge of `t` (root, inner edge or leaf). -/
inductive EPath : PT → List Nat → Prop
  | nil {t : PT} : EPath t []
  | cons {ds : List PT} {a : Nat} {d : PT} {p : List Nat} :
      ds[a]? = some d → EPath d p → EPath (.node ds) (a :: p)

/-- The subtree above the edge at path `p`. -/
def sub : PT → List Nat → PT
  | t, [] => t
  | t, a :: p => sub (t.kid a) p

theorem sub_append : ∀ (t : PT) (p q : List Nat), sub t (p ++ q) = sub (sub t p) q
  | _, [], _ => rfl
  | t, a :: p, q => sub_append (t.kid a) p q

theorem sub_snoc (t : PT) (p : List Nat) (a : Nat) : sub t (p ++ [a]) = (sub t p).kid a := by
  rw [sub_append]; rfl

theorem epath_cons {t : PT} {a : Nat} {r : List Nat} :
    EPath t (a :: r) ↔ ∃ ds d, t = .node ds ∧ ds[a]? = some d ∧ EPath d r := by
  constructor
  · intro h; cases h with | cons hd hr => exact ⟨_, _, rfl, hd, hr⟩
  · rintro ⟨ds, d, rfl, hd, hr⟩; exact .cons hd hr

theorem epath_append : ∀ {p : List Nat} {t : PT} {q : List Nat},
    EPath t (p ++ q) ↔ EPath t p ∧ EPath (sub t p) q
  | [], _, _ => ⟨fun h => ⟨.nil, h⟩, fun h => h.2⟩
  | a :: p, t, q => by
    rw [List.cons_append, epath_cons, epath_cons]
    constructor
    · rintro ⟨ds, d, rfl, hd, h⟩
      have := (epath_append (p := p)).mp h
      refine ⟨⟨ds, d, rfl, hd, this.1⟩, ?_⟩
      show EPath (sub ((PT.node ds).kid a) p) q
      rw [kid_node hd]; exact this.2
    · rintro ⟨⟨ds, d, rfl, hd, h1⟩, h2⟩
      refine ⟨ds, d, rfl, hd, (epath_append (p := p)).mpr ⟨h1, ?_⟩⟩
      have e : sub (PT.node ds) (a :: p) = sub d p := by
        show sub ((PT.node ds).kid a) p = _; rw [kid_node hd]
      rw [e] at h2; exact h2

theorem epath_single {t : PT} {a : Nat} : EPath t [a] ↔ ∃ ds, t = .node ds ∧ a < ds.length := by
  rw [epath_cons]
  constructor
  · rintro ⟨ds, d, rfl, hd, _⟩; exact ⟨ds, rfl, lt_of_getElem? hd⟩
  · rintro ⟨ds, rfl, h⟩; exact ⟨ds, ds[a], rfl, List.getElem?_eq_getElem h, .nil⟩

theorem epath_snoc {t : PT} {p : List Nat} {a : Nat} :
    EPath t (p ++ [a]) ↔ EPath t p ∧ ∃ ds, sub t p = .node ds ∧ a < ds.length := by
  rw [epath_append, epath_single]

theorem epath_of_prefix {t : PT} {p q : List Nat} (h : p <+: q) (hq : EPath t q) : EPath t p := by
  obtain ⟨r, rfl⟩ := h; exact (epath_append.mp hq).1

theorem vpath_iff : ∀ {p : List Nat} {t : PT}, VPath t p ↔ EPath t p ∧ sub t p ≠ .leaf
  | [], t => by
    constructor
    · intro h; cases h; exact ⟨.nil, fun e => by cases e⟩
    · rintro ⟨_, h⟩
      cases t with
      | leaf => exact absurd rfl h
      | node ds => exact .root
  | a :: p, t => by
    constructor
    · intro h
      cases h with
      | cons hd hp =>
        obtain ⟨h1, h2⟩ := (vpath_iff (p := p)).mp hp
        refine ⟨.cons hd h1, ?_⟩
        show sub ((PT.node _).kid a) p ≠ _; rw [kid_node hd]; exact h2
    · rintro ⟨h1, h2⟩
      obtain ⟨ds, d, rfl, hd, hp⟩ := epath_cons.mp h1
      have e : sub (PT.node ds) (a :: p) = sub d p := by
        show sub ((PT.node ds).kid a) p = _; rw [kid_node hd]
      rw [e] at h2
      exact .cons hd ((vpath_iff (p := p)).mpr ⟨hp, h2⟩)

theorem epath_of_vpath {t : PT} {p : List Nat} (h : VPath t p) : EPath t p := (vpath_iff.mp h).1

mutual
/-- The list of edge paths of a tree with leaves. -/
def elist : PT → List (List Nat)
  | .leaf => [[]]
  | .node ds => [] :: elistL 0 ds
def elistL : Nat → List PT → List (List Nat)
  | _, [] => []
  | a, d :: ds => (elist d).map (a :: ·) ++ elistL (a + 1) ds
end

theorem mem_elistL : ∀ (ds : List PT), (∀ d ∈ ds, ∀ p, p ∈ elist d ↔ EPath d p) →
    ∀ i x, x ∈ elistL i ds ↔ ∃ j d p, x = (i + j) :: p ∧ ds[j]? = some d ∧ EPath d p := by
  intro ds
  induction ds with
  | nil => intro _ i x; simp [elistL]
  | cons d ds ih =>
    intro hds i x
    have ih' := ih (fun d' hd' => hds d' (.tail _ hd')) (i + 1)
    simp only [elistL, List.mem_append, List.mem_map, ih', hds d (.head _)]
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

theorem mem_elist_aux : ∀ n (t : PT), t.size ≤ n → ∀ p, p ∈ elist t ↔ EPath t p := by
  intro n
  induction n with
  | zero =>
    intro t ht p
    cases t with
    | leaf =>
      simp only [elist, List.mem_singleton]
      exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
    | node ds => simp [PT.size] at ht
  | succ n ih =>
    intro t ht p
    cases t with
    | leaf =>
      simp only [elist, List.mem_singleton]
      exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
    | node ds =>
      have hds : ∀ d ∈ ds, ∀ p, p ∈ elist d ↔ EPath d p :=
        fun d hd => ih d (by have := size_lt_of_mem' hd; omega)
      simp only [elist, List.mem_cons, mem_elistL ds hds 0, Nat.zero_add]
      constructor
      · rintro (rfl | ⟨j, d, w, rfl, hj, hw⟩)
        · exact .nil
        · exact .cons hj hw
      · intro h
        cases h with
        | nil => exact .inl rfl
        | cons hj hw => exact .inr ⟨_, _, _, rfl, hj, hw⟩

theorem mem_elist {t : PT} {p : List Nat} : p ∈ elist t ↔ EPath t p :=
  mem_elist_aux _ t (Nat.le_refl _) p

theorem nodup_elistL : ∀ (ds : List PT), (∀ d ∈ ds, (elist d).Nodup) →
    ∀ i, (elistL i ds).Nodup ∧ ∀ x ∈ elistL i ds, ∃ k w, x = k :: w ∧ i ≤ k := by
  intro ds
  induction ds with
  | nil => intro _ i; simp [elistL]
  | cons d ds ih =>
    intro hds i
    obtain ⟨h1, h2⟩ := ih (fun d' hd' => hds d' (.tail _ hd')) (i + 1)
    simp only [elistL]
    refine ⟨List.nodup_append.mpr ⟨?_, h1, ?_⟩, ?_⟩
    · exact Dendro.nodup_map_on (hds d (.head _)) fun x _ y _ he => by simpa using he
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

theorem nodup_elist_aux : ∀ n (t : PT), t.size ≤ n → (elist t).Nodup := by
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t with
    | leaf => simp [elist]
    | node ds => simp [PT.size] at ht
  | succ n ih =>
    intro t ht
    cases t with
    | leaf => simp [elist]
    | node ds =>
      obtain ⟨h1, h2⟩ := nodup_elistL ds
        (fun d hd => ih d (by have := size_lt_of_mem' hd; omega)) 0
      simp only [elist]
      refine List.nodup_cons.mpr ⟨fun h => ?_, h1⟩
      obtain ⟨k, w, e, _⟩ := h2 [] h
      cases e

theorem nodup_elist (t : PT) : (elist t).Nodup := nodup_elist_aux _ t (Nat.le_refl _)

/-! ### 2. Tree automorphisms and vertex-poset automorphisms -/

/-- The prefix order on paths (`a ⊑ b`: `a` lies on the way from the root to `b`). -/
def pfx (a b : List Nat) : Bool := a.isPrefixOf b

theorem pfx_iff {a b : List Nat} : pfx a b = true ↔ a <+: b := List.isPrefixOf_iff_prefix

/-- The edge at path `p` is the output of a vertex. -/
def isV (t : PT) (p : List Nat) : Bool :=
  match sub t p with
  | .leaf => false
  | .node _ => true

theorem isV_iff {t : PT} {p : List Nat} : isV t p = true ↔ sub t p ≠ .leaf := by
  unfold isV; cases sub t p <;> simp

/-- The relation on edges whose automorphisms are the tree automorphisms: the
prefix order on distinct edges and, on the diagonal, "is the output of a vertex". -/
def erel (t : PT) (a b : List Nat) : Bool := if a = b then isV t a else pfx a b

/-- `Aut S`: the automorphisms of `S` as a (non-planar) tree in `Ω`, i.e. the
permutations of its edges that preserve the order "`a` lies below `b`" and send
outputs of vertices to outputs of vertices (hence leaves to leaves, inputs of a
vertex bijectively to the inputs of its image). -/
def autT (t : PT) : FinGroup (List (List Nat)) := autGroup (nodup_elist t) (erel t)

/-- `Aut V(S)`: the automorphisms of the poset of vertices (as `autV` in
`ShuffleBurnside2`, on the vertex paths `vlist S`). -/
def autVP (t : PT) : FinGroup (List (List Nat)) := autGroup (nodup_vlist t) pfx

/-- An automorphism of `t` given by its action `φ` on edge paths, with inverse `ψ`. -/
structure IsAut (t : PT) (φ ψ : List Nat → List Nat) : Prop where
  maps : ∀ e, EPath t e → EPath t (φ e)
  imaps : ∀ e, EPath t e → EPath t (ψ e)
  left : ∀ e, EPath t e → ψ (φ e) = e
  right : ∀ e, EPath t e → φ (ψ e) = e
  pre : ∀ a b, EPath t a → EPath t b → (φ a <+: φ b ↔ a <+: b)
  vert : ∀ e, EPath t e → (sub t (φ e) = .leaf ↔ sub t e = .leaf)

namespace IsAut
variable {t : PT} {φ ψ : List Nat → List Nat} (h : IsAut t φ ψ)
include h

theorem symm : IsAut t ψ φ where
  maps := h.imaps
  imaps := h.maps
  left := h.right
  right := h.left
  pre := fun a b ha hb => by
    rw [← h.pre _ _ (h.imaps a ha) (h.imaps b hb), h.right a ha, h.right b hb]
  vert := fun e he => by
    have := h.vert (ψ e) (h.imaps e he)
    rw [h.right e he] at this; exact this.symm

theorem inj {a b : List Nat} (ha : EPath t a) (hb : EPath t b) (e : φ a = φ b) : a = b := by
  rw [← h.left a ha, ← h.left b hb, e]

theorem vpath {v : List Nat} (hv : VPath t v) : VPath t (φ v) := by
  obtain ⟨h1, h2⟩ := vpath_iff.mp hv
  exact vpath_iff.mpr ⟨h.maps v h1, fun e => h2 ((h.vert v h1).mp e)⟩

theorem nil : φ [] = [] := by
  have h1 := (h.pre [] (ψ []) .nil (h.imaps [] .nil)).mpr (List.nil_prefix)
  rw [h.right [] .nil] at h1
  exact List.prefix_nil.mp h1

theorem snoc {e : List Nat} {a : Nat} (he : EPath t (e ++ [a])) :
    ∃ b, φ (e ++ [a]) = φ e ++ [b] := by
  have he0 : EPath t e := epath_of_prefix (List.prefix_append e [a]) he
  obtain ⟨c, hc⟩ := (h.pre _ _ he0 he).mpr (List.prefix_append e [a])
  cases c with
  | nil =>
    rw [List.append_nil] at hc
    have := congrArg List.length (h.inj he0 he hc); simp at this
  | cons b c' =>
    cases c' with
    | nil => exact ⟨b, hc.symm⟩
    | cons b' c'' =>
      exfalso
      have hy : EPath t (φ e ++ [b]) := by
        refine epath_of_prefix ⟨b' :: c'', ?_⟩ (h.maps _ he)
        rw [← hc]; simp
      have hx := h.imaps _ hy
      have hφx := h.right _ hy
      have h1 : e <+: ψ (φ e ++ [b]) :=
        (h.pre _ _ he0 hx).mp (by rw [hφx]; exact List.prefix_append _ _)
      have h2 : ψ (φ e ++ [b]) <+: e ++ [a] :=
        (h.pre _ _ hx he).mp (by rw [hφx, ← hc]; exact ⟨b' :: c'', by simp⟩)
      have l1 := h1.length_le
      have l2 := h2.length_le
      simp only [List.length_append, List.length_singleton] at l2
      by_cases hl : (ψ (φ e ++ [b])).length = e.length
      · have := h1.eq_of_length hl.symm
        have := congrArg List.length (congrArg φ this)
        rw [hφx] at this; simp at this
      · have hl' : (ψ (φ e ++ [b])).length = (e ++ [a]).length := by simp; omega
        have := h2.eq_of_length hl'
        have := congrArg List.length (congrArg φ this)
        rw [hφx, ← hc] at this; simp at this

theorem len_le {e : List Nat} {ds ds' : List PT} (he : EPath t e) (h1 : sub t e = .node ds)
    (h2 : sub t (φ e) = .node ds') : ds.length ≤ ds'.length := by
  have hc : ∀ a, a < ds.length → EPath t (e ++ [a]) := fun a ha =>
    epath_snoc.mpr ⟨he, ds, h1, ha⟩
  let σ : Nat → Nat := fun a => (φ (e ++ [a])).getD (φ e).length 0
  have hσ : ∀ a, a < ds.length → φ (e ++ [a]) = φ e ++ [σ a] := by
    intro a ha
    obtain ⟨b, hb⟩ := h.snoc (hc a ha)
    simp only [σ, hb, List.getD_eq_getElem?_getD]; simp
  have := length_le_of_injOn (f := σ) (l₂ := List.range ds'.length) (List.nodup_range)
    (fun a ha => by
      have ha' := List.mem_range.mp ha
      have := h.maps _ (hc a ha')
      rw [hσ a ha'] at this
      obtain ⟨_, ds'', e2, hlt⟩ := epath_snoc.mp this
      rw [h2] at e2; cases e2
      exact List.mem_range.mpr hlt)
    (fun a ha a' ha' e => by
      have ha := List.mem_range.mp ha
      have ha' := List.mem_range.mp ha'
      have := h.inj (hc a ha) (hc a' ha') (by rw [hσ a ha, hσ a' ha', e])
      simpa using this)
  simpa using this

theorem arity {e : List Nat} {ds : List PT} (he : EPath t e) (h1 : sub t e = .node ds) :
    ∃ ds', sub t (φ e) = .node ds' ∧ ds'.length = ds.length := by
  cases h2 : sub t (φ e) with
  | leaf => have := (h.vert e he).mp h2; rw [h1] at this; cases this
  | node ds' =>
    refine ⟨ds', rfl, Nat.le_antisymm ?_ (h.len_le he h1 h2)⟩
    have := h.symm.len_le (h.maps e he) h2 (by rw [h.left e he]; exact h1)
    exact this

end IsAut

/-- Every element of `Aut S` is an automorphism of `S` acting on edge paths. -/
theorem isAut_of_mem {t : PT} {g : List (List Nat)} (hg : g ∈ (autT t).elems) :
    IsAut t (app (elist t) g) (app (elist t) (invP (elist t) g)) := by
  have hE := nodup_elist t
  obtain ⟨hp, hr⟩ := (mem_autGroup hE).mp hg
  refine
    { maps := fun e he => mem_elist.mp (app_mem hE hp (mem_elist.mpr he))
      imaps := fun e he => mem_elist.mp (invP_app hE hp (mem_elist.mpr he)).1
      left := fun e he => app_invP_app hE hp (mem_elist.mpr he)
      right := fun e he => (invP_app hE hp (mem_elist.mpr he)).2
      pre := fun a b ha hb => ?_
      vert := fun e he => ?_ }
  · have ha' := mem_elist.mpr ha
    have hb' := mem_elist.mpr hb
    by_cases hab : a = b
    · subst hab; exact ⟨fun _ => List.prefix_refl _, fun _ => List.prefix_refl _⟩
    · have hne : app (elist t) g a ≠ app (elist t) g b := fun e => hab (app_inj hE hp ha' hb' e)
      have := hr a ha' b hb'
      simp only [erel, hab, hne, ite_false] at this
      rw [← pfx_iff, ← pfx_iff, this]
  · have := hr e (mem_elist.mpr he) e (mem_elist.mpr he)
    simp only [erel, ite_true] at this
    have h1 := (@isV_iff t (app (elist t) g e))
    have h2 := (@isV_iff t e)
    rw [this] at h1
    constructor
    · intro hl; exact Classical.byContradiction fun hn => (h1.mp (h2.mpr hn)) hl
    · intro hl; exact Classical.byContradiction fun hn => (h2.mp (h1.mpr hn)) hl

/-! ### 3. The relabelling action on 2-fold shuffles -/

/-- The input of the vertex at source path `e` that `φ` sends to the input `b` of the
vertex at `φ e`. -/
def src (φ ψ : List Nat → List Nat) (e : List Nat) (b : Nat) : Nat :=
  (ψ (φ e ++ [b])).getD e.length 0

mutual
/-- **The relabelling `(α, β)·R`** of a 2-fold shuffle `R` of `(S, T)`, for `α`, `β`
acting on edge paths by `φS`, `φT` (inverses `ψS`, `ψT`): every edge `(e, f)` of `R`
becomes `(α e, β f)`. Here `R` is the part of a shuffle above its edge `(e, f)`; a
copy of the vertex of `S` at `e` (label `0`) stays a copy of the vertex at `α e`, and
its input `b` (the edge `α e · b`) receives the relabelled part above the source
input `a` with `α (e · a) = α e · b`. -/
def rel (φS ψS φT ψT : List Nat → List Nat) : List Nat → List Nat → Sh → Sh
  | _, _, .leaf => .leaf
  | e, f, .node i cs =>
    .node i ((List.range cs.length).map fun b =>
      (relL φS ψS φT ψT i e f 0 cs).getD (if i = 0 then src φS ψS e b else src φT ψT f b) .leaf)
def relL (φS ψS φT ψT : List Nat → List Nat) (i : Nat) (e f : List Nat) :
    Nat → List Sh → List Sh
  | _, [] => []
  | a, c :: cs => rel φS ψS φT ψT (if i = 0 then e ++ [a] else e) (if i = 0 then f else f ++ [a]) c
      :: relL φS ψS φT ψT i e f (a + 1) cs
end

theorem relL_get (φS ψS φT ψT : List Nat → List Nat) (i : Nat) (e f : List Nat) :
    ∀ (cs : List Sh) (a k : Nat), (relL φS ψS φT ψT i e f a cs)[k]? =
      cs[k]?.map (rel φS ψS φT ψT (if i = 0 then e ++ [a + k] else e)
        (if i = 0 then f else f ++ [a + k]))
  | [], _, _ => by simp [relL]
  | _ :: _, _, 0 => by simp [relL]
  | _ :: cs, a, k + 1 => by
    simp only [relL, List.getElem?_cons_succ]
    rw [relL_get φS ψS φT ψT i e f cs (a + 1) k]
    simp only [Nat.add_assoc, Nat.add_comm 1 k]

theorem relL_getD {φS ψS φT ψT : List Nat → List Nat} {i : Nat} {e f : List Nat} {cs : List Sh}
    {a : Nat} {c : Sh} (hc : cs[a]? = some c) :
    (relL φS ψS φT ψT i e f 0 cs).getD a .leaf =
      rel φS ψS φT ψT (if i = 0 then e ++ [a] else e) (if i = 0 then f else f ++ [a]) c := by
  rw [List.getD_eq_getElem?_getD, relL_get, hc]; simp

theorem rel_node_get {φS ψS φT ψT : List Nat → List Nat} {i : Nat} {e f : List Nat}
    {cs : List Sh} {b : Nat} (hb : b < cs.length) :
    ((List.range cs.length).map fun b =>
      (relL φS ψS φT ψT i e f 0 cs).getD (if i = 0 then src φS ψS e b else src φT ψT f b)
        .leaf)[b]? =
      some ((relL φS ψS φT ψT i e f 0 cs).getD
        (if i = 0 then src φS ψS e b else src φT ψT f b) .leaf) := by
  simp [hb]

theorem rel_node_get_inv {φS ψS φT ψT : List Nat → List Nat} {i : Nat} {e f : List Nat}
    {cs : List Sh} {b : Nat} {c' : Sh}
    (h : ((List.range cs.length).map fun b =>
      (relL φS ψS φT ψT i e f 0 cs).getD (if i = 0 then src φS ψS e b else src φT ψT f b)
        .leaf)[b]? = some c') :
    b < cs.length ∧ c' = (relL φS ψS φT ψT i e f 0 cs).getD
        (if i = 0 then src φS ψS e b else src φT ψT f b) .leaf := by
  have hb : b < cs.length := by have := lt_of_getElem? h; simpa using this
  rw [rel_node_get hb] at h
  exact ⟨hb, (Option.some.inj h).symm⟩

theorem lt_of_epath_snoc {t : PT} {p : List Nat} {b : Nat} {ds : List PT}
    (h : EPath t (p ++ [b])) (hp : sub t p = .node ds) : b < ds.length := by
  obtain ⟨_, ds', e, hb⟩ := epath_snoc.mp h
  rw [hp] at e; cases e; exact hb

namespace IsAut
variable {t : PT} {φ ψ : List Nat → List Nat} (h : IsAut t φ ψ)
include h

/-- The target input `b` of the vertex at `φ e` comes from the source input `src e b`. -/
theorem child {e : List Nat} {ds : List PT} (he : EPath t e) (hi : sub t e = .node ds) {b : Nat}
    (hb : EPath t (φ e ++ [b])) :
    ∃ a, a < ds.length ∧ EPath t (e ++ [a]) ∧ φ (e ++ [a]) = φ e ++ [b] ∧ src φ ψ e b = a := by
  obtain ⟨a, ha⟩ := h.symm.snoc hb
  rw [h.left e he] at ha
  have hea : EPath t (e ++ [a]) := ha ▸ h.imaps _ hb
  refine ⟨a, lt_of_epath_snoc hea hi, hea, by rw [← ha, h.right _ hb], ?_⟩
  unfold src; rw [ha]; simp

theorem child' {e : List Nat} {ds : List PT} (he : EPath t e) (hi : sub t e = .node ds) {a : Nat}
    (ha : a < ds.length) :
    ∃ b, EPath t (φ e ++ [b]) ∧ φ (e ++ [a]) = φ e ++ [b] ∧ src φ ψ e b = a := by
  have hea : EPath t (e ++ [a]) := epath_snoc.mpr ⟨he, ds, hi, ha⟩
  obtain ⟨b, hb⟩ := h.snoc hea
  refine ⟨b, hb ▸ h.maps _ hea, hb, ?_⟩
  unfold src; rw [← hb, h.left _ hea]; simp

end IsAut

/-- Copies in a shuffle only involve edges of the current trees. -/
theorem copy_epath {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ {j : Nat} {e f : List Nat}, Copy R j e f → EPath (tr ts 0) e ∧ EPath (tr ts 1) f := by
  induction h with
  | leaf => intro j e f hc; exact absurd hc not_copy_leaf
  | @node ts i ds cs hi hlen hch ih =>
    intro j e f hc
    cases hc with
    | here => exact ⟨.nil, .nil⟩
    | @up0 _ a c _ e' _ hc' hcc =>
      have ha : a < ds.length := by have := lt_of_getElem? hc'; omega
      have hd : ds[a]? = some ds[a] := List.getElem?_eq_getElem ha
      obtain ⟨h1, h2⟩ := ih a c hc' hcc
      rw [tr_descend_self, hi, kid_node hd] at h1
      rw [tr_descend_ne (by decide)] at h2
      exact ⟨by rw [hi]; exact .cons hd h1, h2⟩
    | @up1 _ b c _ _ f' hc' hcc =>
      have hb : b < ds.length := by have := lt_of_getElem? hc'; omega
      have hd : ds[b]? = some ds[b] := List.getElem?_eq_getElem hb
      obtain ⟨h1, h2⟩ := ih b c hc' hcc
      rw [tr_descend_self, hi, kid_node hd] at h2
      rw [tr_descend_ne (by decide)] at h1
      exact ⟨h1, by rw [hi]; exact .cons hd h2⟩

section Relabel
variable {S T : PT} {φS ψS φT ψT : List Nat → List Nat}

/-- **The relabelling maps shuffles to shuffles** (relative form: the part of a
shuffle above `(e, f)` goes to a shuffle of the subtrees above `(α e, β f)`). -/
theorem rel_isSh (hS : IsAut S φS ψS) (hT : IsAut T φT ψT) {ts : List PT} {R : Sh}
    (h : IsSh ts R) : ∀ e f, EPath S e → EPath T f → ts = [sub S e, sub T f] →
      IsSh [sub S (φS e), sub T (φT f)] (rel φS ψS φT ψT e f R) := by
  induction h with
  | leaf hl =>
    intro e f he hf hts; subst hts
    simp only [rel]
    refine IsSh.leaf fun l => ?_
    have h0 : sub S e = .leaf := hl 0
    have h1 : sub T f = .leaf := hl 1
    rcases l with _ | _ | l
    · exact (hS.vert e he).mpr h0
    · exact (hT.vert f hf).mpr h1
    · exact h2_pair _ _ (l + 2) (by omega)
  | @node ts i ds cs hi hlen hch ih =>
    intro e f he hf hts; subst hts
    rcases lt_two_of_node (h2_pair _ _) hi with rfl | rfl
    · have hi' : sub S e = .node ds := hi
      obtain ⟨ds', hd', hl'⟩ := hS.arity he hi'
      simp only [rel]
      refine IsSh.node (ds := ds') hd' (by simp [hlen, hl']) ?_
      intro b c' hb
      obtain ⟨hb, rfl⟩ := rel_node_get_inv hb
      have hy : EPath S (φS e ++ [b]) := epath_snoc.mpr ⟨hS.maps e he, ds', hd', by omega⟩
      obtain ⟨a, ha, hea, hφ, hsrc⟩ := hS.child he hi' hy
      have hca : cs[a]? = some cs[a] := List.getElem?_eq_getElem (by omega)
      simp only [↓reduceIte, hsrc, relL_getD hca]
      have := ih a _ hca (e ++ [a]) f hea hf (by rw [sub_snoc]; rfl)
      rw [hφ, sub_snoc] at this
      exact this
    · have hi' : sub T f = .node ds := hi
      obtain ⟨ds', hd', hl'⟩ := hT.arity hf hi'
      simp only [rel]
      refine IsSh.node (ds := ds') hd' (by simp [hlen, hl']) ?_
      intro b c' hb
      obtain ⟨hb, rfl⟩ := rel_node_get_inv hb
      have hy : EPath T (φT f ++ [b]) := epath_snoc.mpr ⟨hT.maps f hf, ds', hd', by omega⟩
      obtain ⟨a, ha, hfa, hφ, hsrc⟩ := hT.child hf hi' hy
      have hca : cs[a]? = some cs[a] := List.getElem?_eq_getElem (by omega)
      simp only [Nat.one_ne_zero, ↓reduceIte, hsrc, relL_getD hca]
      have := ih a _ hca e (f ++ [a]) he hfa (by rw [sub_snoc]; rfl)
      rw [hφ, sub_snoc] at this
      exact this

/-- **Copies of the relabelled shuffle** (relative form): a copy with output edge
`(e', f')` above `(α e, β f)` in `(α, β)·R` is the image of a copy with output edge
`(e₁, f₁)` above `(e, f)` in `R`, `α (e e₁) = α(e) e'`, `β (f f₁) = β(f) f'`. -/
theorem copy_rel (hS : IsAut S φS ψS) (hT : IsAut T φT ψT) {ts : List PT} {R : Sh}
    (h : IsSh ts R) : ∀ e f, EPath S e → EPath T f → ts = [sub S e, sub T f] →
      ∀ j e' f', Copy (rel φS ψS φT ψT e f R) j e' f' ↔
        ∃ e₁ f₁, Copy R j e₁ f₁ ∧ φS (e ++ e₁) = φS e ++ e' ∧ φT (f ++ f₁) = φT f ++ f' := by
  induction h with
  | leaf hl =>
    intro e f _ _ _ j e' f'
    simp only [rel]
    exact ⟨fun hc => absurd hc not_copy_leaf, fun ⟨_, _, hc, _⟩ => absurd hc not_copy_leaf⟩
  | @node ts i ds cs hi hlen hch ih =>
    intro e f he hf hts j e' f'; subst hts
    have hR : IsSh [sub S e, sub T f] (.node i cs) := .node hi hlen hch
    rcases lt_two_of_node (h2_pair _ _) hi with rfl | rfl
    · have hi' : sub S e = .node ds := hi
      obtain ⟨ds', hd', hl'⟩ := hS.arity he hi'
      simp only [rel]
      constructor
      · intro hc
        cases hc with
        | here => exact ⟨[], [], .here, by simp, by simp⟩
        | @up0 _ b c' _ e'' _ hb hcc =>
          obtain ⟨hb, rfl⟩ := rel_node_get_inv hb
          have hy : EPath S (φS e ++ [b]) := epath_snoc.mpr ⟨hS.maps e he, ds', hd', by omega⟩
          obtain ⟨a, ha, hea, hφ, hsrc⟩ := hS.child he hi' hy
          have hca : cs[a]? = some cs[a] := List.getElem?_eq_getElem (by omega)
          simp only [↓reduceIte, hsrc, relL_getD hca] at hcc
          obtain ⟨e₂, f₁, hc2, h1, h2⟩ :=
            (ih a _ hca (e ++ [a]) f hea hf (by rw [sub_snoc]; rfl) j e'' f').mp hcc
          refine ⟨a :: e₂, f₁, .up0 hca hc2, ?_, h2⟩
          rw [show e ++ a :: e₂ = e ++ [a] ++ e₂ by simp, h1, hφ]; simp
      · rintro ⟨e₁, f₁, hc, h1, h2⟩
        cases hc with
        | here =>
          simp only [List.append_nil] at h1 h2
          have h1' := List.append_cancel_left (h1.symm.trans (List.append_nil _).symm)
          have h2' := List.append_cancel_left (h2.symm.trans (List.append_nil _).symm)
          subst h1' h2'; exact .here
        | @up0 _ a c _ e₂ _ hc' hcc =>
          have ha : a < ds.length := by have := lt_of_getElem? hc'; omega
          obtain ⟨b, hy, hφ, hsrc⟩ := hS.child' he hi' ha
          have hb : b < cs.length := by have := lt_of_epath_snoc hy hd'; omega
          have hea : EPath S (e ++ [a]) := epath_snoc.mpr ⟨he, ds, hi', ha⟩
          have hfull : EPath S (e ++ a :: e₂) :=
            epath_append.mpr ⟨he, (copy_epath hR (.up0 hc' hcc)).1⟩
          obtain ⟨r, hr⟩ := (hS.pre _ _ hea hfull).mpr ⟨e₂, by simp⟩
          have he' : [b] ++ r = e' := by
            apply List.append_cancel_left (as := φS e)
            rw [← List.append_assoc, ← hφ, hr, h1]
          subst he'
          refine .up0 (rel_node_get hb) ?_
          simp only [↓reduceIte, hsrc, relL_getD hc']
          refine (ih a c hc' (e ++ [a]) f hea hf (by rw [sub_snoc]; rfl) j r f').mpr
            ⟨e₂, f₁, hcc, ?_, h2⟩
          rw [List.append_assoc, List.singleton_append]; exact hr.symm
    · have hi' : sub T f = .node ds := hi
      obtain ⟨ds', hd', hl'⟩ := hT.arity hf hi'
      simp only [rel]
      constructor
      · intro hc
        cases hc with
        | here => exact ⟨[], [], .here, by simp, by simp⟩
        | @up1 _ b c' _ _ f'' hb hcc =>
          obtain ⟨hb, rfl⟩ := rel_node_get_inv hb
          have hy : EPath T (φT f ++ [b]) := epath_snoc.mpr ⟨hT.maps f hf, ds', hd', by omega⟩
          obtain ⟨a, ha, hfa, hφ, hsrc⟩ := hT.child hf hi' hy
          have hca : cs[a]? = some cs[a] := List.getElem?_eq_getElem (by omega)
          simp only [Nat.one_ne_zero, ↓reduceIte, hsrc, relL_getD hca] at hcc
          obtain ⟨e₁, f₂, hc2, h1, h2⟩ :=
            (ih a _ hca e (f ++ [a]) he hfa (by rw [sub_snoc]; rfl) j e' f'').mp hcc
          refine ⟨e₁, a :: f₂, .up1 hca hc2, h1, ?_⟩
          rw [show f ++ a :: f₂ = f ++ [a] ++ f₂ by simp, h2, hφ]; simp
      · rintro ⟨e₁, f₁, hc, h1, h2⟩
        cases hc with
        | here =>
          simp only [List.append_nil] at h1 h2
          have h1' := List.append_cancel_left (h1.symm.trans (List.append_nil _).symm)
          have h2' := List.append_cancel_left (h2.symm.trans (List.append_nil _).symm)
          subst h1' h2'; exact .here
        | @up1 _ a c _ _ f₂ hc' hcc =>
          have ha : a < ds.length := by have := lt_of_getElem? hc'; omega
          obtain ⟨b, hy, hφ, hsrc⟩ := hT.child' hf hi' ha
          have hb : b < cs.length := by have := lt_of_epath_snoc hy hd'; omega
          have hfa : EPath T (f ++ [a]) := epath_snoc.mpr ⟨hf, ds, hi', ha⟩
          have hfull : EPath T (f ++ a :: f₂) :=
            epath_append.mpr ⟨hf, (copy_epath hR (.up1 hc' hcc)).2⟩
          obtain ⟨r, hr⟩ := (hT.pre _ _ hfa hfull).mpr ⟨f₂, by simp⟩
          have hf' : [b] ++ r = f' := by
            apply List.append_cancel_left (as := φT f)
            rw [← List.append_assoc, ← hφ, hr, h2]
          subst hf'
          refine .up1 (rel_node_get hb) ?_
          simp only [Nat.one_ne_zero, ↓reduceIte, hsrc, relL_getD hc']
          refine (ih a c hc' e (f ++ [a]) he hfa (by rw [sub_snoc]; rfl) j e' r).mpr
            ⟨e₁, f₂, hcc, h1, ?_⟩
          rw [List.append_assoc, List.singleton_append]; exact hr.symm

/-- `(α, β)·R` is a 2-fold shuffle of `S` and `T`. -/
theorem rel_top_isSh (hS : IsAut S φS ψS) (hT : IsAut T φT ψT) {R : Sh} (hR : IsSh [S, T] R) :
    IsSh [S, T] (rel φS ψS φT ψT [] [] R) := by
  have := rel_isSh hS hT hR [] [] .nil .nil rfl
  rw [hS.nil, hT.nil] at this; exact this

/-- The copies in `(α, β)·R` are the images of the copies in `R`. -/
theorem copy_rel_top (hS : IsAut S φS ψS) (hT : IsAut T φT ψT) {R : Sh} (hR : IsSh [S, T] R)
    {j : Nat} {e' f' : List Nat} :
    Copy (rel φS ψS φT ψT [] [] R) j e' f' ↔ ∃ e₁ f₁, Copy R j e₁ f₁ ∧ φS e₁ = e' ∧ φT f₁ = f' := by
  rw [copy_rel hS hT hR [] [] .nil .nil rfl]
  simp only [List.nil_append, hS.nil, hT.nil]

/-- **Equivariance**, `B_{(α,β)R} = (α × β)(B_R)`. -/
theorem br_rel (hS : IsAut S φS ψS) (hT : IsAut T φT ψT) {R : Sh} (hR : IsSh [S, T] R)
    (x : Pair) : BR S T (rel φS ψS φT ψT [] [] R) x ↔ ∃ y, BR S T R y ∧ (φS y.1, φT y.2) = x := by
  obtain ⟨p', q'⟩ := x
  constructor
  · rintro ⟨hp', hq', a', ha', hc⟩
    obtain ⟨a, f₁, hc1, rfl, rfl⟩ := (copy_rel_top hS hT hR).mp hc
    obtain ⟨hae, hfe⟩ := copy_epath hR hc1
    have hp'e : EPath S p' := epath_of_vpath hp'
    refine ⟨(ψS p', f₁), ⟨hS.symm.vpath hp', ?_, a, ?_, hc1⟩, ?_⟩
    · have := hT.symm.vpath hq'; rw [hT.left f₁ hfe] at this; exact this
    · exact (hS.pre a (ψS p') hae (hS.imaps _ hp'e)).mp (by rw [hS.right _ hp'e]; exact ha')
    · show (φS (ψS p'), φT f₁) = _; rw [hS.right _ hp'e]
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, a, ha, hc⟩, he⟩
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have hae : EPath S a := epath_of_prefix ha (epath_of_vpath hp)
    exact ⟨hS.vpath hp, hT.vpath hq, φS a, (hS.pre _ _ hae (epath_of_vpath hp)).mpr ha,
      (copy_rel_top hS hT hR).mpr ⟨a, q, hc, rfl, rfl⟩⟩

end Relabel

/-! ### 4. The groups `Aut S × Aut T` and `G = Aut V(S) × Aut V(T)` acting on `P` -/

theorem mem_elist_of_vlist {t : PT} {v : List Nat} (h : v ∈ vlist t) : v ∈ elist t :=
  mem_elist.mpr (epath_of_vpath (mem_vlist.mp h))

/-- The cells `V(S) × V(T)` (vertex paths). -/
def cellsV (S T : PT) : List Pair := pairList (vlist S) (vlist T)

theorem mem_cellsV {S T : PT} {x : Pair} : x ∈ cellsV S T ↔ VPath S x.1 ∧ VPath T x.2 := by
  rw [cellsV, mem_pairList, mem_vlist, mem_vlist]

theorem nodup_cellsV (S T : PT) : (cellsV S T).Nodup :=
  nodup_pairList (nodup_vlist T) (nodup_vlist S)

/-- The order of the paper's `P = V(S)^op × V(T)`: `p ≤ q` iff `q.1 ⊑ p.1` in `V(S)`
and `p.2 ⊑ q.2` in `V(T)`. Its order ideals are the sets `B_R`. -/
def ple (p q : Pair) : Bool := pfx q.1 p.1 && pfx p.2 q.2

/-- `G = Aut V(S) × Aut V(T)`. -/
def autG (S T : PT) : FinGroup (List (List Nat) × List (List Nat)) := (autVP S).prod (autVP T)

/-- `Aut S × Aut T` (tree automorphisms). -/
def autTT (S T : PT) : FinGroup (List (List Nat) × List (List Nat)) := (autT S).prod (autT T)

/-- `(α, β)·(v, w) = (α v, β w)` for `(α, β) ∈ G`. -/
def actV (S T : PT) (g : List (List Nat) × List (List Nat)) (x : Pair) : Pair :=
  (app (vlist S) g.1 x.1, app (vlist T) g.2 x.2)

/-- `(α, β)·(v, w) = (α v, β w)` for tree automorphisms `(α, β) ∈ Aut S × Aut T`
(acting on the output edges of the vertices). -/
def actT (S T : PT) (g : List (List Nat) × List (List Nat)) (x : Pair) : Pair :=
  (app (elist S) g.1 x.1, app (elist T) g.2 x.2)

/-- `G` acts on `P = V(S)^op × V(T)` by order automorphisms. -/
def posetV (S T : PT) : PosetAction (autG S T) Pair where
  P := cellsV S T
  le := ple
  act := actV S T
  nodup := nodup_cellsV S T
  maps := fun g hg x hx => by
    obtain ⟨h1, h2⟩ := mem_pairList.mp hg
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    exact mem_pairList.mpr ⟨app_mem (nodup_vlist S) ((mem_autGroup _).mp h1).1 x1,
      app_mem (nodup_vlist T) ((mem_autGroup _).mp h2).1 x2⟩
  act_one := fun x hx => by
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    show (app _ (vlist S) x.1, app _ (vlist T) x.2) = x
    rw [app_self (nodup_vlist S) x1, app_self (nodup_vlist T) x2]
  act_mul := fun g hg h hh x hx => by
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    show (app _ (mulP _ g.1 h.1) x.1, app _ (mulP _ g.2 h.2) x.2) = _
    rw [app_mulP (nodup_vlist S) x1, app_mulP (nodup_vlist T) x2]; rfl
  le_act := fun g hg x hx y hy => by
    obtain ⟨h1, h2⟩ := mem_pairList.mp hg
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    obtain ⟨y1, y2⟩ := mem_pairList.mp hy
    have e1 := ((mem_autGroup (nodup_vlist S)).mp h1).2 _ y1 _ x1
    have e2 := ((mem_autGroup (nodup_vlist T)).mp h2).2 _ x2 _ y2
    simp only [ple, actV]
    rw [e1, e2]

theorem pfx_aut {t : PT} {φ ψ : List Nat → List Nat} (h : IsAut t φ ψ) {a b : List Nat}
    (ha : EPath t a) (hb : EPath t b) : pfx (φ a) (φ b) = pfx a b :=
  Bool.eq_iff_iff.mpr (by rw [pfx_iff, pfx_iff]; exact h.pre a b ha hb)

/-- `Aut S × Aut T` acts on `P = V(S)^op × V(T)` by order automorphisms. -/
def posetT (S T : PT) : PosetAction (autTT S T) Pair where
  P := cellsV S T
  le := ple
  act := actT S T
  nodup := nodup_cellsV S T
  maps := fun g hg x hx => by
    obtain ⟨h1, h2⟩ := mem_pairList.mp hg
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    exact mem_pairList.mpr ⟨mem_vlist.mpr ((isAut_of_mem h1).vpath (mem_vlist.mp x1)),
      mem_vlist.mpr ((isAut_of_mem h2).vpath (mem_vlist.mp x2))⟩
  act_one := fun x hx => by
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    show (app _ (elist S) x.1, app _ (elist T) x.2) = x
    rw [app_self (nodup_elist S) (mem_elist_of_vlist x1),
      app_self (nodup_elist T) (mem_elist_of_vlist x2)]
  act_mul := fun g hg h hh x hx => by
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    show (app _ (mulP _ g.1 h.1) x.1, app _ (mulP _ g.2 h.2) x.2) = _
    rw [app_mulP (nodup_elist S) (mem_elist_of_vlist x1),
      app_mulP (nodup_elist T) (mem_elist_of_vlist x2)]; rfl
  le_act := fun g hg x hx y hy => by
    obtain ⟨h1, h2⟩ := mem_pairList.mp hg
    obtain ⟨x1, x2⟩ := mem_pairList.mp hx
    obtain ⟨y1, y2⟩ := mem_pairList.mp hy
    simp only [ple, actT]
    rw [pfx_aut (isAut_of_mem h1) (epath_of_vpath (mem_vlist.mp y1))
        (epath_of_vpath (mem_vlist.mp x1)),
      pfx_aut (isAut_of_mem h2) (epath_of_vpath (mem_vlist.mp x2))
        (epath_of_vpath (mem_vlist.mp y2))]

/-- The vertex automorphism induced by a tree automorphism. -/
def res (t : PT) (g : List (List Nat)) : List (List Nat) := (vlist t).map (app (elist t) g)

theorem app_res {t : PT} {g : List (List Nat)} {v : List Nat} (hv : v ∈ vlist t) :
    app (vlist t) (res t g) v = app (elist t) g v := app_map (nodup_vlist t) hv

theorem res_mem {t : PT} {g : List (List Nat)} (hg : g ∈ (autT t).elems) :
    res t g ∈ (autVP t).elems := by
  have hA := isAut_of_mem hg
  refine (mem_autGroup (nodup_vlist t)).mpr ⟨map_perm (nodup_vlist t)
    (fun v hv => mem_vlist.mpr (hA.vpath (mem_vlist.mp hv)))
    (fun a ha b hb e => hA.inj (epath_of_vpath (mem_vlist.mp ha))
      (epath_of_vpath (mem_vlist.mp hb)) e), fun a ha b hb => ?_⟩
  rw [app_res ha, app_res hb]
  exact pfx_aut hA (epath_of_vpath (mem_vlist.mp ha)) (epath_of_vpath (mem_vlist.mp hb))

/-! ### 5. Shuffles versus ideals of `P`: transport of orbits and fixed points -/

section Transport
variable (S T : PT)

open Classical in
/-- `R ↦ B_R`, listed as a sublist of the cells. -/
noncomputable def bset (R : Sh) : List Pair := (cellsV S T).filter fun x => @decide (BR S T R x) (Classical.propDecidable _)

variable {S T}

theorem br_cells {R : Sh} (hR : IsSh [S, T] R) {x : Pair} (hx : BR S T R x) : x ∈ cellsV S T :=
  mem_cellsV.mpr (((reticulo S T).1 R hR).sub x hx)

theorem mem_bset {R : Sh} (hR : IsSh [S, T] R) {x : Pair} : x ∈ bset S T R ↔ BR S T R x := by
  unfold bset
  rw [List.mem_filter]
  simp only [@decide_eq_true_iff _ (Classical.propDecidable _)]
  exact ⟨fun h => h.2, fun h => ⟨br_cells hR h, h⟩⟩

theorem bset_mem {R : Sh} (hR : IsSh [S, T] R) : bset S T R ∈ ideals (cellsV S T) ple := by
  refine mem_ideals.mpr ⟨List.filter_sublist, fun x hx y hy hle => ?_⟩
  have hI := (reticulo S T).1 R hR
  have hx' := (mem_bset hR).mp hx
  obtain ⟨y1, y2⟩ := mem_cellsV.mp hy
  simp only [ple, Bool.and_eq_true, pfx_iff] at hle
  have h1 : BR S T R (y.1, x.2) := hI.upS x.1 x.2 y.1 hx' y1 hle.1
  exact (mem_bset hR).mpr (hI.downT y.1 x.2 y.2 h1 y2 hle.2)

theorem bset_inj {R R' : Sh} (hR : IsSh [S, T] R) (hR' : IsSh [S, T] R')
    (e : bset S T R = bset S T R') : R = R' :=
  (reticulo S T).2.1 R R' hR hR' fun x => by rw [← mem_bset hR, ← mem_bset hR', e]

theorem bset_surj {A : List Pair} (hA : A ∈ ideals (cellsV S T) ple) :
    ∃ R, IsSh [S, T] R ∧ bset S T R = A := by
  obtain ⟨hs, hI⟩ := mem_ideals.mp hA
  have hB : Dendro.IsIdeal S T (fun x => x ∈ A) :=
    { sub := fun x hx => mem_cellsV.mp (hs.subset hx)
      upS := fun p q p' h hp' hpp => hI (p, q) h (p', q)
        (mem_cellsV.mpr ⟨hp', (mem_cellsV.mp (hs.subset h)).2⟩)
        (by simp [ple, pfx_iff, hpp])
      downT := fun p q q' h hq' hqq => hI (p, q) h (p, q')
        (mem_cellsV.mpr ⟨(mem_cellsV.mp (hs.subset h)).1, hq'⟩)
        (by simp [ple, pfx_iff, hqq]) }
  obtain ⟨R, hR, hRB⟩ := (reticulo S T).2.2 _ hB
  exact ⟨R, hR, eq_of_mem_iff List.filter_sublist hs (nodup_cellsV S T) fun x => by
    rw [mem_bset hR, hRB]⟩

variable (S T) in
open Classical in
/-- The inverse of `R ↦ B_R` (Thm. reticulo): the shuffle with a given ideal. -/
noncomputable def shOf (A : List Pair) : Sh :=
  if h : ∃ R, IsSh [S, T] R ∧ bset S T R = A then Classical.choose h else .leaf

theorem shOf_spec {A : List Pair} (hA : A ∈ ideals (cellsV S T) ple) :
    IsSh [S, T] (shOf S T A) ∧ bset S T (shOf S T A) = A := by
  have h := bset_surj hA
  rw [shOf, dite_eq_left_of_eq_true (eq_true h)]; exact Classical.choose_spec h

theorem shOf_bset {R : Sh} (hR : IsSh [S, T] R) : shOf S T (bset S T R) = R :=
  bset_inj (shOf_spec (bset_mem hR)).1 hR (shOf_spec (bset_mem hR)).2

/-! Any action on shuffles that corresponds, under `R ↦ B_R`, to an action on `P`
by order automorphisms has the orbits and fixed points of the latter. -/

variable {G : Type} {Γ : FinGroup G} (X : PosetAction Γ Pair) (ract : G → Sh → Sh)

variable (S T) in
/-- Equivariance of `R ↦ B_R`: the hypothesis of the transport theorems. -/
def Equivariant : Prop :=
  X.P = cellsV S T ∧ X.le = ple ∧ ∀ g ∈ Γ.elems, ∀ R, IsSh [S, T] R →
    IsSh [S, T] (ract g R) ∧ bset S T (ract g R) = X.actSet g (bset S T R)

variable {X ract}

theorem Equivariant.ideals_eq (h : Equivariant S T X ract) :
    ideals X.P X.le = ideals (cellsV S T) ple := by rw [h.1, h.2.1]

/-- Orbits correspond. -/
theorem Equivariant.orbit_iff (h : Equivariant S T X ract) {R R' : Sh} (hR : IsSh [S, T] R)
    (hR' : IsSh [S, T] R') :
    (∃ g ∈ Γ.elems, ract g R = R') ↔ ∃ g ∈ Γ.elems, X.actSet g (bset S T R) = bset S T R' := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, ((h.2.2 g hg R hR).2).symm⟩
  · rintro ⟨g, hg, e⟩
    exact ⟨g, hg, bset_inj (h.2.2 g hg R hR).1 hR' (by rw [(h.2.2 g hg R hR).2, e])⟩

/-- Fixed points correspond. -/
theorem Equivariant.fix_iff (h : Equivariant S T X ract) {g : G} (hg : g ∈ Γ.elems) {R : Sh}
    (hR : IsSh [S, T] R) : ract g R = R ↔ X.actSet g (bset S T R) = bset S T R := by
  constructor
  · intro e; rw [← (h.2.2 g hg R hR).2, e]
  · intro e; exact bset_inj (h.2.2 g hg R hR).1 hR (by rw [(h.2.2 g hg R hR).2, e])

/-- **`|Fix(g)| = |J(P/⟨g⟩)|` on shuffles**: the shuffles fixed by `g` are listed,
without repetitions, by a list of length `|J(P/⟨g⟩)|`. -/
theorem Equivariant.fix_count (h : Equivariant S T X ract) {g : G} (hg : g ∈ Γ.elems) :
    ∃ F : List Sh, F.Nodup ∧ (∀ R, R ∈ F ↔ IsSh [S, T] R ∧ ract g R = R) ∧
      F.length = (ideals (X.quot g) (quotLe X.le)).length := by
  have hJ := h.ideals_eq
  refine ⟨((ideals X.P X.le).filter fun A => X.actSet g A == A).map (shOf S T), ?_, ?_, ?_⟩
  · refine Dendro.nodup_map_on ((nodup_ideals X.nodup X.le).filter _) fun A hA B hB e => ?_
    have hA' : A ∈ ideals (cellsV S T) ple := hJ ▸ (List.mem_filter.mp hA).1
    have hB' : B ∈ ideals (cellsV S T) ple := hJ ▸ (List.mem_filter.mp hB).1
    rw [← (shOf_spec hA').2, ← (shOf_spec hB').2, e]
  · intro R
    rw [List.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨hA, hfix⟩ := List.mem_filter.mp hA
      have hA' : A ∈ ideals (cellsV S T) ple := hJ ▸ hA
      obtain ⟨hs, hb⟩ := shOf_spec hA'
      refine ⟨hs, (h.fix_iff hg hs).mpr ?_⟩
      rw [hb]; exact beq_iff_eq.mp hfix
    · rintro ⟨hR, hfix⟩
      refine ⟨bset S T R, List.mem_filter.mpr ⟨hJ ▸ bset_mem hR, ?_⟩, shOf_bset hR⟩
      exact beq_iff_eq.mpr ((h.fix_iff hg hR).mp hfix)
  · rw [List.length_map]
    exact PosetAction.fixCount_eq_quot (X := X) hg

/-- **Burnside for shuffles.** A list of shuffles containing exactly one shuffle of
each orbit has length `(1/|Γ|) Σ_{g ∈ Γ} |J(P/⟨g⟩)|`. -/
theorem Equivariant.orbit_count (h : Equivariant S T X ract) :
    ∃ Reps : List Sh, (∀ R ∈ Reps, IsSh [S, T] R) ∧
      (∀ R, IsSh [S, T] R → ∃ R₀ ∈ Reps, ∃ g ∈ Γ.elems, ract g R₀ = R) ∧
      Reps.Pairwise (fun R R' => ¬ ∃ g ∈ Γ.elems, ract g R = R') ∧
      Γ.elems.length * Reps.length =
        (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum ∧
      Reps.length =
        (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum / Γ.elems.length := by
  have hJ := h.ideals_eq
  obtain ⟨hsub, hpw, hcov⟩ := orbitReps_spec X.idealAction
  change orbitReps Γ.elems X.actSet (ideals X.P X.le) ⊆ ideals X.P X.le at hsub
  change ∀ y ∈ ideals X.P X.le, ∃ r ∈ orbitReps Γ.elems X.actSet (ideals X.P X.le),
    inOrb Γ.elems X.actSet r y = true at hcov
  change (orbitReps Γ.elems X.actSet (ideals X.P X.le)).Pairwise
    (fun r r' => inOrb Γ.elems X.actSet r r' = false) at hpw
  refine ⟨(orbitReps Γ.elems X.actSet (ideals X.P X.le)).map (shOf S T), ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hR
    exact (shOf_spec (hJ ▸ hsub hA)).1
  · intro R hR
    obtain ⟨r, hr, hin⟩ := hcov _ (hJ ▸ bset_mem hR)
    obtain ⟨g, hg, e⟩ := inOrb_iff.mp hin
    obtain ⟨hs, hb⟩ := shOf_spec (hJ ▸ hsub hr)
    refine ⟨shOf S T r, List.mem_map.mpr ⟨r, hr, rfl⟩, g, hg, ?_⟩
    exact bset_inj (h.2.2 g hg _ hs).1 hR (by rw [(h.2.2 g hg _ hs).2, hb, e])
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {r r'} hr hr' hno => ?_
    rintro ⟨g, hg, e⟩
    obtain ⟨hs, hb⟩ := shOf_spec (hJ ▸ hsub hr)
    obtain ⟨_, hb'⟩ := shOf_spec (hJ ▸ hsub hr')
    have : X.actSet g r = r' := by rw [← hb, ← (h.2.2 g hg _ hs).2, e, hb']
    have hin : inOrb Γ.elems X.actSet r r' = true := inOrb_iff.mpr ⟨g, hg, this⟩
    rw [hno] at hin; cases hin
  · rw [List.length_map]; exact X.burnside_quot
  · rw [List.length_map]; exact X.orbitCount_eq_div

end Transport

/-! ### 6. The two actions on shuffles -/

section Actions
variable {S T : PT}

/-- **The relabelling action of `Aut S × Aut T` on shuffles**: `(α, β)·R` replaces
every edge `(e, f)` of `R` by `(α e, β f)` (`rel` applied to the edge maps). -/
def tact (S T : PT) (g : List (List Nat) × List (List Nat)) (R : Sh) : Sh :=
  rel (app (elist S) g.1) (app (elist S) (invP (elist S) g.1))
    (app (elist T) g.2) (app (elist T) (invP (elist T) g.2)) [] [] R

theorem isAut_pair {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems) :
    IsAut S (app (elist S) g.1) (app (elist S) (invP (elist S) g.1)) ∧
    IsAut T (app (elist T) g.2) (app (elist T) (invP (elist T) g.2)) :=
  ⟨isAut_of_mem (mem_pairList.mp hg).1, isAut_of_mem (mem_pairList.mp hg).2⟩

/-- (2) `(α, β)·R` is a shuffle. -/
theorem tact_isSh {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems) {R : Sh}
    (hR : IsSh [S, T] R) : IsSh [S, T] (tact S T g R) :=
  rel_top_isSh (isAut_pair hg).1 (isAut_pair hg).2 hR

/-- (3) **Equivariance** `B_{(α,β)R} = (α × β)(B_R)`. -/
theorem br_tact {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems) {R : Sh}
    (hR : IsSh [S, T] R) (x : Pair) :
    BR S T (tact S T g R) x ↔ ∃ y, BR S T R y ∧ actT S T g y = x :=
  br_rel (isAut_pair hg).1 (isAut_pair hg).2 hR x

theorem bset_tact {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems) {R : Sh}
    (hR : IsSh [S, T] R) : bset S T (tact S T g R) = (posetT S T).actSet g (bset S T R) := by
  refine eq_of_mem_iff List.filter_sublist ((posetT S T).actSet_sublist g _) (nodup_cellsV S T)
    fun x => ?_
  rw [mem_bset (tact_isSh hg hR), br_tact hg hR, PosetAction.mem_actSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(posetT S T).maps g hg y (br_cells hR hy), y, (mem_bset hR).mpr hy, rfl⟩
  · rintro ⟨_, y, hy, rfl⟩; exact ⟨y, (mem_bset hR).mp hy, rfl⟩

theorem equivariant_tact : Equivariant S T (posetT S T) (tact S T) :=
  ⟨rfl, rfl, fun _ hg _ hR => ⟨tact_isSh hg hR, bset_tact hg hR⟩⟩

/-- (2) `tact` is a group action on the shuffles: the identity acts trivially... -/
theorem tact_one {R : Sh} (hR : IsSh [S, T] R) : tact S T (autTT S T).one R = R :=
  bset_inj (tact_isSh (autTT S T).one_mem hR) hR (by
    rw [bset_tact (autTT S T).one_mem hR]
    exact (posetT S T).idealAction.act_one _ (bset_mem hR))

/-- ... and `(gh)·R = g·(h·R)`. -/
theorem tact_mul {g h : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems)
    (hh : h ∈ (autTT S T).elems) {R : Sh} (hR : IsSh [S, T] R) :
    tact S T ((autTT S T).mul g h) R = tact S T g (tact S T h R) := by
  have hgh := (autTT S T).mul_mem g hg h hh
  refine bset_inj (tact_isSh hgh hR) (tact_isSh hg (tact_isSh hh hR)) ?_
  rw [bset_tact hgh hR, bset_tact hg (tact_isSh hh hR), bset_tact hh hR]
  exact (posetT S T).idealAction.act_mul g hg h hh _ (bset_mem hR)

/-- **The action of `G = Aut V(S) × Aut V(T)` on shuffles through Thm. reticulo**:
`g·R` is the shuffle whose ideal is `g(B_R)`. -/
noncomputable def vact (S T : PT) (g : List (List Nat) × List (List Nat)) (R : Sh) : Sh :=
  shOf S T ((posetV S T).actSet g (bset S T R))

theorem vact_spec {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autG S T).elems) {R : Sh}
    (hR : IsSh [S, T] R) :
    IsSh [S, T] (vact S T g R) ∧ bset S T (vact S T g R) = (posetV S T).actSet g (bset S T R) :=
  shOf_spec ((posetV S T).idealAction.stable g hg _ (bset_mem hR))

theorem equivariant_vact : Equivariant S T (posetV S T) (vact S T) :=
  ⟨rfl, rfl, fun _ hg _ hR => vact_spec hg hR⟩

/-- `B_{gR} = g(B_R)` for `g ∈ G`. -/
theorem br_vact {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autG S T).elems) {R : Sh}
    (hR : IsSh [S, T] R) (x : Pair) :
    BR S T (vact S T g R) x ↔ ∃ y, BR S T R y ∧ actV S T g y = x := by
  rw [← mem_bset (vact_spec hg hR).1, (vact_spec hg hR).2, PosetAction.mem_actSet]
  constructor
  · rintro ⟨_, y, hy, rfl⟩; exact ⟨y, (mem_bset hR).mp hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(posetV S T).maps g hg y (br_cells hR hy), y, (mem_bset hR).mpr hy, rfl⟩

theorem vact_one {R : Sh} (hR : IsSh [S, T] R) : vact S T (autG S T).one R = R :=
  bset_inj (vact_spec (autG S T).one_mem hR).1 hR (by
    rw [(vact_spec (autG S T).one_mem hR).2]
    exact (posetV S T).idealAction.act_one _ (bset_mem hR))

theorem vact_mul {g h : List (List Nat) × List (List Nat)} (hg : g ∈ (autG S T).elems)
    (hh : h ∈ (autG S T).elems) {R : Sh} (hR : IsSh [S, T] R) :
    vact S T ((autG S T).mul g h) R = vact S T g (vact S T h R) := by
  have hgh := (autG S T).mul_mem g hg h hh
  have h1 := vact_spec hh hR
  refine bset_inj (vact_spec hgh hR).1 (vact_spec hg h1.1).1 ?_
  rw [(vact_spec hgh hR).2, (vact_spec hg h1.1).2, h1.2]
  exact (posetV S T).idealAction.act_mul g hg h hh _ (bset_mem hR)

/-- The image of `(α, β) ∈ Aut S × Aut T` in `G`. -/
def resP (S T : PT) (g : List (List Nat) × List (List Nat)) : List (List Nat) × List (List Nat) :=
  (res S g.1, res T g.2)

theorem resP_mem {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems) :
    resP S T g ∈ (autG S T).elems :=
  mem_pairList.mpr ⟨res_mem (mem_pairList.mp hg).1, res_mem (mem_pairList.mp hg).2⟩

/-- **Tree automorphisms act through their image in `G`**: relabelling a shuffle by
`(α, β) ∈ Aut S × Aut T` is the action, through Thm. reticulo, of the induced
vertex automorphisms. -/
theorem tact_eq_vact {g : List (List Nat) × List (List Nat)} (hg : g ∈ (autTT S T).elems)
    {R : Sh} (hR : IsSh [S, T] R) : tact S T g R = vact S T (resP S T g) R := by
  have hv := vact_spec (resP_mem hg) hR
  refine bset_inj (tact_isSh hg hR) hv.1 ?_
  rw [bset_tact hg hR, hv.2]
  refine eq_of_mem_iff ((posetT S T).actSet_sublist g _) ((posetV S T).actSet_sublist _ _)
    (nodup_cellsV S T) fun x => ?_
  rw [PosetAction.mem_actSet, PosetAction.mem_actSet]
  have key : ∀ y ∈ bset S T R, actT S T g y = actV S T (resP S T g) y := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_pairList.mp (br_cells hR ((mem_bset hR).mp hy))
    simp only [actT, actV, resP, app_res y1, app_res y2]
  constructor
  · rintro ⟨hx, y, hy, rfl⟩; exact ⟨hx, y, hy, (key y hy).symm⟩
  · rintro ⟨hx, y, hy, rfl⟩; exact ⟨hx, y, hy, key y hy⟩

end Actions

/-! ### 7. `prop:burnside` on shuffles as trees -/

/-- **Proposition `prop:burnside`, dendroidal form.** Let `P = V(S)^op × V(T)` and
`G = Aut V(S) × Aut V(T)`, acting on the 2-fold shuffles of `S` and `T` (as trees)
through Thm. reticulo (`vact`; for `(α, β) ∈ Aut S × Aut T` this is the relabelling,
`tact_eq_vact`). A list of shuffles with exactly one shuffle in each `G`-orbit has
length `(1/|G|) Σ_{g ∈ G} |J(P/⟨g⟩)|`. -/
theorem prop_burnside_dendroidal (S T : PT) :
    ∃ Reps : List Sh, (∀ R ∈ Reps, IsSh [S, T] R) ∧
      (∀ R, IsSh [S, T] R → ∃ R₀ ∈ Reps, ∃ g ∈ (autG S T).elems, vact S T g R₀ = R) ∧
      Reps.Pairwise (fun R R' => ¬ ∃ g ∈ (autG S T).elems, vact S T g R = R') ∧
      Reps.length =
        ((autG S T).elems.map fun g => (ideals ((posetV S T).quot g) (quotLe ple)).length).sum /
          ((autVP S).elems.length * (autVP T).elems.length) := by
  obtain ⟨Reps, h1, h2, h3, _, h5⟩ := (equivariant_vact (S := S) (T := T)).orbit_count
  refine ⟨Reps, h1, h2, h3, ?_⟩
  rw [h5, ← _root_.FinGroup.length_prod]; rfl

/-- **`|Fix(g)| = |J(P/⟨g⟩)|` on shuffles as trees**, for `g ∈ G`. -/
theorem fix_shuffles_dendroidal (S T : PT) {g : List (List Nat) × List (List Nat)}
    (hg : g ∈ (autG S T).elems) :
    ∃ F : List Sh, F.Nodup ∧ (∀ R, R ∈ F ↔ IsSh [S, T] R ∧ vact S T g R = R) ∧
      F.length = (ideals ((posetV S T).quot g) (quotLe ple)).length :=
  (equivariant_vact (S := S) (T := T)).fix_count hg

/-- **Burnside for the relabelling action of the tree automorphisms.** With
`Aut S × Aut T` relabelling shuffles (`tact`), a list with exactly one shuffle in
each orbit has length `(1/(|Aut S| |Aut T|)) Σ_γ |J(P/⟨γ⟩)|` (`γ` acting on `P`
through its image in `G`). For reduced trees `Aut S × Aut T → G` is a bijection
(Cor. 4.5 of [HM], not formalised) and this is `prop_burnside_dendroidal`. -/
theorem burnside_relabel (S T : PT) :
    ∃ Reps : List Sh, (∀ R ∈ Reps, IsSh [S, T] R) ∧
      (∀ R, IsSh [S, T] R → ∃ R₀ ∈ Reps, ∃ g ∈ (autTT S T).elems, tact S T g R₀ = R) ∧
      Reps.Pairwise (fun R R' => ¬ ∃ g ∈ (autTT S T).elems, tact S T g R = R') ∧
      Reps.length =
        ((autTT S T).elems.map fun g => (ideals ((posetT S T).quot g) (quotLe ple)).length).sum /
          ((autT S).elems.length * (autT T).elems.length) := by
  obtain ⟨Reps, h1, h2, h3, _, h5⟩ := (equivariant_tact (S := S) (T := T)).orbit_count
  refine ⟨Reps, h1, h2, h3, ?_⟩
  rw [h5, ← _root_.FinGroup.length_prod]; rfl

/-- `|Fix(γ)| = |J(P/⟨γ⟩)|` for the relabelling action of `γ ∈ Aut S × Aut T`. -/
theorem fix_relabel (S T : PT) {g : List (List Nat) × List (List Nat)}
    (hg : g ∈ (autTT S T).elems) :
    ∃ F : List Sh, F.Nodup ∧ (∀ R, R ∈ F ↔ IsSh [S, T] R ∧ tact S T g R = R) ∧
      F.length = (ideals ((posetT S T).quot g) (quotLe ple)).length :=
  (equivariant_tact (S := S) (T := T)).fix_count hg

/-! ### 8. Sanity checks (`native_decide`, examples only)

`St₂ = C₂[C₁, C₁]` and `X = C₂[C₁, C₂]` have the same poset of vertices. Every
tree automorphism of `X` fixes its vertices (it can only swap the two leaves above
the vertex `C₂`), so `Aut X × Aut X` acts trivially on the `50` shuffles, while the
relabelling action of `Aut St₂ × Aut St₂` has the `22` orbits of the paper's table. -/

/-- Number of orbits of `act` on `L`, by brute force (first element of each orbit). -/
def orbitsBy {G : Type} (gs : List G) (act : G → Sh → Sh) (L : List Sh) : Nat :=
  ((List.range L.length).filter fun i =>
    !((L.take i).any fun R' => gs.any fun g => act g R' == L.getD i .leaf)).length

def exC1 : PT := .node [.leaf]

def exSt2 : PT := .node [exC1, exC1]

def exX : PT := .node [exC1, .node [.leaf, .leaf]]

example : (autT exSt2).elems.length = 2 ∧ (autVP exSt2).elems.length = 2 := by native_decide

example : (autT exX).elems.length = 2 ∧ (autVP exX).elems.length = 2 := by native_decide

example : (autT exX).elems.all (fun g => res exX g == vlist exX) = true := by native_decide

example : (allSh [exSt2, exSt2]).length = 50 ∧ (allSh [exX, exX]).length = 50 := by native_decide

example : orbitsBy (autTT exSt2 exSt2).elems (tact exSt2 exSt2) (allSh [exSt2, exSt2]) = 22 := by
  native_decide

example : orbitsBy (autTT exX exX).elems (tact exX exX) (allSh [exX, exX]) = 50 := by
  native_decide

end ShuffleBurnsideDendroidal
