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

namespace ShuffleDendroidal

namespace KLattice

/-! ## Part 1: greedy systems -/

/-- Reflexive-transitive closure of `step`, adding steps on the right. -/
inductive Le {α : Type} (step : α → α → Prop) : α → α → Prop
  | refl (a : α) : Le step a a
  | tail {a b c : α} : Le step a b → step b c → Le step a c

theorem Le.trans {α : Type} {step : α → α → Prop} {a b c : α}
    (h₁ : Le step a b) (h₂ : Le step b c) : Le step a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hs ih => exact Le.tail ih hs

structure GreedySystem (α G : Type) where
  inv : α → G → Prop
  step : α → α → Prop
  rank : α → Nat
  step_rank : ∀ {a b : α}, step a b → rank a < rank b
  step_mono : ∀ {a b : α} {g : G}, step a b → inv a g → inv b g
  step_strict : ∀ {a b : α}, step a b → ∃ g, inv b g ∧ ¬ inv a g
  greedy : List α → α
  greedy_cover : ∀ (L : List α) (a : α) (g : G), a ∈ L → inv a g → inv (greedy L) g
  greedy_descent : ∀ (L : List α) (R : α),
    (∀ a ∈ L, ∀ g, inv a g → inv R g) → R ≠ greedy L →
    ∃ R₀, step R₀ R ∧ ∀ a ∈ L, ∀ g, inv a g → inv R₀ g

namespace GreedySystem

variable {α G : Type} (S : GreedySystem α G)

/-- The order: reflexive-transitive closure of the ascending exchanges. -/
def le (a b : α) : Prop := Le S.step a b

theorem le_mono {a b : α} (h : S.le a b) : ∀ g, S.inv a g → S.inv b g := by
  intro g hg
  induction h with
  | refl => exact hg
  | tail _ hs ih => exact S.step_mono hs ih

theorem le_strict {a b : α} (h : S.le a b) (hne : a ≠ b) :
    ∃ g, S.inv b g ∧ ¬ S.inv a g := by
  cases h with
  | refl => exact absurd rfl hne
  | tail h₁ hs =>
    obtain ⟨g, hb, hc⟩ := S.step_strict hs
    exact ⟨g, hb, fun ha => hc (S.le_mono h₁ g ha)⟩

theorem le_antisymm {a b : α} (h₁ : S.le a b) (h₂ : S.le b a) : a = b := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨g, hb, ha⟩ := S.le_strict h₁ hne
  exact ha (S.le_mono h₂ g hb)

/-- Descent: `greedy L` is below every element whose inversion set
contains the union of those of `L`. Induction on the potential. -/
theorem greedy_le (L : List α) :
    ∀ R : α, (∀ a ∈ L, ∀ g, S.inv a g → S.inv R g) → S.le (S.greedy L) R := by
  have key : ∀ n : Nat, ∀ R : α, S.rank R < n →
      (∀ a ∈ L, ∀ g, S.inv a g → S.inv R g) → S.le (S.greedy L) R := by
    intro n
    induction n with
    | zero => intro R h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro R hR hX
      by_cases hg : R = S.greedy L
      · rw [hg]; exact Le.refl _
      · obtain ⟨R₀, hs, hX₀⟩ := S.greedy_descent L R hX hg
        have h₀ : S.rank R₀ < n := Nat.lt_of_lt_of_le (S.step_rank hs) (Nat.le_of_lt_succ hR)
        exact Le.tail (ih R₀ h₀ hX₀) hs
  intro R hX
  exact key (S.rank R + 1) R (Nat.lt_succ_self _) hX

theorem greedy_single (a : α) : S.greedy [a] = a := by
  have h₁ : S.le (S.greedy [a]) a :=
    S.greedy_le [a] a (fun b hb g hg => by
      rw [List.mem_singleton] at hb; rw [hb] at hg; exact hg)
  apply Classical.byContradiction
  intro hne
  obtain ⟨g, ha, hn⟩ := S.le_strict h₁ hne
  exact hn (S.greedy_cover [a] a g (List.mem_singleton.mpr rfl) ha)

/-- The order is inclusion of inversion sets. -/
theorem le_iff_subset (a b : α) : S.le a b ↔ ∀ g, S.inv a g → S.inv b g := by
  constructor
  · exact S.le_mono
  · intro h
    have := S.greedy_le [a] b (fun c hc g hg => by
      rw [List.mem_singleton] at hc; rw [hc] at hg; exact h g hg)
    rw [S.greedy_single] at this
    exact this

/-- `greedy L` is the least upper bound of the elements of `L`. -/
theorem greedy_isLUB (L : List α) :
    (∀ a ∈ L, S.le a (S.greedy L)) ∧
    ∀ u, (∀ a ∈ L, S.le a u) → S.le (S.greedy L) u := by
  constructor
  · intro a ha
    exact (S.le_iff_subset a _).mpr (fun g hg => S.greedy_cover L a g ha hg)
  · intro u hu
    exact S.greedy_le L u (fun a ha g hg => S.le_mono (hu a ha) g hg)

theorem greedy_nil_le (u : α) : S.le (S.greedy []) u :=
  (S.greedy_isLUB []).2 u (fun _ h => absurd h (List.not_mem_nil))

theorem exists_join (a b : α) :
    ∃ j, S.le a j ∧ S.le b j ∧ ∀ u, S.le a u → S.le b u → S.le j u := by
  refine ⟨S.greedy [a, b], ?_, ?_, ?_⟩
  · exact (S.greedy_isLUB [a, b]).1 a (by simp)
  · exact (S.greedy_isLUB [a, b]).1 b (by simp)
  · intro u ha hb
    exact (S.greedy_isLUB [a, b]).2 u (fun c hc => by
      simp at hc
      rcases hc with hc | hc <;> (rw [hc]; assumption))

/-- Filtering a list by a predicate, classically. -/
theorem exists_filter (P : α → Prop) :
    ∀ U : List α, ∃ F : List α, ∀ x, x ∈ F ↔ x ∈ U ∧ P x := by
  intro U
  induction U with
  | nil => exact ⟨[], fun x => by simp⟩
  | cons y U ih =>
    obtain ⟨F, hF⟩ := ih
    by_cases hy : P y
    · refine ⟨y :: F, fun x => ?_⟩
      simp only [List.mem_cons, hF]
      constructor
      · rintro (rfl | ⟨h₁, h₂⟩)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr h₁, h₂⟩
      · rintro ⟨rfl | h₁, h₂⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h₁, h₂⟩
    · refine ⟨F, fun x => ?_⟩
      simp only [List.mem_cons, hF]
      constructor
      · rintro ⟨h₁, h₂⟩; exact ⟨Or.inr h₁, h₂⟩
      · rintro ⟨rfl | h₁, h₂⟩
        · exact absurd h₂ hy
        · exact ⟨h₁, h₂⟩

/-- With a finite list of all elements, meets exist: the meet of `a` and
`b` is the join of the list of their common lower bounds. -/
theorem exists_meet (U : List α) (hU : ∀ x, x ∈ U) (a b : α) :
    ∃ m, S.le m a ∧ S.le m b ∧ ∀ x, S.le x a → S.le x b → S.le x m := by
  obtain ⟨F, hF⟩ := exists_filter (fun x => S.le x a ∧ S.le x b) U
  refine ⟨S.greedy F, ?_, ?_, ?_⟩
  · exact (S.greedy_isLUB F).2 a (fun c hc => ((hF c).1 hc).2.1)
  · exact (S.greedy_isLUB F).2 b (fun c hc => ((hF c).1 hc).2.2)
  · intro x hxa hxb
    exact (S.greedy_isLUB F).1 x ((hF x).2 ⟨hU x, hxa, hxb⟩)

/-- The exchange order of a finite greedy system is a lattice. -/
theorem isLattice (U : List α) (hU : ∀ x, x ∈ U) (a b : α) :
    (∃ j, S.le a j ∧ S.le b j ∧ ∀ u, S.le a u → S.le b u → S.le j u) ∧
    (∃ m, S.le m a ∧ S.le m b ∧ ∀ x, S.le x a → S.le x b → S.le x m) :=
  ⟨S.exists_join a b, S.exists_meet U hU a b⟩

end GreedySystem

/-! ## Part 2: k-fold shuffles of stump-free trees -/

/-- Trees with leaves: `leaf` is a bare edge (η), `node cs` a vertex with
inputs `cs`. Stump-free means `node []` does not occur. -/
inductive PT where
  | leaf : PT
  | node : List PT → PT
  deriving BEq, Repr, Inhabited

/-- k-fold shuffles: `leaf`, or a copy of the root of the current subtree of
the `i`-th tree with the shuffles above its inputs. -/
inductive Sh where
  | leaf : Sh
  | node : Nat → List Sh → Sh
  deriving BEq, Repr, Inhabited

abbrev Letter := Nat × List Nat

mutual
def PT.size : PT → Nat
  | .leaf => 0
  | .node cs => 1 + PT.sizeL cs
def PT.sizeL : List PT → Nat
  | [] => 0
  | c :: cs => c.size + PT.sizeL cs
end

def prodLists {β : Type} : List (List β) → List (List β)
  | [] => [[]]
  | xs :: rest => xs.flatMap (fun x => (prodLists rest).map (x :: ·))

/-! ### Lists of current subtrees -/

/-- The `i`-th current subtree (`η` out of range). -/
def tr (ts : List PT) (i : Nat) : PT := ts.getD i .leaf

def PT.kid : PT → Nat → PT
  | .leaf, _ => .leaf
  | .node ds, a => ds.getD a .leaf

def PT.arity : PT → Nat
  | .leaf => 0
  | .node ds => ds.length

/-- Crossing the root of the `i`-th current subtree and going up its input `a`. -/
def descend (ts : List PT) (i a : Nat) : List PT := ts.set i ((tr ts i).kid a)

theorem tr_descend (ts : List PT) (i a l : Nat) :
    tr (descend ts i a) l = if l = i then (tr ts i).kid a else tr ts l := by
  unfold descend tr
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = l
  · subst h
    by_cases hi : i < ts.length
    · simp [hi]
    · simp [hi, List.getD_eq_getElem?_getD, PT.kid]
  · simp [h, Ne.symm h, List.getD_eq_getElem?_getD]

theorem tr_descend_ne {ts : List PT} {i a l : Nat} (h : l ≠ i) :
    tr (descend ts i a) l = tr ts l := by
  rw [tr_descend]; simp [h]

theorem tr_descend_self (ts : List PT) (i a : Nat) :
    tr (descend ts i a) i = (tr ts i).kid a := by
  rw [tr_descend]; simp

theorem descend_comm {ts : List PT} {i j : Nat} (a b : Nat) (h : i ≠ j) :
    descend (descend ts i a) j b = descend (descend ts j b) i a := by
  unfold descend
  rw [show tr (ts.set i ((tr ts i).kid a)) j = tr ts j from tr_descend_ne (Ne.symm h),
      show tr (ts.set j ((tr ts j).kid b)) i = tr ts i from tr_descend_ne h]
  exact List.set_comm _ _ h

theorem kid_node {ds : List PT} {b : Nat} {d : PT} (h : ds[b]? = some d) :
    (PT.node ds).kid b = d := by
  simp [PT.kid, List.getD_eq_getElem?_getD, h]

/-! ### Stump-free trees, leaf paths and branches -/

inductive PT.SF : PT → Prop
  | leaf : PT.SF .leaf
  | node {ds : List PT} : ds ≠ [] → (∀ d ∈ ds, PT.SF d) → PT.SF (.node ds)

/-- Every current subtree is stump-free. -/
def SFL (ts : List PT) : Prop := ∀ l, (tr ts l).SF

theorem SF_kid {t : PT} (h : t.SF) (a : Nat) : (t.kid a).SF := by
  cases h with
  | leaf => exact .leaf
  | node hne hds =>
    simp only [PT.kid, List.getD_eq_getElem?_getD]
    cases hx : (‹List PT›)[a]? with
    | none => exact .leaf
    | some d => exact hds d (List.mem_of_getElem? hx)

theorem SFL_descend {ts : List PT} (h : SFL ts) (i a : Nat) : SFL (descend ts i a) := by
  intro l
  rw [tr_descend]
  split
  · exact SF_kid (h i) a
  · exact h l

theorem SFL_of_mem {ts : List PT} (h : ∀ t ∈ ts, t.SF) : SFL ts := by
  intro l
  unfold tr
  rw [List.getD_eq_getElem?_getD]
  cases hx : ts[l]? with
  | none => exact .leaf
  | some t => exact h t (List.mem_of_getElem? hx)

/-- Paths (sequences of inputs) from the root to a leaf. -/
inductive LeafPath : PT → List Nat → Prop
  | leaf : LeafPath .leaf []
  | node {ds : List PT} {b : Nat} {d : PT} {p : List Nat} :
      ds[b]? = some d → LeafPath d p → LeafPath (.node ds) (b :: p)

theorem LeafPath.leaf_inv {p : List Nat} (h : LeafPath .leaf p) : p = [] := by
  cases h; rfl

theorem LeafPath.node_inv {ds : List PT} {p : List Nat} (h : LeafPath (.node ds) p) :
    ∃ b d q, p = b :: q ∧ ds[b]? = some d ∧ LeafPath d q := by
  cases h with
  | node hb hq => exact ⟨_, _, _, rfl, hb, hq⟩

theorem exists_leafPath {t : PT} (h : t.SF) : ∃ p, LeafPath t p := by
  induction h with
  | leaf => exact ⟨[], .leaf⟩
  | @node ds hne _ ih =>
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds =>
      obtain ⟨p, hp⟩ := ih d (List.mem_cons_self ..)
      exact ⟨0 :: p, .node (by simp) hp⟩

/-- Branches: one leaf path for each tree (a tuple of leaves, Def. of `Inv_λ`). -/
abbrev Br := Nat → List Nat

def IsBranch (ts : List PT) (lam : Br) : Prop := ∀ l, LeafPath (tr ts l) (lam l)

theorem exists_branch {ts : List PT} (h : SFL ts) : ∃ lam, IsBranch ts lam :=
  ⟨fun l => Classical.choose (exists_leafPath (h l)),
   fun l => Classical.choose_spec (exists_leafPath (h l))⟩

def upd (lam : Br) (i : Nat) (p : List Nat) : Br := fun l => if l = i then p else lam l

theorem upd_same (lam : Br) (i : Nat) (p : List Nat) : upd lam i p i = p := by simp [upd]

theorem upd_ne (lam : Br) {i l : Nat} (p : List Nat) (h : l ≠ i) : upd lam i p l = lam l := by
  simp [upd, h]

theorem upd_upd (lam : Br) (i : Nat) (p q : List Nat) : upd (upd lam i p) i q = upd lam i q := by
  funext l; simp only [upd]; split <;> rfl

theorem upd_eq_self {lam : Br} {i : Nat} {p : List Nat} (h : lam i = p) : upd lam i p = lam := by
  funext l; simp only [upd]; split
  · subst_vars; rfl
  · rfl

theorem upd_comm (lam : Br) {i j : Nat} (p q : List Nat) (h : i ≠ j) :
    upd (upd lam i p) j q = upd (upd lam j q) i p := by
  funext l; simp only [upd]
  by_cases h1 : l = j
  · subst h1; simp [Ne.symm h]
  · simp [h1]

theorem branch_descend {ts : List PT} {lam : Br} {l : Nat} {dl : List PT}
    (hb : IsBranch ts lam) (hl : tr ts l = .node dl) :
    ∃ b p, lam l = b :: p ∧ b < dl.length ∧ IsBranch (descend ts l b) (upd lam l p) := by
  have h := hb l
  rw [hl] at h
  obtain ⟨b, d, q, hq, hbd, hd⟩ := h.node_inv
  refine ⟨b, q, hq, (List.getElem?_eq_some_iff.mp hbd).1, fun l' => ?_⟩
  rw [tr_descend]
  by_cases h' : l' = l
  · subst h'; simp [upd, hl, kid_node hbd, hd]
  · simp [h', upd_ne _ _ h', hb l']

theorem branch_ascend {ts : List PT} {lam : Br} {l b : Nat} {dl : List PT}
    (hb : IsBranch (descend ts l b) lam) (hl : tr ts l = .node dl) (hbl : b < dl.length) :
    IsBranch ts (upd lam l (b :: lam l)) := by
  intro l'
  by_cases h' : l' = l
  · subst h'
    rw [upd_same, hl]
    have h := hb l'
    rw [tr_descend_self, hl] at h
    refine .node (List.getElem?_eq_getElem hbl) ?_
    rwa [kid_node (List.getElem?_eq_getElem hbl)] at h
  · rw [upd_ne _ _ h']
    have h := hb l'
    rwa [tr_descend_ne h'] at h

/-! ### Letters, triples and lifting -/

/-- A letter `(l, p)` is the vertex of the `l`-th current subtree at path `p`.
A triple `(λ, u, u')` is a candidate branch inversion. -/
abbrev Tri := Br × Letter × Letter

/-- Relative to absolute letters: prefix the input `a` to the letters of tree `i`. -/
def liftL (i a : Nat) (u : Letter) : Letter := if u.1 = i then (u.1, a :: u.2) else u

def liftT (i a : Nat) (g : Tri) : Tri :=
  (upd g.1 i (a :: g.1 i), liftL i a g.2.1, liftL i a g.2.2)

theorem liftL_fst (i a : Nat) (u : Letter) : (liftL i a u).1 = u.1 := by
  unfold liftL; split <;> rfl

theorem liftL_of_ne {i a : Nat} {u : Letter} (h : u.1 ≠ i) : liftL i a u = u := by
  simp [liftL, h]

theorem liftL_ne_root (i a : Nat) (u : Letter) : liftL i a u ≠ (i, []) := by
  unfold liftL
  split
  · intro h; cases h
  · intro h; subst h; simp_all

theorem liftL_eq_root {i a l : Nat} {u : Letter} (h : liftL i a u = (l, [])) (hl : l ≠ i) :
    u = (l, []) := by
  unfold liftL at h
  split at h
  · cases h
  · exact h

theorem liftL_inj {i a : Nat} {u v : Letter} (h : liftL i a u = liftL i a v) : u = v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  unfold liftL at h
  simp only at h
  by_cases hu : u1 = i <;> by_cases hv : v1 = i <;> simp [hu, hv] at h ⊢ <;> simp_all

theorem liftL_comm {i j : Nat} (a b : Nat) (u : Letter) (h : i ≠ j) :
    liftL i a (liftL j b u) = liftL j b (liftL i a u) := by
  by_cases hi : u.1 = i
  · have hj : u.1 ≠ j := fun e => h (hi ▸ e)
    rw [liftL_of_ne hj, liftL_of_ne (u := liftL i a u) (by rw [liftL_fst]; exact hj)]
  · rw [liftL_of_ne (u := liftL j b u) (by rw [liftL_fst]; exact hi), liftL_of_ne hi]

theorem liftT_fst_at (i a : Nat) (g : Tri) : (liftT i a g).1 i = a :: g.1 i := by
  simp [liftT, upd_same]

theorem liftT_inj {i a b : Nat} {g g' : Tri} (h : liftT i a g = liftT i b g') :
    a = b ∧ g = g' := by
  have h0 := congrArg (fun x => x.1 i) h
  simp only [liftT_fst_at, List.cons.injEq] at h0
  obtain ⟨rfl, h0⟩ := h0
  refine ⟨rfl, ?_⟩
  obtain ⟨lam, u, u'⟩ := g; obtain ⟨mu, v, v'⟩ := g'
  simp only [liftT, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hl : lam = mu := by
    funext l
    by_cases hl : l = i
    · subst hl; exact h0
    · have := congrFun h1 l
      simp only [upd, hl] at this
      exact this
  rw [hl, liftL_inj h2, liftL_inj h3]

theorem liftT_comm {i j : Nat} (a b : Nat) (g : Tri) (h : i ≠ j) :
    liftT i a (liftT j b g) = liftT j b (liftT i a g) := by
  obtain ⟨lam, u, u'⟩ := g
  simp only [liftT]
  rw [upd_ne lam (b :: lam j) h, upd_ne lam (a :: lam i) (Ne.symm h),
    upd_comm lam _ _ (Ne.symm h), liftL_comm a b u h, liftL_comm a b u' h]

/-- `u` lies on the branch `λ`: its path is a proper prefix of `λ (tree of u)`. -/
def InChain (lam : Br) (u : Letter) : Prop := ∃ r : List Nat, r ≠ [] ∧ lam u.1 = u.2 ++ r

theorem inChain_lift {lam : Br} {u : Letter} (h : InChain lam u) (i a : Nat) :
    InChain (upd lam i (a :: lam i)) (liftL i a u) := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold liftL
  by_cases hu : u.1 = i
  · obtain ⟨u1, u2⟩ := u
    simp only at hu he; subst hu
    simp [upd_same, he]
  · simp only [hu, ite_false]; rw [upd_ne _ _ hu, he]

theorem inChain_unlift {lam : Br} {u : Letter} {i b : Nat} {p : List Nat}
    (h : InChain lam u) (hi : lam i = b :: p) (hu : u ≠ (i, [])) :
    ∃ u0, liftL i b u0 = u ∧ InChain (upd lam i p) u0 := by
  obtain ⟨r, hr, he⟩ := h
  by_cases h1 : u.1 = i
  · obtain ⟨u1, u2⟩ := u
    simp only at h1; subst h1
    cases u2 with
    | nil => exact absurd rfl hu
    | cons c q =>
      rw [hi] at he
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact ⟨(u1, q), by simp [liftL], r, hr, by simp [upd_same, he]⟩
  · exact ⟨u, liftL_of_ne h1, r, hr, by rw [upd_ne _ _ h1, he]⟩

theorem branch_ne_nil {ts : List PT} {lam : Br} {i : Nat} {ds : List PT}
    (hb : IsBranch ts lam) (hi : tr ts i = .node ds) : lam i ≠ [] := by
  have h := hb i
  rw [hi] at h
  obtain ⟨b, d, q, hq, _, _⟩ := h.node_inv
  rw [hq]; exact List.cons_ne_nil _ _

theorem inChain_root {lam : Br} {i : Nat} (h : lam i ≠ []) : InChain lam (i, []) :=
  ⟨lam i, h, rfl⟩

/-- Root inversions of a vertex crossing the root of the `i`-th current subtree:
`(λ, u, v_i)` for every branch `λ` and every letter `u` of an earlier tree on `λ`. -/
def Root (ts : List PT) (i : Nat) (g : Tri) : Prop :=
  g.2.2 = (i, []) ∧ IsBranch ts g.1 ∧ g.2.1.1 < i ∧ InChain g.1 g.2.1

theorem root_lift {ts : List PT} {i l b : Nat} {dl : List PT} {g : Tri} (hil : i ≠ l)
    (hl : tr ts l = .node dl) (hb : b < dl.length) (h : Root (descend ts l b) i g) :
    Root ts i (liftT l b g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, branch_ascend h2 hl hb, ?_, inChain_lift h4 l b⟩
  · show liftL l b g.2.2 = (i, [])
    rw [h1, liftL_of_ne hil]
  · show (liftL l b g.2.1).1 < i
    rw [liftL_fst]; exact h3

theorem root_unlift {ts : List PT} {i l : Nat} {dl : List PT} {g : Tri} (hil : i ≠ l)
    (hl : tr ts l = .node dl) (h : Root ts i g) (hu : g.2.1 ≠ (l, [])) :
    ∃ b g', b < dl.length ∧ g = liftT l b g' ∧ Root (descend ts l b) i g' := by
  obtain ⟨lam, u, u'⟩ := g
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4 hu
  subst h1
  obtain ⟨b, p, hp, hb, hbr⟩ := branch_descend h2 hl
  obtain ⟨u0, hu0, hc⟩ := inChain_unlift h4 hp hu
  refine ⟨b, (upd lam l p, u0, (i, [])), hb, ?_, rfl, hbr, ?_, hc⟩
  · have e : upd lam l (b :: p) = lam := upd_eq_self hp
    simp only [liftT, upd_same, upd_upd, hu0, liftL_of_ne (u := (i, [])) hil, e]
  · show u0.1 < i
    rw [← liftL_fst l b u0, hu0]; exact h3

/-! ### k-fold shuffles, branch inversions, restriction -/

/-- `IsSh ts R`: `R` is a k-fold shuffle of the list `ts` of (current) trees.
If every tree is `η`, the only shuffle is `η`; otherwise the root of `R` is a
copy of the root of some non-trivial `ts[i] = node ds`, and above its input `a`
there is a shuffle of `descend ts i a` (Prop. reck, root decomposition). -/
inductive IsSh : List PT → Sh → Prop
  | leaf {ts : List PT} : (∀ l, tr ts l = .leaf) → IsSh ts .leaf
  | node {ts : List PT} {i : Nat} {ds : List PT} {cs : List Sh} :
      tr ts i = .node ds → cs.length = ds.length →
      (∀ a c, cs[a]? = some c → IsSh (descend ts i a) c) → IsSh ts (.node i cs)

theorem IsSh.node_inv {ts : List PT} {i : Nat} {cs : List Sh} (h : IsSh ts (.node i cs)) :
    ∃ ds, tr ts i = .node ds ∧ cs.length = ds.length ∧
      ∀ a c, cs[a]? = some c → IsSh (descend ts i a) c := by
  cases h with
  | node h1 h2 h3 => exact ⟨_, h1, h2, h3⟩

theorem IsSh.eq_leaf {ts : List PT} {R : Sh} (h : IsSh ts R) (hl : ∀ l, tr ts l = .leaf) :
    R = .leaf := by
  cases h with
  | leaf => rfl
  | node h1 => rw [hl] at h1; cases h1

theorem IsSh.leaf_inv {ts : List PT} (h : IsSh ts .leaf) : ∀ l, tr ts l = .leaf := by
  cases h with
  | leaf h => exact h

/-- Branch inversions `Inv(R)` (Prop. korden): at a vertex crossing the root
`v_i` of the `i`-th current tree, the root inversions `(λ, u, v_i)`; above
its input `a`, the inversions of the shuffle there, lifted. -/
inductive Inv : List PT → Sh → Tri → Prop
  | root {ts : List PT} {i : Nat} {cs : List Sh} {g : Tri} : Root ts i g → Inv ts (.node i cs) g
  | lift {ts : List PT} {i a : Nat} {cs : List Sh} {c : Sh} {g : Tri} :
      cs[a]? = some c → Inv (descend ts i a) c g → Inv ts (.node i cs) (liftT i a g)

theorem not_inv_leaf {ts : List PT} {g : Tri} : ¬ Inv ts .leaf g := by
  intro h; cases h

theorem inv_node_iff {ts : List PT} {i : Nat} {cs : List Sh} {g : Tri} :
    Inv ts (.node i cs) g ↔ Root ts i g ∨
      ∃ a c g', cs[a]? = some c ∧ g = liftT i a g' ∧ Inv (descend ts i a) c g' := by
  constructor
  · intro h
    cases h with
    | root h => exact .inl h
    | lift hc h => exact .inr ⟨_, _, _, hc, rfl, h⟩
  · rintro (h | ⟨a, c, g', hc, rfl, h⟩)
    · exact .root h
    · exact .lift hc h

/-- The root letter of a vertex is crossed first on every branch above it. -/
theorem inv_node_fst_ne {ts : List PT} {i : Nat} {cs : List Sh} {g : Tri}
    (h : Inv ts (.node i cs) g) : g.2.1 ≠ (i, []) := by
  rcases inv_node_iff.mp h with h | ⟨a, c, g', _, rfl, _⟩
  · intro e; have := h.2.2.1; rw [e] at this; exact Nat.lt_irrefl _ this
  · exact liftL_ne_root i a _

theorem inv_valid {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ g, Inv ts R g → g.2.1.1 < g.2.2.1 ∧ tr ts g.2.2.1 ≠ .leaf := by
  induction h with
  | leaf => intro g hg; exact absurd hg not_inv_leaf
  | @node ts i ds cs hi _ _ ih =>
    intro g hg
    rcases inv_node_iff.mp hg with h | ⟨a, c, g', hc, rfl, h⟩
    · rw [h.1]; refine ⟨h.2.2.1, ?_⟩; rw [hi]; intro e; cases e
    · obtain ⟨h1, h2⟩ := ih a c hc g' h
      refine ⟨by simp only [liftT, liftL_fst]; exact h1, ?_⟩
      simp only [liftT, liftL_fst]
      by_cases e : g'.2.2.1 = i
      · rw [e, hi]; intro e; cases e
      · rwa [tr_descend_ne e] at h2

mutual
/-- Restriction of a shuffle to the state reached by crossing the root of the
`j`-th tree through its input `b`: the vertices that are copies of that root are
dropped, keeping what lies above their input `b`. -/
def restr (j b : Nat) : Sh → Sh
  | .leaf => .leaf
  | .node m cs => if m = j then cs.getD b .leaf else .node m (restrL j b cs)
def restrL (j b : Nat) : List Sh → List Sh
  | [] => []
  | c :: cs => restr j b c :: restrL j b cs
end

theorem restrL_eq (j b : Nat) (cs : List Sh) : restrL j b cs = cs.map (restr j b) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [restrL, ih]

theorem restr_self {j b : Nat} {cs : List Sh} {c : Sh} (h : cs[b]? = some c) :
    restr j b (.node j cs) = c := by
  simp [restr, List.getD_eq_getElem?_getD, h]

theorem restr_ne {j b m : Nat} (cs : List Sh) (h : m ≠ j) :
    restr j b (.node m cs) = .node m (cs.map (restr j b)) := by
  simp [restr, h, restrL_eq]

theorem getElem?_map_eq {α β : Type} {f : α → β} {l : List α} {a : Nat} {y : β}
    (h : (l.map f)[a]? = some y) : ∃ x, l[a]? = some x ∧ y = f x := by
  rw [List.getElem?_map] at h
  cases hx : l[a]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; cases h; exact ⟨x, rfl, rfl⟩

theorem getElem?_map_of {α β : Type} {f : α → β} {l : List α} {a : Nat} {x : α}
    (h : l[a]? = some x) : (l.map f)[a]? = some (f x) := by
  rw [List.getElem?_map, h]; rfl

theorem lt_of_getElem? {α : Type} {l : List α} {a : Nat} {x : α} (h : l[a]? = some x) :
    a < l.length := (List.getElem?_eq_some_iff.mp h).1

theorem isSh_restr {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ l b dl, tr ts l = .node dl → b < dl.length → IsSh (descend ts l b) (restr l b R) := by
  induction h with
  | leaf hl => intro l b dl h; rw [hl] at h; cases h
  | @node ts m ds cs hm hlen hch ih =>
    intro l b dl hl hb
    by_cases e : m = l
    · subst e
      rw [hm] at hl; cases hl
      have hb' : b < cs.length := hlen ▸ hb
      have hc := List.getElem?_eq_getElem hb'
      rw [restr_self hc]
      exact hch _ _ hc
    · rw [restr_ne _ e]
      refine .node (by rw [tr_descend_ne e]; exact hm) (by simp [hlen]) ?_
      intro a c' hc'
      obtain ⟨c, hc, rfl⟩ := getElem?_map_eq hc'
      have := ih a c hc l b dl (by rw [tr_descend_ne (Ne.symm e)]; exact hl) hb
      rwa [descend_comm _ _ e] at this

theorem inv_of_restr {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ l b dl g', tr ts l = .node dl → b < dl.length →
      Inv (descend ts l b) (restr l b R) g' → Inv ts R (liftT l b g') := by
  induction h with
  | leaf hl => intro l b dl g' h; rw [hl] at h; cases h
  | @node ts m ds cs hm hlen hch ih =>
    intro l b dl g' hl hb hg
    by_cases e : m = l
    · subst e
      rw [hm] at hl; cases hl
      have hc := List.getElem?_eq_getElem (hlen ▸ hb : b < cs.length)
      rw [restr_self hc] at hg
      exact .lift hc hg
    · rw [restr_ne _ e] at hg
      rcases inv_node_iff.mp hg with hr | ⟨a, c', g1, hc', rfl, hg1⟩
      · exact .root (root_lift e hl hb hr)
      · obtain ⟨c, hc, rfl⟩ := getElem?_map_eq hc'
        rw [descend_comm _ _ (Ne.symm e)] at hg1
        have := ih a c hc l b dl g1 (by rw [tr_descend_ne (Ne.symm e)]; exact hl) hb hg1
        rw [liftT_comm _ _ _ (Ne.symm e)]
        exact .lift hc this

/-- Decomposition of the inversions of `R` with respect to the root `v_l` of a
non-trivial tree: root inversions of `v_l`, inversions `(λ, v_l, u')`, or lifts
of inversions of a restriction. -/
theorem inv_decomp {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ l dl g, tr ts l = .node dl → Inv ts R g →
      Root ts l g ∨ g.2.1 = (l, []) ∨
        ∃ b g', b < dl.length ∧ g = liftT l b g' ∧ Inv (descend ts l b) (restr l b R) g' := by
  induction h with
  | leaf hl => intro l dl g h; rw [hl] at h; cases h
  | @node ts m ds cs hm hlen hch ih =>
    intro l dl g hl hg
    rcases inv_node_iff.mp hg with hr | ⟨a, c, g0, hc, rfl, hg0⟩
    · by_cases e : m = l
      · subst e; exact .inl hr
      · by_cases hu : g.2.1 = (l, [])
        · exact .inr (.inl hu)
        · obtain ⟨b, g', hb, rfl, hr'⟩ := root_unlift e hl hr hu
          refine .inr (.inr ⟨b, g', hb, rfl, ?_⟩)
          rw [restr_ne _ e]
          exact .root hr'
    · by_cases e : m = l
      · subst e
        rw [hm] at hl; cases hl
        refine .inr (.inr ⟨a, g0, hlen ▸ lt_of_getElem? hc, rfl, ?_⟩)
        rw [restr_self hc]; exact hg0
      · have hl' : tr (descend ts m a) l = .node dl := by rw [tr_descend_ne (Ne.symm e)]; exact hl
        rcases ih a c hc l dl g0 hl' hg0 with hr | hu | ⟨b, g1, hb, rfl, hg1⟩
        · exact .inl (root_lift (Ne.symm e) hm (hlen ▸ lt_of_getElem? hc) hr)
        · refine .inr (.inl ?_)
          show liftL m a g0.2.1 = (l, [])
          rw [hu, liftL_of_ne (u := (l, [])) (Ne.symm e)]
        · refine .inr (.inr ⟨b, liftT m a g1, hb, liftT_comm _ _ _ e, ?_⟩)
          rw [restr_ne _ e]
          refine .lift (getElem?_map_of hc) ?_
          rw [descend_comm _ _ (Ne.symm e)]; exact hg1

theorem restr_of_inv {ts : List PT} {R : Sh} (h : IsSh ts R) {l b : Nat} {dl : List PT} {g' : Tri}
    (hl : tr ts l = .node dl) (hg : Inv ts R (liftT l b g')) :
    Inv (descend ts l b) (restr l b R) g' := by
  rcases inv_decomp h l dl _ hl hg with hr | hu | ⟨b', g'', _, he, hg''⟩
  · exact absurd hr.1 (liftL_ne_root l b _)
  · exact absurd hu (liftL_ne_root l b _)
  · obtain ⟨rfl, rfl⟩ := liftT_inj he
    exact hg''

/-! ### Exchanges (Def. kintercambio) and their effect on `Inv` (Prop. korden (i)) -/

/-- A vertex `x` copy of `v ∈ S_i` with `m ≥ 1` inputs, above each input `a` a copy
of `w ∈ S_j` with `n` inputs, and above its input `b` the shuffle `G a b`. -/
def lowerSh (i j m n : Nat) (G : Nat → Nat → Sh) : Sh :=
  .node i ((List.range m).map fun a => .node j ((List.range n).map fun b => G a b))

/-- The result of the exchange at `x`: a copy of `w` with copies of `v` above,
and `G a b` above the input `(a, b)`. -/
def upperSh (i j m n : Nat) (G : Nat → Nat → Sh) : Sh :=
  .node j ((List.range n).map fun b => .node i ((List.range m).map fun a => G a b))

/-- Ascending exchanges `R → R'` (Def. kintercambio, `j > i`), at the root or
at any vertex (inside the shuffle above an input). -/
inductive Step : Sh → Sh → Prop
  | root (i j m n : Nat) (G : Nat → Nat → Sh) : i < j → 0 < m →
      Step (lowerSh i j m n G) (upperSh i j m n G)
  | cong (i b : Nat) (cs : List Sh) (c c' : Sh) : cs[b]? = some c → Step c c' →
      Step (.node i cs) (.node i (cs.set b c'))

theorem getElem?_range_map {β : Type} {f : Nat → β} {m a : Nat} {y : β}
    (h : ((List.range m).map f)[a]? = some y) : a < m ∧ y = f a := by
  obtain ⟨x, hx, rfl⟩ := getElem?_map_eq h
  have ha := lt_of_getElem? hx
  rw [List.length_range] at ha
  rw [List.getElem?_range ha] at hx
  cases hx; exact ⟨ha, rfl⟩

theorem getElem?_range_map_of {β : Type} (f : Nat → β) {m a : Nat} (h : a < m) :
    ((List.range m).map f)[a]? = some (f a) := by
  rw [List.getElem?_map, List.getElem?_range h]; rfl

section rootExchange
variable {ts : List PT} {i j m n : Nat} {G : Nat → Nat → Sh} {di dj : List PT}

theorem inv_root_mono (hlt : i < j) (hi : tr ts i = .node di) (hm : m = di.length)
    (hj : tr ts j = .node dj) (hn : n = dj.length) {g : Tri}
    (h : Inv ts (lowerSh i j m n G) g) : Inv ts (upperSh i j m n G) g := by
  have hij : i ≠ j := Nat.ne_of_lt hlt
  rcases inv_node_iff.mp h with hr | ⟨a, c, g', hc, rfl, hg'⟩
  · have hu : g.2.1 ≠ (j, []) := by
      intro e; have := hr.2.2.1; rw [e] at this
      exact absurd this (Nat.lt_asymm hlt)
    obtain ⟨b, g', hb, rfl, hr'⟩ := root_unlift hij hj hr hu
    exact .lift (getElem?_range_map_of _ (hn ▸ hb)) (.root hr')
  · obtain ⟨ha, rfl⟩ := getElem?_range_map hc
    rcases inv_node_iff.mp hg' with hr | ⟨b, c', g'', hc', rfl, hg''⟩
    · exact .root (root_lift (Ne.symm hij) hi (hm ▸ ha) hr)
    · obtain ⟨hb, rfl⟩ := getElem?_range_map hc'
      rw [liftT_comm _ _ _ hij]
      refine .lift (getElem?_range_map_of _ hb) (.lift (getElem?_range_map_of _ ha) ?_)
      rw [descend_comm _ _ (Ne.symm hij)]; exact hg''

theorem inv_root_up (hij : i ≠ j) (hi : tr ts i = .node di) (hm : m = di.length)
    (hj : tr ts j = .node dj) (hn : n = dj.length) {g : Tri}
    (h : Inv ts (upperSh i j m n G) g) :
    Inv ts (lowerSh i j m n G) g ∨ (g.2.1 = (i, []) ∧ g.2.2 = (j, [])) := by
  rcases inv_node_iff.mp h with hr | ⟨b, c, g', hc, rfl, hg'⟩
  · by_cases hu : g.2.1 = (i, [])
    · exact .inr ⟨hu, hr.1⟩
    · obtain ⟨a, g', ha, rfl, hr'⟩ := root_unlift (Ne.symm hij) hi hr hu
      exact .inl (.lift (getElem?_range_map_of _ (hm ▸ ha)) (.root hr'))
  · obtain ⟨hb, rfl⟩ := getElem?_range_map hc
    rcases inv_node_iff.mp hg' with hr | ⟨a, c', g'', hc', rfl, hg''⟩
    · exact .inl (.root (root_lift hij hj (hn ▸ hb) hr))
    · obtain ⟨ha, rfl⟩ := getElem?_range_map hc'
      rw [liftT_comm _ _ _ (Ne.symm hij)]
      refine .inl (.lift (getElem?_range_map_of _ ha) (.lift (getElem?_range_map_of _ hb) ?_))
      rw [descend_comm _ _ hij]; exact hg''

theorem inv_root_new (hsf : SFL ts) (hij : i < j) (hi : tr ts i = .node di) :
    ∃ g, Inv ts (upperSh i j m n G) g ∧ ¬ Inv ts (lowerSh i j m n G) g := by
  obtain ⟨lam, hlam⟩ := exists_branch hsf
  refine ⟨(lam, (i, []), (j, [])), .root ⟨rfl, hlam, hij, inChain_root (branch_ne_nil hlam hi)⟩,
    fun h => inv_node_fst_ne h rfl⟩

end rootExchange

/-- Prop. korden (i): an ascending exchange between shuffles strictly enlarges `Inv`. -/
theorem step_inv {R R' : Sh} (hs : Step R R') : ∀ ts, SFL ts → IsSh ts R → IsSh ts R' →
    (∀ g, Inv ts R g → Inv ts R' g) ∧ ∃ g, Inv ts R' g ∧ ¬ Inv ts R g := by
  induction hs with
  | root i j m n G hij _ =>
    intro ts hsf h h'
    obtain ⟨di, hi, hm, _⟩ := h.node_inv
    obtain ⟨dj, hj, hn, _⟩ := h'.node_inv
    simp only [List.length_map, List.length_range] at hm hn
    exact ⟨fun g hg => inv_root_mono hij hi hm hj hn hg,
      inv_root_new hsf hij hi⟩
  | cong i b cs c c' hc _ ih =>
    intro ts hsf h h'
    obtain ⟨di, _, hlen, hch⟩ := h.node_inv
    obtain ⟨_, _, _, hch'⟩ := h'.node_inv
    have hb : b < cs.length := lt_of_getElem? hc
    have hc' : (cs.set b c')[b]? = some c' := List.getElem?_set_self hb
    obtain ⟨ih1, g, hg1, hg2⟩ :=
      ih (descend ts i b) (SFL_descend hsf i b) (hch b c hc) (hch' b c' hc')
    refine ⟨fun g hg => ?_, liftT i b g, .lift hc' hg1, fun hg => ?_⟩
    · rcases inv_node_iff.mp hg with hr | ⟨a, d, g', hd, rfl, hg'⟩
      · exact .root hr
      · by_cases e : a = b
        · subst e; rw [hc] at hd; cases hd
          exact .lift hc' (ih1 g' hg')
        · exact .lift (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hd) hg'
    · rcases inv_node_iff.mp hg with hr | ⟨a, d, g', hd, he, hg'⟩
      · exact liftL_ne_root i b _ hr.1
      · obtain ⟨rfl, rfl⟩ := liftT_inj he
        rw [hc] at hd; cases hd
        exact hg2 hg'

/-! ### Sizes -/

theorem lt_length_of_tr {ts : List PT} {i : Nat} (h : tr ts i ≠ .leaf) : i < ts.length := by
  apply Classical.byContradiction
  intro hi
  apply h
  simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem sizeL_set : ∀ (ts : List PT) (i : Nat) (d : PT), i < ts.length →
    PT.sizeL (ts.set i d) + (tr ts i).size = PT.sizeL ts + d.size := by
  intro ts
  induction ts with
  | nil => intro i d h; cases h
  | cons t ts ih =>
    intro i d h
    cases i with
    | zero => simp [PT.sizeL, tr]; omega
    | succ i =>
      have := ih i d (by simp at h; omega)
      simp only [List.set_cons_succ, PT.sizeL]
      simp only [tr, List.getD_cons_succ] at this ⊢
      omega

theorem size_getD_le : ∀ (ds : List PT) (a : Nat), (ds.getD a .leaf).size ≤ PT.sizeL ds := by
  intro ds
  induction ds with
  | nil => intro a; simp [PT.size]
  | cons d ds ih =>
    intro a
    cases a with
    | zero => simp [PT.sizeL]
    | succ a => simp only [List.getD_cons_succ, PT.sizeL]; have := ih a; omega

theorem sizeL_descend {ts : List PT} {i a : Nat} {ds : List PT} (h : tr ts i = .node ds) :
    PT.sizeL (descend ts i a) < PT.sizeL ts := by
  have hi : i < ts.length := lt_length_of_tr (by rw [h]; intro e; cases e)
  have h1 := sizeL_set ts i ((tr ts i).kid a) hi
  have h2 := size_getD_le ds a
  rw [h] at h1
  simp only [PT.kid, PT.size] at h1
  unfold descend
  rw [h]; simp only [PT.kid]
  omega

/-! ### The lazy shuffle (Def. kperezoso) -/

/-- The `i`-th tree is blocked by the family `L` (constraint set
`X = ⋃_{R ∈ L} Inv(R)`): some `(λ, v_i, u') ∈ X` (then `u'` is a letter of a
later tree, since inversions have `t(u) < t(u')`). -/
def Blocked (ts : List PT) (L : List Sh) (i : Nat) : Prop :=
  ∃ R ∈ L, ∃ lam u', Inv ts R (lam, (i, []), u')

/-- First `i ∈ [k, k + n)` with `p i`. -/
def firstFrom (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | k, n + 1 => if p k then some k else firstFrom p (k + 1) n

theorem firstFrom_some (p : Nat → Bool) : ∀ n k l, firstFrom p k n = some l →
    k ≤ l ∧ l < k + n ∧ p l = true ∧ ∀ i, k ≤ i → i < l → p i = false := by
  intro n
  induction n with
  | zero => intro k l h; cases h
  | succ n ih =>
    intro k l h
    simp only [firstFrom] at h
    by_cases hk : p k = true
    · simp only [hk, ite_true] at h; cases h
      exact ⟨Nat.le_refl _, by omega, hk, fun i h1 h2 => absurd h2 (by omega)⟩
    · simp only [hk] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) l h
      refine ⟨by omega, by omega, h3, fun i hi1 hi2 => ?_⟩
      by_cases e : i = k
      · subst e; simpa using hk
      · exact h4 i (by omega) hi2

theorem firstFrom_none (p : Nat → Bool) : ∀ n k, firstFrom p k n = none →
    ∀ i, k ≤ i → i < k + n → p i = false := by
  intro n
  induction n with
  | zero => intro k _ i h1 h2; omega
  | succ n ih =>
    intro k h i h1 h2
    simp only [firstFrom] at h
    by_cases hk : p k = true
    · simp only [hk, ite_true] at h; cases h
    · simp only [hk] at h
      by_cases e : i = k
      · subst e; simpa using hk
      · exact ih (k + 1) h i (by omega) (by omega)

noncomputable def okB (ts : List PT) (L : List Sh) (i : Nat) : Bool :=
  @decide (tr ts i ≠ .leaf ∧ ¬ Blocked ts L i) (Classical.propDecidable _)

theorem okB_iff {ts : List PT} {L : List Sh} {i : Nat} :
    okB ts L i = true ↔ (tr ts i ≠ .leaf ∧ ¬ Blocked ts L i) := by
  unfold okB; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem okB_false {ts : List PT} {L : List Sh} {i : Nat} (h : okB ts L i = false) :
    ¬ (tr ts i ≠ .leaf ∧ ¬ Blocked ts L i) := by
  intro h'; rw [okB_iff.mpr h'] at h; cases h

/-- The index crossed by the lazy shuffle: the least non-trivial index not blocked. -/
noncomputable def choice (ts : List PT) (L : List Sh) : Option Nat :=
  firstFrom (okB ts L) 0 ts.length

theorem choice_some {ts : List PT} {L : List Sh} {l : Nat} (h : choice ts L = some l) :
    tr ts l ≠ .leaf ∧ ¬ Blocked ts L l ∧ ∀ i, i < l → tr ts i ≠ .leaf → Blocked ts L i := by
  obtain ⟨_, _, h3, h4⟩ := firstFrom_some _ _ _ _ h
  refine ⟨(okB_iff.mp h3).1, (okB_iff.mp h3).2, fun i hi hn => ?_⟩
  have := okB_false (h4 i (Nat.zero_le _) hi)
  exact Classical.byContradiction fun hb => this ⟨hn, hb⟩

theorem choice_none {ts : List PT} {L : List Sh} (h : choice ts L = none) :
    ∀ i, tr ts i ≠ .leaf → Blocked ts L i := by
  intro i hn
  have := okB_false (firstFrom_none _ _ _ h i (Nat.zero_le _)
    (by have := lt_length_of_tr hn; omega))
  exact Classical.byContradiction fun hb => this ⟨hn, hb⟩

theorem choice_eq {ts : List PT} {L : List Sh} {l : Nat} (h1 : tr ts l ≠ .leaf)
    (h2 : ¬ Blocked ts L l) (h3 : ∀ i, i < l → tr ts i ≠ .leaf → Blocked ts L i) :
    choice ts L = some l := by
  cases hc : choice ts L with
  | none => exact absurd (choice_none hc l h1) h2
  | some l' =>
    obtain ⟨k1, k2, k3⟩ := choice_some hc
    congr 1
    rcases Nat.lt_trichotomy l' l with e | e | e
    · exact absurd (h3 l' e k1) k2
    · exact e
    · exact absurd (k3 l e h1) h2

/-- The largest non-trivial index is never blocked, so the lazy shuffle can
always cross some tree while one is non-trivial. -/
theorem choice_ne_none {ts : List PT} {L : List Sh} (hL : ∀ R ∈ L, IsSh ts R)
    {i0 : Nat} (hi0 : tr ts i0 ≠ .leaf) : choice ts L ≠ none := by
  intro hc
  have key : ∀ N, ∃ i, N ≤ i ∧ tr ts i ≠ .leaf := by
    intro N
    induction N with
    | zero => exact ⟨i0, Nat.zero_le _, hi0⟩
    | succ N ih =>
      obtain ⟨i, hi, hn⟩ := ih
      obtain ⟨R, hR, lam, u', hinv⟩ := choice_none hc i hn
      obtain ⟨h1, h2⟩ := inv_valid (hL R hR) _ hinv
      exact ⟨u'.1, by simp at h1; omega, h2⟩
  obtain ⟨i, hi, hn⟩ := key ts.length
  have := lt_length_of_tr hn
  omega

/-- The lazy shuffle `G(X)` of `X = ⋃_{R ∈ L} Inv(R)`, built from the root
(`f` is fuel; `f > sizeL ts` suffices). -/
noncomputable def greedyF : Nat → List PT → List Sh → Sh
  | 0, _, _ => .leaf
  | f + 1, ts, L =>
    match choice ts L with
    | none => .leaf
    | some l => .node l ((List.range (tr ts l).arity).map fun b =>
        greedyF f (descend ts l b) (L.map (restr l b)))

theorem greedyF_some {f : Nat} {ts : List PT} {L : List Sh} {l : Nat} (h : choice ts L = some l) :
    greedyF (f + 1) ts L = .node l ((List.range (tr ts l).arity).map fun b =>
        greedyF f (descend ts l b) (L.map (restr l b))) := by
  simp only [greedyF, h]

theorem greedyF_none {f : Nat} {ts : List PT} {L : List Sh} (h : choice ts L = none) :
    greedyF (f + 1) ts L = .leaf := by
  simp only [greedyF, h]

theorem all_leaf_of_none {ts : List PT} {L : List Sh} (hL : ∀ R ∈ L, IsSh ts R)
    (h : choice ts L = none) : ∀ l, tr ts l = .leaf := by
  intro l
  apply Classical.byContradiction
  intro hl
  exact choice_ne_none hL hl h

theorem restr_mem {L : List Sh} {ts : List PT} (hL : ∀ R ∈ L, IsSh ts R) {l b : Nat}
    {dl : List PT} (hl : tr ts l = .node dl) (hb : b < dl.length) :
    ∀ R ∈ L.map (restr l b), IsSh (descend ts l b) R := by
  intro R hR
  obtain ⟨R0, hR0, rfl⟩ := List.mem_map.mp hR
  exact isSh_restr (hL R0 hR0) l b dl hl hb

/-- The lazy shuffle is a shuffle. -/
theorem greedyF_isSh : ∀ f ts, PT.sizeL ts < f → ∀ L, (∀ R ∈ L, IsSh ts R) →
    IsSh ts (greedyF f ts L) := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf L hL
    cases hc : choice ts L with
    | none => rw [greedyF_none hc]; exact .leaf (all_leaf_of_none hL hc)
    | some l =>
      rw [greedyF_some hc]
      have hn := (choice_some hc).1
      cases hl : tr ts l with
      | leaf => exact absurd hl hn
      | node dl =>
        refine .node hl (by simp [PT.arity]) ?_
        intro b c hbc
        obtain ⟨hb, rfl⟩ := getElem?_range_map hbc
        simp only [PT.arity] at hb
        exact ih _ (by have := sizeL_descend (a := b) hl; omega) _ (restr_mem hL hl hb)

/-- Lemma kperezoso (i): `X ⊆ Inv(G(X))`. -/
theorem greedyF_cover : ∀ f ts, PT.sizeL ts < f → ∀ L, (∀ R ∈ L, IsSh ts R) →
    ∀ R ∈ L, ∀ g, Inv ts R g → Inv ts (greedyF f ts L) g := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf L hL R hR g hg
    cases hc : choice ts L with
    | none =>
      rw [(hL R hR).eq_leaf (all_leaf_of_none hL hc)] at hg
      exact absurd hg not_inv_leaf
    | some l =>
      rw [greedyF_some hc]
      obtain ⟨hn, hnb, _⟩ := choice_some hc
      cases hl : tr ts l with
      | leaf => exact absurd hl hn
      | node dl =>
        rcases inv_decomp (hL R hR) l dl g hl hg with hr | hu | ⟨b, g', hb, rfl, hg'⟩
        · exact .root hr
        · exact absurd ⟨R, hR, g.1, g.2.2, hu ▸ hg⟩ hnb
        · refine .lift (getElem?_range_map_of _ (by simp [PT.arity]; exact hb)) ?_
          exact ih _ (by have := sizeL_descend (a := b) hl; omega) _ (restr_mem hL hl hb) _
            (List.mem_map_of_mem hR) g' hg'

/-! ### The key lemma (Lema kclave) -/

/-- Step 1 of the key lemma, for one shuffle `R` of the family: if `i < l < j`,
`v_l` precedes `v_j` on every branch of `R` and `R` has an inversion
`(λ, v_i, u')`, then so does the restriction of `R` above the input `b` of
`v_j` (for some branch and some letter `u''`). -/
theorem blocked_restr {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ i l j b di dl dj lam u', SFL ts → i < l → l < j → tr ts i = .node di →
      tr ts l = .node dl → tr ts j = .node dj → b < dj.length →
      (∀ lam', ¬ Inv ts R (lam', (l, []), (j, []))) → Inv ts R (lam, (i, []), u') →
      ∃ lam'' u'', Inv (descend ts j b) (restr j b R) (lam'', (i, []), u'') := by
  induction h with
  | leaf hl => intro i l j b di dl dj lam u' _ _ _ hi; rw [hl] at hi; cases hi
  | @node ts m ds cs hm hlen hch ih =>
    intro i l j b di dl dj lam u' hsf hil hlj hi hl hj hb H1 H2
    have hij : i ≠ j := Nat.ne_of_lt (Nat.lt_trans hil hlj)
    have hlj' : l ≠ j := Nat.ne_of_lt hlj
    obtain ⟨mu, hmu⟩ := exists_branch (SFL_descend hsf j b)
    have hchi : InChain mu (i, []) :=
      inChain_root (branch_ne_nil hmu (by rw [tr_descend_ne hij]; exact hi))
    by_cases emi : m = i
    · subst emi; exact absurd rfl (inv_node_fst_ne H2)
    by_cases emj : m = j
    · subst emj
      obtain ⟨lam0, hlam0⟩ := exists_branch hsf
      exact absurd (.root ⟨rfl, hlam0, hlj, inChain_root (branch_ne_nil hlam0 hl)⟩) (H1 lam0)
    rw [restr_ne _ emj]
    by_cases eml : m = l
    · subst eml
      exact ⟨mu, (m, []), .root ⟨rfl, hmu, hil, hchi⟩⟩
    rcases inv_node_iff.mp H2 with hr | ⟨a, c, g0, hc, he, hg0⟩
    · obtain ⟨h1, -, h3, -⟩ := hr
      exact ⟨mu, u', .root ⟨h1, hmu, h3, hchi⟩⟩
    · have hg01 : g0.2.1 = (i, []) :=
        liftL_eq_root (congrArg (fun x => x.2.1) he).symm (Ne.symm emi)
      have H1' : ∀ lam', ¬ Inv (descend ts m a) c (lam', (l, []), (j, [])) := by
        intro lam' hinv
        have := Inv.lift (i := m) hc hinv
        simp only [liftT, liftL_of_ne (u := (l, [])) (Ne.symm eml),
          liftL_of_ne (u := (j, [])) (Ne.symm emj)] at this
        exact H1 _ this
      have H2' : Inv (descend ts m a) c (g0.1, (i, []), g0.2.2) := hg01 ▸ hg0
      obtain ⟨lam'', u'', hres⟩ := ih a c hc i l j b di dl dj g0.1 g0.2.2 (SFL_descend hsf m a)
        hil hlj (by rw [tr_descend_ne (Ne.symm emi)]; exact hi)
        (by rw [tr_descend_ne (Ne.symm eml)]; exact hl)
        (by rw [tr_descend_ne (Ne.symm emj)]; exact hj) hb H1' H2'
      refine ⟨upd lam'' m (a :: lam'' m), liftL m a u'', ?_⟩
      have e : liftT m a (lam'', (i, []), u'') =
          (upd lam'' m (a :: lam'' m), (i, []), liftL m a u'') := by
        simp only [liftT, liftL_of_ne (u := (i, [])) (Ne.symm emi)]
      rw [← e]
      refine .lift (getElem?_map_of hc) ?_
      rw [descend_comm _ _ (Ne.symm emj)]; exact hres

/-- Lemma kperezoso (ii), at the root: if `X ⊆ Inv(R)`, the index of the root of
`R` is not blocked by `X`. -/
theorem root_not_blocked {ts : List PT} {L : List Sh} {j : Nat} {cs : List Sh}
    (hX : ∀ a ∈ L, ∀ g, Inv ts a g → Inv ts (.node j cs) g) : ¬ Blocked ts L j :=
  fun ⟨a, ha, _, _, hinv⟩ => inv_node_fst_ne (hX a ha _ hinv) rfl

def kidAt : Sh → Nat → Sh
  | .leaf, _ => .leaf
  | .node _ ds, b => ds.getD b .leaf

theorem range_map_getD {l : List Sh} {m : Nat} (h : l.length = m) :
    (List.range m).map (fun a => l.getD a .leaf) = l := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < m
  · rw [getElem?_range_map_of _ hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (h ▸ hk)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem set_self_of {α : Type} {cs : List α} {b : Nat} {c : α} (hc : cs[b]? = some c) :
    cs.set b c = cs := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set]
  by_cases e : b = k
  · subst e
    simp [lt_of_getElem? hc]
    obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hc
    exact h.symm
  · simp [e]

theorem getElem?_set_of {α : Type} {cs : List α} {b : Nat} {c c₀ : α} (hc : cs[b]? = some c) :
    (cs.set b c₀)[b]? = some c₀ := List.getElem?_set_self (lt_of_getElem? hc)

/-- Lemma kclave, for the family `L` (so `X = ⋃_{R ∈ L} Inv(R)`): every shuffle
`R ≠ G(X)` with `X ⊆ Inv(R)` has a lower cover `R₀ → R` with `X ⊆ Inv(R₀)`. -/
theorem descent : ∀ f ts, PT.sizeL ts < f → SFL ts → ∀ L, (∀ R ∈ L, IsSh ts R) →
    ∀ R, IsSh ts R → (∀ a ∈ L, ∀ g, Inv ts a g → Inv ts R g) → R ≠ greedyF f ts L →
    ∃ R₀, IsSh ts R₀ ∧ Step R₀ R ∧ ∀ a ∈ L, ∀ g, Inv ts a g → Inv ts R₀ g := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf hsf L hL R hR hX hne
    cases hc : choice ts L with
    | none =>
      rw [greedyF_none hc, hR.eq_leaf (all_leaf_of_none hL hc)] at hne
      exact absurd rfl hne
    | some l =>
      obtain ⟨hn, hnb, hmin⟩ := choice_some hc
      rw [greedyF_some hc] at hne
      cases R with
      | leaf => exact absurd (hR.leaf_inv l) hn
      | node j cs =>
      obtain ⟨dj, hj, hlen, hch⟩ := hR.node_inv
      have hjb : ¬ Blocked ts L j := root_not_blocked hX
      have hsz : ∀ b, PT.sizeL (descend ts j b) < f := fun b => by
        have := sizeL_descend (a := b) hj; omega
      -- descent inside the shuffle above one input of the root
      have child : ∀ (b : Nat) (c : Sh), cs[b]? = some c →
          c ≠ greedyF f (descend ts j b) (L.map (restr j b)) →
          ∃ R₀, IsSh ts R₀ ∧ Step R₀ (.node j cs) ∧ ∀ a ∈ L, ∀ g, Inv ts a g → Inv ts R₀ g := by
        intro b c hbc hcne
        have hb : b < dj.length := hlen ▸ lt_of_getElem? hbc
        have hX' : ∀ a ∈ L.map (restr j b), ∀ g, Inv (descend ts j b) a g →
            Inv (descend ts j b) c g := by
          intro a' ha' g' hg'
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
          have h1 := hX a ha _ (inv_of_restr (hL a ha) j b dj g' hj hb hg')
          have h2 := restr_of_inv hR hj h1
          rwa [restr_self hbc] at h2
        obtain ⟨c₀, hc₀, hst, hX₀⟩ := ih (descend ts j b) (hsz b) (SFL_descend hsf j b) _
          (restr_mem hL hj hb) c (hch b c hbc) hX' hcne
        refine ⟨.node j (cs.set b c₀), ?_, ?_, ?_⟩
        · refine .node hj (by simp [hlen]) ?_
          intro a d hd
          by_cases e : a = b
          · subst e; rw [getElem?_set_of hbc] at hd; cases hd; exact hc₀
          · rw [List.getElem?_set_ne (Ne.symm e)] at hd; exact hch a d hd
        · have := Step.cong j b (cs.set b c₀) c₀ c (getElem?_set_of hbc) hst
          rwa [List.set_set, set_self_of hbc] at this
        · intro a ha g hg
          rcases inv_decomp (hL a ha) j dj g hj hg with hr | hu | ⟨b', g', hb', rfl, hg'⟩
          · exact .root hr
          · exact absurd ⟨a, ha, g.1, g.2.2, hu ▸ hg⟩ hjb
          · by_cases e : b' = b
            · subst e
              exact .lift (getElem?_set_of hbc) (hX₀ _ (List.mem_map_of_mem ha) g' hg')
            · have hb'' : b' < cs.length := hlen ▸ hb'
              have hcs := List.getElem?_eq_getElem hb''
              have h2 := restr_of_inv hR hj (hX a ha _ hg)
              rw [restr_self hcs] at h2
              exact .lift (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hcs) h2
      have hlj : l ≤ j := by
        apply Classical.byContradiction; intro h
        exact hjb (hmin j (by omega) (by rw [hj]; intro e; cases e))
      cases hl : tr ts l with
      | leaf => exact absurd hl hn
      | node dl =>
      rcases Nat.lt_or_eq_of_le hlj with hlt | rfl
      · -- l < j: Step 1, then either descend in a child or exchange at the root
        have hlj' : l ≠ j := Nat.ne_of_lt hlt
        have step1 : ∀ b, b < dj.length →
            choice (descend ts j b) (L.map (restr j b)) = some l := by
          intro b hb
          refine choice_eq (by rw [tr_descend_ne hlj']; exact hn) ?_ ?_
          · intro ⟨a', ha', lam, u', hinv⟩
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
            have := inv_of_restr (hL a ha) j b dj _ hj hb hinv
            simp only [liftT, liftL_of_ne (u := (l, [])) hlj'] at this
            exact hnb ⟨a, ha, _, _, this⟩
          · intro i hil hi
            have hij : i ≠ j := Nat.ne_of_lt (Nat.lt_trans hil hlt)
            rw [tr_descend_ne hij] at hi
            obtain ⟨a, ha, lam, u', hinv⟩ := hmin i hil hi
            cases hti : tr ts i with
            | leaf => exact absurd hti hi
            | node di =>
            obtain ⟨lam'', u'', hres⟩ := blocked_restr (hL a ha) i l j b di dl dj lam u' hsf
              hil hlt hti hl hj hb (fun lam' h' => hnb ⟨a, ha, _, _, h'⟩) hinv
            exact ⟨_, List.mem_map_of_mem ha, lam'', u'', hres⟩
        by_cases hall : ∀ (b : Nat) (c : Sh), cs[b]? = some c →
            c = greedyF f (descend ts j b) (L.map (restr j b))
        · -- every child is a lazy shuffle, whose root is a copy of `v_l`: exchange
          have hks : ∀ (b : Nat) (c : Sh), cs[b]? = some c →
              ∃ ks : List Sh, c = Sh.node l ks ∧ ks.length = dl.length := by
            intro b c hbc
            have hb : b < dj.length := hlen ▸ lt_of_getElem? hbc
            rw [hall b c hbc]
            cases f with
            | zero => have := hsz b; omega
            | succ f' =>
              rw [greedyF_some (step1 b hb)]
              exact ⟨_, rfl, by simp [tr_descend_ne hlj', hl, PT.arity]⟩
          have hm0 : 0 < dl.length := by
            have := hsf l; rw [hl] at this
            cases this with
            | node hne _ => exact List.length_pos_iff.mpr hne
          let Gf : Nat → Nat → Sh := fun a b => kidAt (cs.getD b .leaf) a
          have hReq : Sh.node j cs = upperSh l j dl.length dj.length Gf := by
            unfold upperSh; congr 1
            apply List.ext_getElem?
            intro b
            by_cases hb : b < dj.length
            · rw [getElem?_range_map_of _ hb]
              have hcs := List.getElem?_eq_getElem (hlen ▸ hb : b < cs.length)
              obtain ⟨ks, hks1, hks2⟩ := hks b _ hcs
              rw [hcs, hks1]; congr 2
              simp only [Gf, List.getD_eq_getElem?_getD, hcs, Option.getD_some, hks1, kidAt]
              exact (range_map_getD hks2).symm
            · rw [List.getElem?_eq_none (l := cs) (by omega),
                List.getElem?_eq_none (by simp; omega)]
          refine ⟨lowerSh l j dl.length dj.length Gf, ?_, ?_, ?_⟩
          · unfold lowerSh
            refine .node hl (by simp) ?_
            intro a d hd
            obtain ⟨ha, rfl⟩ := getElem?_range_map hd
            refine .node (by rw [tr_descend_ne (Ne.symm hlj')]; exact hj) (by simp) ?_
            intro b e he
            obtain ⟨hb, rfl⟩ := getElem?_range_map he
            have hcs := List.getElem?_eq_getElem (hlen ▸ hb : b < cs.length)
            obtain ⟨ks, hks1, hks2⟩ := hks b _ hcs
            have hsh := hch b _ hcs
            rw [hks1] at hsh
            obtain ⟨_, _, _, hksh⟩ := hsh.node_inv
            have hka := List.getElem?_eq_getElem (hks2 ▸ ha : a < ks.length)
            have := hksh a _ hka
            rw [descend_comm _ _ (Ne.symm hlj')] at this
            simp only [Gf, List.getD_eq_getElem?_getD, hcs, Option.getD_some, hks1, kidAt, hka]
            exact this
          · rw [hReq]; exact Step.root l j dl.length dj.length Gf hlt hm0
          · intro a ha g hg
            have h1 := hX a ha g hg
            rw [hReq] at h1
            rcases inv_root_up hlj' hl rfl hj rfl h1 with h2 | ⟨h2, h3⟩
            · exact h2
            · exact absurd (⟨a, ha, g.1, g.2.2, by rw [← h2]; exact hg⟩ : Blocked ts L l) hnb
        · apply Classical.byContradiction; intro hno
          apply hall; intro b c hbc
          apply Classical.byContradiction; intro hcne
          exact hno (child b c hbc hcne)
      · -- l = j: some child differs from the lazy one
        apply Classical.byContradiction; intro hno
        apply hne; congr 1
        apply List.ext_getElem?
        intro b
        by_cases hb : b < cs.length
        · rw [List.getElem?_eq_getElem hb, getElem?_range_map_of _ (by
            rw [hj]; simp [PT.arity]; omega)]
          congr 1
          apply Classical.byContradiction; intro hcne
          exact hno (child b _ (List.getElem?_eq_getElem hb) hcne)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
            rw [List.length_map, List.length_range, hj]; simp [PT.arity]; omega)]

/-- Exchanges stay among shuffles (Def. kintercambio: the result is a shuffle). -/
theorem isSh_step {R R' : Sh} (hs : Step R R') : ∀ ts, IsSh ts R → IsSh ts R' := by
  induction hs with
  | root i j m n G hij hm =>
    intro ts h
    have hij' : i ≠ j := Nat.ne_of_lt hij
    obtain ⟨di, hi, hmi, hch⟩ := h.node_inv
    simp only [List.length_map, List.length_range] at hmi
    have h0 := hch 0 _ (getElem?_range_map_of _ hm)
    obtain ⟨dj, hj, hnj, _⟩ := h0.node_inv
    rw [tr_descend_ne (Ne.symm hij')] at hj
    simp only [List.length_map, List.length_range] at hnj
    refine .node hj (by simp [hnj]) ?_
    intro b c hc
    obtain ⟨hb, rfl⟩ := getElem?_range_map hc
    refine .node (by rw [tr_descend_ne hij']; exact hi) (by simp [hmi]) ?_
    intro a d hd
    obtain ⟨ha, rfl⟩ := getElem?_range_map hd
    obtain ⟨_, _, _, hch'⟩ := (hch a _ (getElem?_range_map_of _ ha)).node_inv
    have := hch' b _ (getElem?_range_map_of _ hb)
    rwa [descend_comm _ _ hij'] at this
  | cong i b cs c c' hc _ ih =>
    intro ts h
    obtain ⟨di, hi, hlen, hch⟩ := h.node_inv
    refine .node hi (by simp [hlen]) ?_
    intro a d hd
    by_cases e : a = b
    · subst e; rw [getElem?_set_of hc] at hd; cases hd
      exact ih _ (hch a c hc)
    · rw [List.getElem?_set_ne (Ne.symm e)] at hd; exact hch a d hd

/-! ### Finiteness: a list of all the shuffles -/

theorem mem_prodLists {β : Type} : ∀ (Ls : List (List β)) (cs : List β), cs.length = Ls.length →
    (∀ (a : Nat) (c : β) (L : List β), cs[a]? = some c → Ls[a]? = some L → c ∈ L) →
    cs ∈ prodLists Ls := by
  intro Ls
  induction Ls with
  | nil => intro cs h _; cases cs with
    | nil => simp [prodLists]
    | cons _ _ => simp at h
  | cons L Ls ih =>
    intro cs h hm
    cases cs with
    | nil => simp at h
    | cons c cs =>
      simp only [prodLists, List.mem_flatMap, List.mem_map]
      refine ⟨c, hm 0 c L rfl rfl, cs, ih cs (by simpa using h) ?_, rfl⟩
      intro a c' L' h1 h2
      exact hm (a + 1) c' L' h1 h2

theorem exists_enum : ∀ f ts, PT.sizeL ts < f → ∃ U : List Sh, ∀ R, IsSh ts R → R ∈ U := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf
    have hE : ∀ i a, ∃ U : List Sh, ∀ R, IsSh (descend ts i a) R →
        (∃ ds, tr ts i = .node ds) → R ∈ U := by
      intro i a
      by_cases h : ∃ ds, tr ts i = .node ds
      · obtain ⟨ds, hds⟩ := h
        obtain ⟨U, hU⟩ := ih (descend ts i a) (by have := sizeL_descend (a := a) hds; omega)
        exact ⟨U, fun R hR _ => hU R hR⟩
      · exact ⟨[], fun R _ h' => absurd h' h⟩
    let E := fun i a => Classical.choose (hE i a)
    refine ⟨.leaf :: (List.range ts.length).flatMap (fun i =>
      (prodLists ((List.range (tr ts i).arity).map (E i))).map (Sh.node i)), ?_⟩
    intro R hR
    cases R with
    | leaf => exact List.mem_cons_self ..
    | node i cs =>
      obtain ⟨ds, hi, hlen, hch⟩ := hR.node_inv
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr
        (lt_length_of_tr (by rw [hi]; intro e; cases e)), List.mem_map.mpr ⟨cs, ?_, rfl⟩⟩)
      refine mem_prodLists _ _ (by simp [hi, PT.arity, hlen]) ?_
      intro a c L hc hL
      obtain ⟨_, rfl⟩ := getElem?_range_map hL
      exact Classical.choose_spec (hE i a) c (hch a c hc) ⟨ds, hi⟩

/-! ### The greedy system of k-fold shuffles -/

/-- The k-fold shuffles of `ts`. -/
abbrev ShOf (ts : List PT) : Type := {R : Sh // IsSh ts R}

noncomputable def allShuffles (ts : List PT) : List Sh :=
  Classical.choose (exists_enum (PT.sizeL ts + 1) ts (Nat.lt_succ_self _))

noncomputable def univ (ts : List PT) : List (ShOf ts) :=
  (allShuffles ts).filterMap fun R =>
    @dite _ (IsSh ts R) (Classical.propDecidable _) (fun h => some ⟨R, h⟩) (fun _ => none)

theorem mem_univ {ts : List PT} (x : ShOf ts) : x ∈ univ ts := by
  refine List.mem_filterMap.mpr ⟨x.1, Classical.choose_spec
    (exists_enum (PT.sizeL ts + 1) ts (Nat.lt_succ_self _)) x.1 x.2, ?_⟩
  simp [x.2]

noncomputable def subB (ts : List PT) (x y : ShOf ts) : Bool :=
  @decide (∀ g, Inv ts x.1 g → Inv ts y.1 g) (Classical.propDecidable _)

theorem subB_iff {ts : List PT} {x y : ShOf ts} :
    subB ts x y = true ↔ ∀ g, Inv ts x.1 g → Inv ts y.1 g := by
  unfold subB; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Potential: the number of shuffles whose inversion set is contained in that of `R`. -/
noncomputable def rankSh (ts : List PT) (R : ShOf ts) : Nat := (univ ts).countP (subB ts · R)

theorem countP_lt {α : Type} (p q : α → Bool) (hpq : ∀ x, p x = true → q x = true) :
    ∀ U : List α, ∀ x0 ∈ U, q x0 = true → p x0 = false → U.countP p < U.countP q := by
  intro U
  induction U with
  | nil => intro x0 h; cases h
  | cons y U ih =>
    intro x0 hx hq hp
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := List.countP_mono_left (l := U) (fun x _ => hpq x)
      simp [hq, hp]; omega
    · have := ih x0 hx hq hp
      by_cases hy : p y = true
      · simp [hy, hpq y hy]; omega
      · have hy' : p y = false := by simpa using hy
        simp only [hy', Bool.false_eq_true, ite_false]
        omega

/-- The exchange order on the k-fold shuffles of a list of stump-free trees,
with branch inversions, the lazy shuffle and the key lemma, is a greedy system. -/
noncomputable def system (ts : List PT) (hsf : SFL ts) : GreedySystem (ShOf ts) Tri where
  inv R g := Inv ts R.1 g
  step R R' := Step R.1 R'.1
  rank := rankSh ts
  step_rank := by
    intro a b hs
    obtain ⟨hmono, g, hg1, hg2⟩ := step_inv hs ts hsf a.2 b.2
    refine countP_lt (subB ts · a) (subB ts · b) (fun x hx => subB_iff.mpr fun g h =>
      hmono g (subB_iff.mp hx g h)) _ b (mem_univ b) (subB_iff.mpr fun _ h => h) ?_
    cases h : subB ts b a
    · rfl
    · exact absurd (subB_iff.mp h g hg1) hg2
  step_mono := fun {a b} {g} hs hg => (step_inv hs ts hsf a.2 b.2).1 g hg
  step_strict := fun {a b} hs => (step_inv hs ts hsf a.2 b.2).2
  greedy L := ⟨greedyF (PT.sizeL ts + 1) ts (L.map (·.1)),
    greedyF_isSh _ ts (Nat.lt_succ_self _) _ (fun R hR => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hR; exact x.2)⟩
  greedy_cover := by
    intro L a g ha hg
    exact greedyF_cover _ ts (Nat.lt_succ_self _) _ (fun R hR => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hR; exact x.2) a.1 (List.mem_map_of_mem ha) g hg
  greedy_descent := by
    intro L R hX hne
    obtain ⟨R₀, hR₀, hst, hX₀⟩ := descent _ ts (Nat.lt_succ_self _) hsf (L.map (·.1))
      (fun R hR => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hR; exact x.2) R.1 R.2
      (fun a ha g hg => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hX x hx g hg)
      (fun e => hne (Subtype.ext e))
    exact ⟨⟨R₀, hR₀⟩, hst, fun a ha g hg => hX₀ a.1 (List.mem_map_of_mem ha) g hg⟩

/-! ### Main results for k-fold shuffles of stump-free trees -/

section main
variable (ts : List PT)

/-- The exchange order: reflexive-transitive closure of the ascending exchanges. -/
abbrev exLe (a b : ShOf ts) : Prop := Le (fun x y : ShOf ts => Step x.1 y.1) a b

/-- Thm. kreticulo (i): the exchange order is inclusion of branch inversion sets. -/
theorem exLe_iff_inv_subset (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    exLe ts a b ↔ ∀ g, Inv ts a.1 g → Inv ts b.1 g :=
  (system ts (SFL_of_mem hsf)).le_iff_subset a b

/-- Prop. kfamilias (ii), last statement: `R ↦ Inv(R)` is injective. -/
theorem inv_injective (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts)
    (h : ∀ g, Inv ts a.1 g ↔ Inv ts b.1 g) : a = b :=
  (system ts (SFL_of_mem hsf)).le_antisymm
    ((exLe_iff_inv_subset ts hsf a b).mpr fun g hg => (h g).mp hg)
    ((exLe_iff_inv_subset ts hsf b a).mpr fun g hg => (h g).mpr hg)

/-- Thm. kreticulo (ii): the lazy shuffle of `⋃_{R ∈ L} Inv(R)` is the least
upper bound of the family `L` (for `L = []`, the minimum). -/
theorem lazy_isLUB (hsf : ∀ t ∈ ts, t.SF) (L : List (ShOf ts)) :
    (∀ a ∈ L, exLe ts a ((system ts (SFL_of_mem hsf)).greedy L)) ∧
    ∀ u, (∀ a ∈ L, exLe ts a u) → exLe ts ((system ts (SFL_of_mem hsf)).greedy L) u :=
  (system ts (SFL_of_mem hsf)).greedy_isLUB L

/-- Thm. kreticulo (i), second statement: `G(Inv(R)) = R`. -/
theorem lazy_inv_self (hsf : ∀ t ∈ ts, t.SF) (a : ShOf ts) :
    (system ts (SFL_of_mem hsf)).greedy [a] = a :=
  (system ts (SFL_of_mem hsf)).greedy_single a

/-- Thm. kreticulo (iii) (Conj. kreticulo): the exchange order on the k-fold
shuffles of any list of stump-free trees is a lattice. -/
theorem exchange_isLattice (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    (∃ j, exLe ts a j ∧ exLe ts b j ∧ ∀ u, exLe ts a u → exLe ts b u → exLe ts j u) ∧
    (∃ m, exLe ts m a ∧ exLe ts m b ∧ ∀ x, exLe ts x a → exLe ts x b → exLe ts x m) :=
  (system ts (SFL_of_mem hsf)).isLattice (univ ts) mem_univ a b

end main

/-! ### Faithfulness: `IsSh` is the shuffle generator of `ShuffleKLattice.lean`

The following definitions are copied literally from Part 2 of
`ShuffleKLattice.lean` (states `e` are tuples of edge paths, `cur ts e i` the
current subtree `S_i[e_i]`). `mem_allSh_iff` shows that `allSh ts` lists
exactly the `R` with `IsSh ts R`. -/

abbrev State := List (List Nat)

def PT.sub : PT → List Nat → PT
  | t, [] => t
  | .leaf, _ :: _ => .leaf
  | .node cs, j :: p => (cs.getD j .leaf).sub p

def PT.isLeaf : PT → Bool
  | .leaf => true
  | .node _ => false

def push (e : State) (i j : Nat) : State := e.set i (e.getD i [] ++ [j])

def cur (ts : List PT) (e : State) (i : Nat) : PT := (ts.getD i .leaf).sub (e.getD i [])

/-- All k-fold shuffles above the state `e`. -/
def gen (ts : List PT) : Nat → State → List Sh
  | 0, _ => []
  | fuel + 1, e =>
    if (List.range ts.length).all (fun i => (cur ts e i).isLeaf) then [.leaf] else
    (List.range ts.length).flatMap fun i =>
      match cur ts e i with
      | .leaf => []
      | .node cs =>
        (prodLists ((List.range cs.length).map fun j => gen ts fuel (push e i j))).map (Sh.node i)

def fuelOf (ts : List PT) : Nat := PT.sizeL ts + 2

def init (ts : List PT) : State := List.replicate ts.length []

def allSh (ts : List PT) : List Sh := gen ts (fuelOf ts) (init ts)

/-- The list of current subtrees at the state `e`. -/
def curs (ts : List PT) (e : State) : List PT := (List.range ts.length).map (cur ts e)

theorem sub_leaf (p : List Nat) : PT.leaf.sub p = .leaf := by
  cases p <;> rfl

theorem sub_append_single : ∀ (t : PT) (p : List Nat) (j : Nat),
    t.sub (p ++ [j]) = (t.sub p).kid j := by
  intro t p
  induction p generalizing t with
  | nil => intro j; cases t <;> simp [PT.sub, PT.kid, sub_leaf]
  | cons a p ih =>
    intro j
    cases t with
    | leaf => simp [PT.sub, sub_leaf, PT.kid]
    | node cs => simp only [List.cons_append, PT.sub]; exact ih _ j

theorem tr_curs (ts : List PT) (e : State) (i : Nat) : tr (curs ts e) i = cur ts e i := by
  unfold tr curs
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < ts.length
  · rw [getElem?_range_map_of _ hi]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [cur, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), sub_leaf]

theorem eq_of_tr {a b : List PT} (hl : a.length = b.length) (h : ∀ l, tr a l = tr b l) : a = b := by
  apply List.ext_getElem?
  intro l
  by_cases hla : l < a.length
  · have := h l
    simp only [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hla,
      List.getElem?_eq_getElem (hl ▸ hla : l < b.length), Option.getD_some] at this
    rw [List.getElem?_eq_getElem hla, List.getElem?_eq_getElem (hl ▸ hla : l < b.length), this]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem curs_push {ts : List PT} {e : State} (he : e.length = ts.length) {i : Nat}
    (hi : i < ts.length) (j : Nat) : curs ts (push e i j) = descend (curs ts e) i j := by
  apply eq_of_tr (by simp [curs, descend])
  intro l
  rw [tr_curs, tr_descend, tr_curs, tr_curs]
  unfold cur push
  by_cases e1 : l = i
  · subst e1
    simp only [ite_true]
    rw [List.getD_eq_getElem?_getD (l := e.set l _), List.getElem?_set_self (by omega),
      Option.getD_some, sub_append_single]
  · simp only [e1, ite_false]
    rw [List.getD_eq_getElem?_getD (l := List.set e i _), List.getElem?_set_ne (Ne.symm e1),
      ← List.getD_eq_getElem?_getD]

theorem curs_init (ts : List PT) : curs ts (init ts) = ts := by
  apply eq_of_tr (by simp [curs])
  intro l
  rw [tr_curs]
  unfold cur init tr
  rw [List.getD_eq_getElem?_getD (l := List.replicate _ _)]
  by_cases hl : l < ts.length
  · rw [List.getElem?_replicate]; simp [hl, PT.sub]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [PT.sub]

theorem mem_prodLists_iff {β : Type} : ∀ (Ls : List (List β)) (cs : List β),
    cs ∈ prodLists Ls ↔ cs.length = Ls.length ∧
      ∀ (a : Nat) (c : β) (L : List β), cs[a]? = some c → Ls[a]? = some L → c ∈ L := by
  intro Ls
  induction Ls with
  | nil =>
    intro cs
    constructor
    · intro h; simp [prodLists] at h; subst h; simp
    · intro ⟨h, _⟩; exact mem_prodLists [] cs h (by simp)
  | cons L Ls ih =>
    intro cs
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => mem_prodLists _ cs h1 h2⟩
    simp only [prodLists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨c, hc, cs', hcs', rfl⟩ := h
    obtain ⟨h1, h2⟩ := (ih cs').mp hcs'
    refine ⟨by simp [h1], ?_⟩
    intro a c' L' ha hL'
    cases a with
    | zero => simp at ha hL'; subst ha; subst hL'; exact hc
    | succ a => exact h2 a c' L' ha hL'

theorem all_isLeaf_iff (ts : List PT) (e : State) :
    ((List.range ts.length).all fun i => (cur ts e i).isLeaf) = true ↔
      ∀ l, tr (curs ts e) l = .leaf := by
  rw [List.all_eq_true]
  constructor
  · intro h l
    rw [tr_curs]
    by_cases hl : l < ts.length
    · have := h l (List.mem_range.mpr hl)
      cases hc : cur ts e l with
      | leaf => rfl
      | node _ => rw [hc] at this; cases this
    · simp [cur, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl), sub_leaf]
  · intro h i _
    have := h i
    rw [tr_curs] at this
    rw [this]; rfl

theorem gen_iff (ts : List PT) : ∀ fuel (e : State), e.length = ts.length →
    PT.sizeL (curs ts e) < fuel → ∀ R, R ∈ gen ts fuel e ↔ IsSh (curs ts e) R := by
  intro fuel
  induction fuel with
  | zero => intro e _ h; omega
  | succ fuel ih =>
    intro e he hf R
    have hlen : (curs ts e).length = ts.length := by simp [curs]
    unfold gen
    by_cases hall : ((List.range ts.length).all fun i => (cur ts e i).isLeaf) = true
    · simp only [hall, ↓reduceIte]
      have hall' := (all_isLeaf_iff ts e).mp hall
      simp only [List.mem_singleton]
      exact ⟨fun h => h ▸ .leaf hall', fun h => h.eq_leaf hall'⟩
    · simp only [hall, ↓reduceIte, Bool.false_eq_true]
      have hnall : ¬ ∀ l, tr (curs ts e) l = .leaf := fun h => hall ((all_isLeaf_iff ts e).mpr h)
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨i, hi, hR⟩
        have hi' := List.mem_range.mp hi
        cases hc : cur ts e i with
        | leaf => rw [hc] at hR; cases hR
        | node ds =>
          rw [hc] at hR
          obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hR
          obtain ⟨h1, h2⟩ := (mem_prodLists_iff _ cs).mp hcs
          refine .node (by rw [tr_curs, hc]) (by simpa using h1) ?_
          intro a c hac
          have ha : a < ds.length := by have := lt_of_getElem? hac; simp at h1; omega
          have hmem := h2 a c _ hac (getElem?_range_map_of _ ha)
          have hpush := curs_push he hi' a
          have hsz : PT.sizeL (curs ts (push e i a)) < fuel := by
            rw [hpush]
            have := sizeL_descend (a := a) (by rw [tr_curs, hc] : tr (curs ts e) i = .node ds)
            omega
          rw [← hpush]
          exact (ih _ (by simp [push, he]) hsz c).mp hmem
      · intro hR
        cases R with
        | leaf => exact absurd hR.leaf_inv hnall
        | node i cs =>
          obtain ⟨ds, hi, h1, h2⟩ := hR.node_inv
          have hi' : i < ts.length := hlen ▸ lt_length_of_tr (by rw [hi]; intro e; cases e)
          rw [tr_curs] at hi
          refine ⟨i, List.mem_range.mpr hi', ?_⟩
          rw [hi]
          refine List.mem_map.mpr ⟨cs, (mem_prodLists_iff _ cs).mpr ⟨by simpa using h1, ?_⟩, rfl⟩
          intro a c L hac hL
          obtain ⟨ha, rfl⟩ := getElem?_range_map hL
          have hpush := curs_push he hi' a
          have hsz : PT.sizeL (curs ts (push e i a)) < fuel := by
            rw [hpush]
            have := sizeL_descend (a := a) (by rw [tr_curs, hi] : tr (curs ts e) i = .node ds)
            omega
          refine (ih _ (by simp [push, he]) hsz c).mpr ?_
          rw [hpush]; exact h2 a c hac

/-- `IsSh` is exactly the executable shuffle generator of `ShuffleKLattice.lean`. -/
theorem mem_allSh_iff (ts : List PT) (R : Sh) : R ∈ allSh ts ↔ IsSh ts R := by
  have := gen_iff ts (fuelOf ts) (init ts) (by simp [init])
    (by rw [curs_init]; unfold fuelOf; omega) R
  rwa [curs_init] at this

/-! ### Faithfulness: `Inv` is the set of branch inversions defined by words -/

mutual
/-- The word `W_λ(R)`: the letters (absolute vertices `(tree, path)`) of which the
vertices on the path from the root of `R` to the leaf `λ` are copies. -/
def word : Sh → Br → List Letter
  | .leaf, _ => []
  | .node i cs, lam =>
    match lam i with
    | [] => []
    | a :: p => (i, []) :: (wordAt cs a (upd lam i p)).map (liftL i a)
def wordAt : List Sh → Nat → Br → List Letter
  | [], _, _ => []
  | c :: _, 0, lam => word c lam
  | _ :: cs, a + 1, lam => wordAt cs a lam
end

/-- `Before w x y`: the letter `x` occurs in `w` before the letter `y`. -/
inductive Before : List Letter → Letter → Letter → Prop
  | head {x y : Letter} {w : List Letter} : y ∈ w → Before (x :: w) x y
  | tail {z x y : Letter} {w : List Letter} : Before w x y → Before (z :: w) x y

/-- The paper's definition: `(λ, u, u') ∈ Inv(R)` iff `λ` is a branch,
`t(u) < t(u')` and `u'` precedes `u` in `W_λ(R)`. -/
def InvW (ts : List PT) (R : Sh) (g : Tri) : Prop :=
  IsBranch ts g.1 ∧ g.2.1.1 < g.2.2.1 ∧ Before (word R g.1) g.2.2 g.2.1

theorem wordAt_eq {c : Sh} {lam : Br} : ∀ (cs : List Sh) (a : Nat), cs[a]? = some c →
    wordAt cs a lam = word c lam := by
  intro cs
  induction cs with
  | nil => intro a h; cases h
  | cons d cs ih =>
    intro a h
    cases a with
    | zero => simp at h; subst h; simp [wordAt]
    | succ a => simp only [wordAt]; exact ih a (by simpa using h)

theorem word_node {i a : Nat} {cs : List Sh} {c : Sh} {lam : Br} {p : List Nat}
    (hl : lam i = a :: p) (hc : cs[a]? = some c) :
    word (.node i cs) lam = (i, []) :: (word c (upd lam i p)).map (liftL i a) := by
  simp only [word, hl, wordAt_eq cs a hc]

theorem before_map_inv (f : Letter → Letter) :
    ∀ (w : List Letter) (x y : Letter), Before (w.map f) x y →
      ∃ x0 y0, x = f x0 ∧ y = f y0 ∧ Before w x0 y0 := by
  intro w
  induction w with
  | nil => intro x y h; cases h
  | cons z w ih =>
    intro x y h
    cases h with
    | head hy =>
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
      exact ⟨z, y0, rfl, rfl, .head hy0⟩
    | tail h =>
      obtain ⟨x0, y0, rfl, rfl, h'⟩ := ih x y h
      exact ⟨x0, y0, rfl, rfl, .tail h'⟩

theorem before_map (f : Letter → Letter) : ∀ (w : List Letter) (x y : Letter),
    Before w x y → Before (w.map f) (f x) (f y) := by
  intro w x y h
  induction h with
  | head hy => exact .head (List.mem_map_of_mem hy)
  | tail _ ih => exact .tail ih

theorem upd_lift_back {lam : Br} {i a : Nat} {p : List Nat} (hl : lam i = a :: p) :
    upd (upd lam i p) i (a :: upd lam i p i) = lam := by
  rw [upd_same, upd_upd, upd_eq_self hl]

/-- The letters of `W_λ(R)` are those of the chains of `λ`. -/
theorem mem_word {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ lam u, IsBranch ts lam → (u ∈ word R lam ↔ InChain lam u) := by
  induction h with
  | @leaf ts hl =>
    intro lam u hb
    simp only [word, List.not_mem_nil, false_iff]
    intro ⟨r, hr, he⟩
    have := hb u.1
    rw [hl] at this
    rw [this.leaf_inv] at he
    exact hr (List.append_eq_nil_iff.mp he.symm).2
  | @node ts i ds cs hi hlen hch ih =>
    intro lam u hb
    obtain ⟨a, p, hp, ha, hb'⟩ := branch_descend hb hi
    have hc := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
    rw [word_node hp hc, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨u0, hu0, rfl⟩)
      · exact inChain_root (by rw [hp]; exact List.cons_ne_nil _ _)
      · have := inChain_lift ((ih a _ hc _ u0 hb').mp hu0) i a
        rwa [upd_lift_back hp] at this
    · intro hu
      by_cases e : u = (i, [])
      · exact .inl e
      · obtain ⟨u0, hu0, hc0⟩ := inChain_unlift hu hp e
        exact .inr ⟨u0, (ih a _ hc _ u0 hb').mpr hc0, hu0⟩

/-- The recursive `Inv` is the paper's set of branch inversions. -/
theorem inv_iff_invW {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ g, Inv ts R g ↔ InvW ts R g := by
  have hmw := mem_word h
  induction h with
  | leaf _ =>
    intro g
    simp only [InvW, word]
    exact ⟨fun h => absurd h not_inv_leaf, fun ⟨_, _, h⟩ => by cases h⟩
  | @node ts i ds cs hi hlen hch ih =>
    intro g
    constructor
    · intro hg
      rcases inv_node_iff.mp hg with hr | ⟨a, c, g', hc, rfl, hg'⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hr
        obtain ⟨a, p, hp, ha, _⟩ := branch_descend h2 hi
        have hc := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
        refine ⟨h2, by rw [h1]; exact h3, ?_⟩
        have hmem := (hmw g.1 g.2.1 h2).mpr h4
        rw [word_node hp hc] at hmem ⊢
        rw [h1]
        refine .head ?_
        rcases List.mem_cons.mp hmem with e | e
        · rw [e] at h3; exact absurd h3 (Nat.lt_irrefl _)
        · exact e
      · obtain ⟨h1, h2, h3⟩ := (ih a c hc (mem_word (hch a c hc)) g').mp hg'
        have ha : a < ds.length := hlen ▸ lt_of_getElem? hc
        refine ⟨branch_ascend h1 hi ha, by simp only [liftT, liftL_fst]; exact h2, ?_⟩
        have hp : (liftT i a g').1 i = a :: g'.1 i := liftT_fst_at i a g'
        have e : upd (liftT i a g').1 i (g'.1 i) = g'.1 := by
          simp only [liftT, upd_upd]; exact upd_eq_self rfl
        rw [word_node hp hc, e]
        exact .tail (before_map _ _ _ _ h3)
    · obtain ⟨lam, u, u'⟩ := g
      intro ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      obtain ⟨a, p, hp, ha, hb'⟩ := branch_descend h1 hi
      have hc := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
      rw [word_node hp hc] at h3
      cases h3 with
      | head hu =>
        refine .root ⟨rfl, h1, h2, ?_⟩
        exact (hmw lam u h1).mp (by rw [word_node hp hc]; exact List.mem_cons_of_mem _ hu)
      | tail h3 =>
        obtain ⟨u0', u0, rfl, rfl, h4⟩ :=
          before_map_inv _ _ _ _ h3
        have hinv : Inv (descend ts i a) cs[a] (upd lam i p, u0, u0') :=
          (ih a _ hc (mem_word (hch a _ hc)) _).mpr
            ⟨hb', by rw [← liftL_fst i a u0, ← liftL_fst i a u0']; exact h2, h4⟩
        have := Inv.lift hc hinv
        have eg : liftT i a (upd lam i p, u0, u0') = (lam, liftL i a u0, liftL i a u0') := by
          simp only [liftT, upd_same, upd_upd, upd_eq_self hp]
        rwa [eg] at this

section mainW
variable (ts : List PT)

/-- Thm. kreticulo (i) and Cor. kmultinomial with the paper's (word-based)
definition of `Inv`: `R ≤ R'` iff `Inv_λ(R) ⊆ Inv_λ(R')` for every branch `λ`. -/
theorem exLe_iff_invW_subset (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    exLe ts a b ↔ ∀ g, InvW ts a.1 g → InvW ts b.1 g := by
  rw [exLe_iff_inv_subset ts hsf]
  constructor
  · intro h g hg
    exact (inv_iff_invW b.2 g).mp (h g ((inv_iff_invW a.2 g).mpr hg))
  · intro h g hg
    exact (inv_iff_invW b.2 g).mpr (h g ((inv_iff_invW a.2 g).mp hg))

/-- Prop. kfamilias, last statement: a shuffle is determined by the words of its
branches. -/
theorem word_injective (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts)
    (h : ∀ lam, IsBranch ts lam → word a.1 lam = word b.1 lam) : a = b := by
  apply inv_injective ts hsf a b
  intro g
  rw [inv_iff_invW a.2, inv_iff_invW b.2]
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h g.1 h1 ▸ h3⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (h g.1 h1).symm ▸ h3⟩

end mainW

/-! ### Faithfulness: `Step` is the exchange function `up` of `ShuffleKLattice.lean`

`headTree`, `arityOf`, `rootEx`, `up`, `upL` (and `kidAt` above) are copied
literally from Part 2 of `ShuffleKLattice.lean`. `step_iff_up`: on shuffles,
`Step R R'` iff `R' ∈ up R`. -/

def headTree : Sh → Option Nat
  | .leaf => none
  | .node j _ => some j

def arityOf : Sh → Nat
  | .leaf => 0
  | .node _ ds => ds.length

/-- The exchange at the root, if it is ascending. -/
def rootEx (i : Nat) (cs : List Sh) : List Sh :=
  match cs with
  | [] => []
  | c :: _ =>
    match headTree c with
    | none => []
    | some j =>
      if i < j ∧ cs.all (fun d => headTree d == some j) then
        [Sh.node j ((List.range (arityOf c)).map fun b => Sh.node i (cs.map fun d => kidAt d b))]
      else []

mutual
/-- All shuffles obtained by one ascending exchange. -/
def up : Sh → List Sh
  | .leaf => []
  | .node i cs => rootEx i cs ++ (upL cs).map (Sh.node i)
def upL : List Sh → List (List Sh)
  | [] => []
  | c :: cs => (up c).map (· :: cs) ++ (upL cs).map (c :: ·)
end

theorem mem_upL_iff : ∀ (cs cs' : List Sh), cs' ∈ upL cs ↔
    ∃ b c c', cs[b]? = some c ∧ c' ∈ up c ∧ cs' = cs.set b c' := by
  intro cs
  induction cs with
  | nil => intro cs'; simp [upL]
  | cons c cs ih =>
    intro cs'
    simp only [upL, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨c', hc', rfl⟩ | ⟨cs'', hcs'', rfl⟩)
      · exact ⟨0, c, c', rfl, hc', rfl⟩
      · obtain ⟨b, d, d', hd, hd', rfl⟩ := (ih cs'').mp hcs''
        exact ⟨b + 1, d, d', by simpa using hd, hd', rfl⟩
    · rintro ⟨b, d, d', hd, hd', rfl⟩
      cases b with
      | zero => simp at hd; subst hd; exact .inl ⟨d', hd', rfl⟩
      | succ b => exact .inr ⟨cs.set b d', (ih _).mpr ⟨b, d, d', by simpa using hd, hd', rfl⟩, rfl⟩

theorem mem_up_node {i : Nat} {cs : List Sh} {R' : Sh} :
    R' ∈ up (.node i cs) ↔ R' ∈ rootEx i cs ∨ ∃ cs', cs' ∈ upL cs ∧ R' = .node i cs' := by
  simp only [up, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨cs', h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨cs', h, rfl⟩
  · rintro (h | ⟨cs', h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨cs', h, rfl⟩

theorem mem_rootEx {i : Nat} {cs : List Sh} {R' : Sh} (h : R' ∈ rootEx i cs) :
    ∃ c rest j, cs = c :: rest ∧ headTree c = some j ∧ i < j ∧
      (∀ d ∈ cs, headTree d = some j) ∧
      R' = .node j ((List.range (arityOf c)).map fun b => .node i (cs.map fun d => kidAt d b)) := by
  cases cs with
  | nil => simp [rootEx] at h
  | cons c rest =>
    cases hc : headTree c with
    | none => simp [rootEx, hc] at h
    | some j =>
      simp only [rootEx, hc] at h
      split at h
      · rename_i hcond
        obtain ⟨hij, hall⟩ := hcond
        rw [List.all_eq_true] at hall
        refine ⟨c, rest, j, rfl, hc, hij, fun d hd => by simpa using hall d hd, ?_⟩
        simpa using h
      · simp at h

theorem rootEx_of {i j : Nat} {cs rest : List Sh} {c : Sh} (hcs : cs = c :: rest)
    (hc : headTree c = some j) (hij : i < j) (hall : ∀ d ∈ cs, headTree d = some j) :
    rootEx i cs = [.node j ((List.range (arityOf c)).map fun b =>
      .node i (cs.map fun d => kidAt d b))] := by
  subst hcs
  have hall' : ((c :: rest).all fun d => headTree d == some j) = true := by
    rw [List.all_eq_true]; intro d hd; simp [hall d hd]
  simp only [rootEx, hc, hij, hall', and_self, ↓reduceIte]

theorem map_eq_range_map (f : Sh → Sh) (cs : List Sh) :
    cs.map f = (List.range cs.length).map fun a => f (cs.getD a .leaf) := by
  apply List.ext_getElem?
  intro a
  by_cases ha : a < cs.length
  · rw [getElem?_range_map_of _ ha, List.getElem?_map, List.getElem?_eq_getElem ha,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem up_of_step {R R' : Sh} (hs : Step R R') : R' ∈ up R := by
  induction hs with
  | root i j m n G hij hm =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold lowerSh
    rw [mem_up_node]; left
    have hcs : ((List.range (m' + 1)).map fun a => Sh.node j ((List.range n).map fun b => G a b)) =
        Sh.node j ((List.range n).map fun b => G 0 b) ::
          ((List.range m').map fun a => Sh.node j ((List.range n).map fun b => G (a + 1) b)) := by
      simp [List.range_succ_eq_map]
    rw [rootEx_of hcs rfl hij (fun d hd => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd; rfl)]
    simp only [List.mem_singleton, arityOf, List.length_map, List.length_range]
    unfold upperSh
    congr 1
    apply List.map_congr_left
    intro b hb
    have hb' := List.mem_range.mp hb
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    simp [kidAt, List.getD_eq_getElem?_getD, getElem?_range_map_of _ hb']
  | cong i b cs c c' hc _ ih =>
    rw [mem_up_node]; right
    exact ⟨cs.set b c', (mem_upL_iff cs _).mpr ⟨b, c, c', hc, ih, rfl⟩, rfl⟩

theorem step_of_up {ts : List PT} {R : Sh} (h : IsSh ts R) : ∀ R', R' ∈ up R → Step R R' := by
  induction h with
  | leaf => intro R' h; simp [up] at h
  | @node ts i ds cs hi hlen hch ih =>
    intro R' hR'
    rcases mem_up_node.mp hR' with h | ⟨cs', h, rfl⟩
    · obtain ⟨c, rest, j, hcs, hc, hij, hall, rfl⟩ := mem_rootEx h
      have hij' : i ≠ j := Nat.ne_of_lt hij
      cases c with
      | leaf => simp [headTree] at hc
      | node j' ks0 =>
      simp only [headTree, Option.some.injEq] at hc; subst hc
      have h0 := hch 0 _ (by rw [hcs]; rfl)
      obtain ⟨dj, hj, hk0, _⟩ := h0.node_inv
      rw [tr_descend_ne (Ne.symm hij')] at hj
      -- every child is a copy of `w` with the same arity
      have hks : ∀ (a : Nat) (d : Sh), cs[a]? = some d →
          ∃ ks : List Sh, d = Sh.node j' ks ∧ ks.length = dj.length := by
        intro a d hd
        have hdh := hall d (List.mem_of_getElem? hd)
        cases d with
        | leaf => simp [headTree] at hdh
        | node j'' ks =>
          simp only [headTree, Option.some.injEq] at hdh; subst hdh
          obtain ⟨dj', hj', hk, _⟩ := (hch a _ hd).node_inv
          rw [tr_descend_ne (Ne.symm hij'), hj] at hj'; cases hj'
          exact ⟨ks, rfl, hk⟩
      have hm : 0 < cs.length := by rw [hcs]; simp
      let G : Nat → Nat → Sh := fun a b => kidAt (cs.getD a .leaf) b
      have e1 : Sh.node i cs = lowerSh i j' cs.length dj.length G := by
        unfold lowerSh; congr 1
        apply List.ext_getElem?
        intro a
        by_cases ha : a < cs.length
        · rw [getElem?_range_map_of _ ha]
          have hca := List.getElem?_eq_getElem ha
          obtain ⟨ks, hks1, hks2⟩ := hks a _ hca
          rw [hca, hks1]
          simp only [Option.some.injEq, Sh.node.injEq, true_and, G,
            List.getD_eq_getElem?_getD, hca, Option.getD_some, hks1, kidAt]
          exact (range_map_getD hks2).symm
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      have e2 : Sh.node j' ((List.range (arityOf (Sh.node j' ks0))).map fun b =>
          Sh.node i (cs.map fun d => kidAt d b)) = upperSh i j' cs.length dj.length G := by
        unfold upperSh
        simp only [arityOf, hk0]
        congr 1
        apply List.map_congr_left
        intro b _
        rw [map_eq_range_map]
      have := Step.root i j' cs.length dj.length G hij hm
      rwa [← e1, ← e2] at this
    · obtain ⟨b, c, c', hc, hc', rfl⟩ := (mem_upL_iff cs cs').mp h
      exact .cong i b cs c c' hc (ih b c hc c' hc')

/-- On shuffles, `Step` is exactly the exchange function `up` of `ShuffleKLattice.lean`. -/
theorem step_iff_up {ts : List PT} {R : Sh} (h : IsSh ts R) (R' : Sh) : Step R R' ↔ R' ∈ up R :=
  ⟨up_of_step, step_of_up h R'⟩


/-! ## Part 3 (new in `ShuffleKOrder.lean`): covers, minimum, maximum, reversal, meet -/

/-! ### Every ascending exchange is a cover (Prop. korden (ii)) -/

theorem step_cases {R R' : Sh} (h : Step R R') :
    (∃ i j m n G, i < j ∧ 0 < m ∧ R = lowerSh i j m n G ∧ R' = upperSh i j m n G) ∨
    (∃ i b cs c c', cs[b]? = some c ∧ Step c c' ∧ R = .node i cs ∧
      R' = .node i (cs.set b c')) := by
  cases h with
  | root i j m n G h1 h2 => exact .inl ⟨i, j, m, n, G, h1, h2, rfl, rfl⟩
  | cong i b cs c c' h1 h2 => exact .inr ⟨i, b, cs, c, c', h1, h2, rfl, rfl⟩

/-- A root exchange is determined by the shuffle it starts from. -/
theorem upper_eq_of_lower {i j m n i' j' m' n' : Nat} {G G' : Nat → Nat → Sh} (hm : 0 < m)
    (h : lowerSh i j m n G = lowerSh i' j' m' n' G') :
    upperSh i j m n G = upperSh i' j' m' n' G' := by
  simp only [lowerSh, Sh.node.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hm' : m = m' := by simpa using congrArg List.length h
  subst hm'
  have h0 := congrArg (fun l => l[0]?) h
  simp only [getElem?_range_map_of _ hm, Option.some.injEq, Sh.node.injEq] at h0
  obtain ⟨rfl, h0⟩ := h0
  have hn : n = n' := by simpa using congrArg List.length h0
  subst hn
  have hG : ∀ a b, a < m → b < n → G a b = G' a b := by
    intro a b ha hb
    have h1 := congrArg (fun l => l[a]?) h
    simp only [getElem?_range_map_of _ ha, Option.some.injEq, Sh.node.injEq] at h1
    have h2 := congrArg (fun l => l[b]?) h1.2
    simpa [getElem?_range_map_of _ hb] using h2
  simp only [upperSh]
  congr 1
  apply List.map_congr_left
  intro b hb
  congr 1
  apply List.map_congr_left
  intro a ha
  exact hG a b (List.mem_range.mp ha) (List.mem_range.mp hb)

theorem isSh_lower {ts : List PT} {i j m n : Nat} {G : Nat → Nat → Sh}
    (h : IsSh ts (lowerSh i j m n G)) (hm : 0 < m) (hij : i ≠ j) :
    ∃ di dj, tr ts i = .node di ∧ m = di.length ∧ tr ts j = .node dj ∧ n = dj.length := by
  obtain ⟨di, hi, hlen, hch⟩ := h.node_inv
  simp only [List.length_map, List.length_range] at hlen
  have h0 := hch 0 _ (getElem?_range_map_of _ hm)
  obtain ⟨dj, hj, hlen', _⟩ := h0.node_inv
  rw [tr_descend_ne (Ne.symm hij)] at hj
  simp only [List.length_map, List.length_range] at hlen'
  exact ⟨di, dj, hi, hlen, hj, hlen'⟩

theorem not_inv_lift {ts : List PT} {i b : Nat} {cs : List Sh} {c : Sh} {g : Tri}
    (hc : cs[b]? = some c) (h : ¬ Inv (descend ts i b) c g) :
    ¬ Inv ts (.node i cs) (liftT i b g) := by
  intro h'
  rcases inv_node_iff.mp h' with hr | ⟨a, d, g', hd, he, hg'⟩
  · exact liftL_ne_root i b _ hr.1
  · obtain ⟨rfl, rfl⟩ := liftT_inj he
    rw [hc] at hd; cases hd
    exact h hg'

/-- Two ascending exchanges from the same shuffle `R`, `R → R₁` and `R → R₂`,
with `Inv(R₂) ⊆ Inv(R₁)`, are the same exchange. -/
theorem step_unique {R R₁ : Sh} (hs : Step R R₁) : ∀ ts R₂, SFL ts → IsSh ts R → Step R R₂ →
    (∀ g, Inv ts R₂ g → Inv ts R₁ g) → R₂ = R₁ := by
  induction hs with
  | root i j m n G hij hm =>
    intro ts R₂ hsf hR hs2 hsub
    rcases step_cases hs2 with ⟨i', j', m', n', G', _, _, he, rfl⟩ |
      ⟨i', b, cs, c, c', hc, hcc, he, rfl⟩
    · exact (upper_eq_of_lower hm he).symm
    · obtain rfl : i = i' := by simp only [lowerSh, Sh.node.injEq] at he; exact he.1
      have hR' := hR
      rw [he] at hR'
      obtain ⟨_, _, _, hch⟩ := hR'.node_inv
      have hcS := hch b c hc
      obtain ⟨_, g, hg1, hg2⟩ :=
        step_inv hcc (descend ts i b) (SFL_descend hsf i b) hcS (isSh_step hcc _ hcS)
      have h1 : Inv ts (.node i (cs.set b c')) (liftT i b g) := .lift (getElem?_set_of hc) hg1
      obtain ⟨di, dj, hi, hm', hj, hn⟩ := isSh_lower hR hm (Nat.ne_of_lt hij)
      rcases inv_root_up (Nat.ne_of_lt hij) hi hm' hj hn (hsub _ h1) with h2 | ⟨h2, _⟩
      · rw [he] at h2; exact (not_inv_lift hc hg2 h2).elim
      · exact (liftL_ne_root i b _ h2).elim
  | cong i b cs c c₁ hc _ ih =>
    intro ts R₂ hsf hR hs2 hsub
    obtain ⟨di, hi, _, hch⟩ := hR.node_inv
    rcases step_cases hs2 with ⟨i', j', m', n', G', hij', _, he, rfl⟩ |
      ⟨i', b', cs', d, d', hd, hdd, he, rfl⟩
    · obtain rfl : i = i' := by simp only [lowerSh, Sh.node.injEq] at he; exact he.1
      obtain ⟨lam, hlam⟩ := exists_branch hsf
      have h1 : Inv ts (upperSh i j' m' n' G') (lam, (i, []), (j', [])) :=
        .root ⟨rfl, hlam, hij', inChain_root (branch_ne_nil hlam hi)⟩
      exact absurd (hsub _ h1) (fun h => inv_node_fst_ne h rfl)
    · simp only [Sh.node.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hdS := hch b' d hd
      obtain ⟨_, g, hg1, hg2⟩ :=
        step_inv hdd _ (SFL_descend hsf i b') hdS (isSh_step hdd _ hdS)
      have h1 := hsub _ (Inv.lift (getElem?_set_of hd) hg1)
      by_cases e : b' = b
      · subst e
        rw [hc] at hd; cases hd
        congr 1
        rw [ih (descend ts i b') d' (SFL_descend hsf i b') (hch b' c hc) hdd ?_]
        intro g' hg'
        have := hsub _ (Inv.lift (getElem?_set_of hc) hg')
        rcases inv_node_iff.mp this with hr | ⟨a, e, g'', he2, he3, hg''⟩
        · exact absurd hr.1 (liftL_ne_root i b' _)
        · obtain ⟨rfl, rfl⟩ := liftT_inj he3
          rw [getElem?_set_of hc] at he2; cases he2; exact hg''
      · exact (not_inv_lift (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hd) hg2 h1).elim

/-- The first step of a chain. -/
theorem Le.head_cases {α : Type} {step : α → α → Prop} {a c : α} (h : Le step a c) :
    a = c ∨ ∃ d, step a d ∧ Le step d c := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | ⟨d, hd, hdc⟩
    · exact .inr ⟨_, hs, .refl _⟩
    · exact .inr ⟨d, hd, .tail hdc hs⟩

section order
variable (ts : List PT)

/-- Prop. korden (ii): every ascending exchange `a → b` is a cover of the
exchange order: `a < b` and no shuffle lies strictly between them. -/
theorem step_isCover (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) (hs : Step a.1 b.1) :
    exLe ts a b ∧ a ≠ b ∧ ∀ c, exLe ts a c → exLe ts c b → c = a ∨ c = b := by
  refine ⟨.tail (.refl a) hs, ?_, ?_⟩
  · intro e
    obtain ⟨g, hg1, hg2⟩ := (step_inv hs ts (SFL_of_mem hsf) a.2 b.2).2
    rw [e] at hg2; exact hg2 hg1
  · intro c hac hcb
    rcases Le.head_cases hac with rfl | ⟨d, hd, hdc⟩
    · exact .inl rfl
    · have hsub := (exLe_iff_inv_subset ts hsf d b).mp (Le.trans hdc hcb)
      have hdb : d = b := Subtype.ext (step_unique hs ts d.1 (SFL_of_mem hsf) a.2 hd hsub)
      subst hdb
      exact .inr ((system ts (SFL_of_mem hsf)).le_antisymm hcb hdc)

end order

/-! Copied literally from `ShuffleKOrder.lean` (Part 3, minmax): -/

theorem inChain_ne_leaf {ts : List PT} {lam : Br} {u : Letter} (hb : IsBranch ts lam)
    (hu : InChain lam u) : tr ts u.1 ≠ .leaf := by
  intro e
  obtain ⟨r, hr, he⟩ := hu
  have := hb u.1
  rw [e] at this
  rw [this.leaf_inv] at he
  exact hr (List.append_eq_nil_iff.mp he.symm).2


/-- The set `𝒢` of all candidate inversions: `(λ, u, u')` with `λ` a branch,
`u`, `u'` letters on it and `t(u) < t(u')`. -/
def Gall (ts : List PT) (g : Tri) : Prop :=
  IsBranch ts g.1 ∧ g.2.1.1 < g.2.2.1 ∧ InChain g.1 g.2.1 ∧ InChain g.1 g.2.2

theorem inv_gall {ts : List PT} {R : Sh} (h : IsSh ts R) : ∀ g, Inv ts R g → Gall ts g := by
  induction h with
  | leaf => intro g hg; exact absurd hg not_inv_leaf
  | @node ts i ds cs hi hlen _ ih =>
    intro g hg
    rcases inv_node_iff.mp hg with hr | ⟨a, c, g', hc, rfl, hg'⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨h2, by rw [h1]; exact h3, h4, ?_⟩
      rw [h1]; exact inChain_root (branch_ne_nil h2 hi)
    · obtain ⟨h1, h2, h3, h4⟩ := ih a c hc g' hg'
      have ha : a < ds.length := hlen ▸ lt_of_getElem? hc
      refine ⟨branch_ascend h1 hi ha, ?_, inChain_lift h3 i a, inChain_lift h4 i a⟩
      simp only [liftT, liftL_fst]; exact h2


end KLattice

namespace ShuffleLattice

inductive Tree where
  | node : List Tree → Tree

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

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

/-- The recursion of Hoffbeck–Moerdijk Prop. 3.1 (thesis Prop. 4.4). -/
def sh : Tree → Tree → Nat
  | node ss, node ts =>
    prodList (ss.map fun s => sh s (node ts)) + prodList (ts.map fun t => sh (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-! ## Vertices as paths from the root -/

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- The vertices of a tree, as paths of child indices from the root. -/
def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)

theorem head_of_mem_withIdx : ∀ {i : Nat} {Vs : List (List Vertex)} {v : Vertex},
    v ∈ withIdx i Vs → ∃ k w, v = k :: w ∧ i ≤ k
  | i, V :: Vs, v, h => by
    simp only [withIdx, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, _, rfl⟩ | h
    · exact ⟨i, w, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx h
      exact ⟨k, w, rfl, by omega⟩

theorem ne_nil_of_mem_withIdx {i : Nat} {Vs : List (List Vertex)} {v : Vertex}
    (h : v ∈ withIdx i Vs) : v ≠ [] := by
  obtain ⟨k, w, rfl, _⟩ := head_of_mem_withIdx h
  simp

/-- `i :: s` is a vertex of the forest `V :: Vs` (indexed from `i`) iff `s ∈ V`. -/
theorem cons_mem_withIdx {i : Nat} {V : List Vertex} {Vs : List (List Vertex)} {s : Vertex} :
    i :: s ∈ withIdx i (V :: Vs) ↔ s ∈ V := by
  simp only [withIdx, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · cases he; exact hw
    · obtain ⟨k, w, he, hk⟩ := head_of_mem_withIdx h
      cases he; omega
  · intro h; exact Or.inl ⟨s, h, rfl⟩

/-- Vertices of two different child subtrees are never comparable. -/
theorem sep_withIdx {i : Nat} {V : List Vertex} {Vs : List (List Vertex)} :
    ∀ s ∈ V.map (i :: ·), ∀ s' ∈ withIdx (i + 1) Vs, ¬ s' <+: s ∧ ¬ s <+: s' := by
  intro s hs s' hs'
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hs'
  constructor <;> intro h <;> rw [List.cons_prefix_cons] at h <;> omega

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

/-- Equality as sets. -/
def SetEq (A B : Shuffle) : Prop := ∀ p, p ∈ A ↔ p ∈ B

/-! ## The enumeration -/

/-- The column `{root} × VT`. -/
def column (VT : List Vertex) : Shuffle := VT.map fun t => ([], t)

def tagS (i : Nat) (A : Shuffle) : Shuffle := A.map fun p => (i :: p.1, p.2)
def tagT (j : Nat) (A : Shuffle) : Shuffle := A.map fun p => (p.1, j :: p.2)

/-- All concatenations `A ++ B`, `A ∈ L`, `B ∈ M`. -/
def product : List Shuffle → List Shuffle → List Shuffle
  | [], _ => []
  | A :: L, M => M.map (A ++ ·) ++ product L M

/-- Disjoint unions of one choice per child, children indexed from `i`, `S` side. -/
def prodS : Nat → List (List Shuffle) → List Shuffle
  | _, [] => [[]]
  | i, L :: Ls => product (L.map (tagS i)) (prodS (i + 1) Ls)

/-- Same on the `T` side. -/
def prodT : Nat → List (List Shuffle) → List Shuffle
  | _, [] => [[]]
  | j, L :: Ls => product (L.map (tagT j)) (prodT (j + 1) Ls)

/-- The shuffles of `S` and `T`: root pair in (whole root column, then one
shuffle per child of `S`) or root pair out (one shuffle per child of `T`). -/
def shuffles : Tree → Tree → List Shuffle
  | node ss, node ts =>
    (prodS 0 (ss.map fun s => shuffles s (node ts))).map (fun A => column (vertices (node ts)) ++ A)
    ++ prodT 0 (ts.map fun t => shuffles (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-! ## Basic lemmas about the building blocks -/

theorem mem_product {L M : List Shuffle} {C : Shuffle} :
    C ∈ product L M ↔ ∃ A ∈ L, ∃ B ∈ M, C = A ++ B := by
  induction L with
  | nil => simp [product]
  | cons A L ih =>
    simp only [product, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨B, hB, rfl⟩ | ⟨A', hA', B, hB, rfl⟩)
      · exact ⟨A, Or.inl rfl, B, hB, rfl⟩
      · exact ⟨A', Or.inr hA', B, hB, rfl⟩
    · rintro ⟨A', rfl | hA', B, hB, rfl⟩
      · exact Or.inl ⟨B, hB, rfl⟩
      · exact Or.inr ⟨A', hA', B, hB, rfl⟩

theorem length_product (L M : List Shuffle) : (product L M).length = L.length * M.length := by
  induction L with
  | nil => simp [product]
  | cons A L ih => simp [product, ih, Nat.add_mul, Nat.add_comm]

theorem length_prodS : ∀ (i : Nat) (Ls : List (List Shuffle)),
    (prodS i Ls).length = prodList (Ls.map List.length)
  | _, [] => rfl
  | i, L :: Ls => by
    simp only [prodS, length_product, List.length_map, List.map, prodList, length_prodS (i + 1) Ls]

theorem length_prodT : ∀ (j : Nat) (Ls : List (List Shuffle)),
    (prodT j Ls).length = prodList (Ls.map List.length)
  | _, [] => rfl
  | j, L :: Ls => by
    simp only [prodT, length_product, List.length_map, List.map, prodList, length_prodT (j + 1) Ls]

theorem mem_column {VT : List Vertex} {p : Vertex × Vertex} :
    p ∈ column VT ↔ p.1 = [] ∧ p.2 ∈ VT := by
  simp only [column, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.2, h2, by cases p; simp_all⟩

theorem mem_tagS {i : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ tagS i A ↔ ∃ s', s = i :: s' ∧ (s', t) ∈ A := by
  simp only [tagS, List.mem_map]
  constructor
  · rintro ⟨⟨s', t'⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s', rfl, h⟩
  · rintro ⟨s', rfl, h⟩; exact ⟨(s', t), h, rfl⟩

theorem mem_tagT {j : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ tagT j A ↔ ∃ t', t = j :: t' ∧ (s, t') ∈ A := by
  simp only [tagT, List.mem_map]
  constructor
  · rintro ⟨⟨s', t'⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t', rfl, h⟩
  · rintro ⟨t', rfl, h⟩; exact ⟨(s, t'), h, rfl⟩

theorem cons_mem_tagS {i : Nat} {A : Shuffle} {s t : Vertex} :
    (i :: s, t) ∈ tagS i A ↔ (s, t) ∈ A := by
  rw [mem_tagS]
  constructor
  · rintro ⟨s', he, h⟩; cases he; exact h
  · intro h; exact ⟨s, rfl, h⟩

theorem cons_mem_tagT {j : Nat} {A : Shuffle} {s t : Vertex} :
    (s, j :: t) ∈ tagT j A ↔ (s, t) ∈ A := by
  rw [mem_tagT]
  constructor
  · rintro ⟨t', he, h⟩; cases he; exact h
  · intro h; exact ⟨t, rfl, h⟩

/-- Every pair of a member of `prodS i Ls` has first coordinate `k :: _` with `i ≤ k`. -/
theorem head_of_mem_prodS : ∀ {i : Nat} {Ls : List (List Shuffle)} {A : Shuffle},
    A ∈ prodS i Ls → ∀ p ∈ A, ∃ k w, p.1 = k :: w ∧ i ≤ k
  | _, [], A, hA, p, hp => by
    simp [prodS] at hA; subst hA; cases hp
  | i, L :: Ls, A, hA, p, hp => by
    simp only [prodS] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hA1
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact ⟨i, q.1, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hA2 p h
      exact ⟨k, w, hk, by omega⟩

theorem head_of_mem_prodT : ∀ {j : Nat} {Ls : List (List Shuffle)} {A : Shuffle},
    A ∈ prodT j Ls → ∀ p ∈ A, ∃ k w, p.2 = k :: w ∧ j ≤ k
  | _, [], A, hA, p, hp => by
    simp [prodT] at hA; subst hA; cases hp
  | j, L :: Ls, A, hA, p, hp => by
    simp only [prodT] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hA1
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact ⟨j, q.2, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hA2 p h
      exact ⟨k, w, hk, by omega⟩

/-! ## (a) Counting: `(shuffles S T).length = sh S T` -/

theorem prodList_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : prodList (l.map f) = prodList (l.map g) := by
  rw [List.map_congr_left h]

theorem length_shuffles_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n → (shuffles S T).length = sh S T := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        rw [shuffles.eq_1, sh.eq_1, List.length_append, List.length_map, length_prodS, length_prodT,
            List.map_map, List.map_map]
        congr 1
        · apply prodList_map_congr
          intro s hs
          have := size_lt_of_mem hs
          exact ih _ (by omega) s (node ts) rfl
        · apply prodList_map_congr
          intro t ht
          have := size_lt_of_mem ht
          exact ih _ (by omega) (node ss) t rfl

/-- **(a)** The enumeration has exactly `sh S T` entries. -/
theorem length_shuffles (S T : Tree) : (shuffles S T).length = sh S T :=
  length_shuffles_aux _ S T rfl


/-! ## (b) Soundness: every member of `shuffles S T` is admissible -/

theorem admissibleF_tagS {V VT : List Vertex} {B : Shuffle} {i : Nat}
    (h : AdmissibleF V VT B) : AdmissibleF (V.map (i :: ·)) VT (tagS i B) where
  sub := by
    rintro ⟨s, t⟩ hp
    obtain ⟨s', rfl, hs'⟩ := mem_tagS.mp hp
    obtain ⟨h1, h2⟩ := h.sub _ hs'
    exact ⟨List.mem_map.mpr ⟨s', h1, rfl⟩, h2⟩
  down := by
    rintro ⟨s, t⟩ hp s'' hs'' hpre
    obtain ⟨s', rfl, hs'⟩ := mem_tagS.mp hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs''
    rw [List.cons_prefix_cons] at hpre
    exact cons_mem_tagS.mpr (h.down _ hs' u hu hpre.2)
  up := by
    rintro ⟨s, t⟩ hp t' ht' hpre
    obtain ⟨s', rfl, hs'⟩ := mem_tagS.mp hp
    exact cons_mem_tagS.mpr (h.up _ hs' t' ht' hpre)

theorem admissibleF_tagT {VS V : List Vertex} {B : Shuffle} {j : Nat}
    (h : AdmissibleF VS V B) : AdmissibleF VS (V.map (j :: ·)) (tagT j B) where
  sub := by
    rintro ⟨s, t⟩ hp
    obtain ⟨t', rfl, ht'⟩ := mem_tagT.mp hp
    obtain ⟨h1, h2⟩ := h.sub _ ht'
    exact ⟨h1, List.mem_map.mpr ⟨t', h2, rfl⟩⟩
  down := by
    rintro ⟨s, t⟩ hp s' hs' hpre
    obtain ⟨t', rfl, ht'⟩ := mem_tagT.mp hp
    exact cons_mem_tagT.mpr (h.down _ ht' s' hs' hpre)
  up := by
    rintro ⟨s, t⟩ hp t'' ht'' hpre
    obtain ⟨t', rfl, ht'⟩ := mem_tagT.mp hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht''
    rw [List.cons_prefix_cons] at hpre
    exact cons_mem_tagT.mpr (h.up _ ht' u hu hpre.2)

theorem admissibleF_append_S {V1 V2 VT : List Vertex} {A1 A2 : Shuffle}
    (h1 : AdmissibleF V1 VT A1) (h2 : AdmissibleF V2 VT A2)
    (sep : ∀ s ∈ V1, ∀ s' ∈ V2, ¬ s' <+: s ∧ ¬ s <+: s') :
    AdmissibleF (V1 ++ V2) VT (A1 ++ A2) where
  sub := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨List.mem_append_left _ (h1.sub p h).1, (h1.sub p h).2⟩
    · exact ⟨List.mem_append_right _ (h2.sub p h).1, (h2.sub p h).2⟩
  down := by
    intro p hp s' hs' hpre
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp hs' with hs' | hs'
      · exact List.mem_append_left _ (h1.down p h s' hs' hpre)
      · exact absurd hpre (sep _ (h1.sub p h).1 _ hs').1
    · rcases List.mem_append.mp hs' with hs' | hs'
      · exact absurd hpre (sep _ hs' _ (h2.sub p h).1).2
      · exact List.mem_append_right _ (h2.down p h s' hs' hpre)
  up := by
    intro p hp t' ht' hpre
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ (h1.up p h t' ht' hpre)
    · exact List.mem_append_right _ (h2.up p h t' ht' hpre)

theorem admissibleF_append_T {VS V1 V2 : List Vertex} {A1 A2 : Shuffle}
    (h1 : AdmissibleF VS V1 A1) (h2 : AdmissibleF VS V2 A2)
    (sep : ∀ t ∈ V1, ∀ t' ∈ V2, ¬ t' <+: t ∧ ¬ t <+: t') :
    AdmissibleF VS (V1 ++ V2) (A1 ++ A2) where
  sub := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨(h1.sub p h).1, List.mem_append_left _ (h1.sub p h).2⟩
    · exact ⟨(h2.sub p h).1, List.mem_append_right _ (h2.sub p h).2⟩
  down := by
    intro p hp s' hs' hpre
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ (h1.down p h s' hs' hpre)
    · exact List.mem_append_right _ (h2.down p h s' hs' hpre)
  up := by
    intro p hp t' ht' hpre
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp ht' with ht' | ht'
      · exact List.mem_append_left _ (h1.up p h t' ht' hpre)
      · exact absurd hpre (sep _ (h1.sub p h).2 _ ht').2
    · rcases List.mem_append.mp ht' with ht' | ht'
      · exact absurd hpre (sep _ ht' _ (h2.sub p h).2).1
      · exact List.mem_append_right _ (h2.up p h t' ht' hpre)

/-- Root pair in: add the whole root column. -/
theorem admissibleF_root_S {VF VT : List Vertex} {A : Shuffle}
    (h : AdmissibleF VF VT A) (hne : ∀ s ∈ VF, s ≠ []) :
    AdmissibleF ([] :: VF) VT (column VT ++ A) where
  sub := by
    intro p hp
    rcases List.mem_append.mp hp with hc | hA
    · obtain ⟨h1, h2⟩ := mem_column.mp hc
      exact ⟨h1 ▸ List.mem_cons_self, h2⟩
    · exact ⟨List.mem_cons_of_mem _ (h.sub p hA).1, (h.sub p hA).2⟩
  down := by
    intro p hp s' hs' hpre
    rcases List.mem_cons.mp hs' with rfl | hs'
    · apply List.mem_append_left
      apply mem_column.mpr
      refine ⟨rfl, ?_⟩
      rcases List.mem_append.mp hp with hc | hA
      · exact (mem_column.mp hc).2
      · exact (h.sub p hA).2
    · rcases List.mem_append.mp hp with hc | hA
      · exfalso
        have h1 := (mem_column.mp hc).1
        rw [h1, List.prefix_nil] at hpre
        exact hne s' hs' hpre
      · exact List.mem_append_right _ (h.down p hA s' hs' hpre)
  up := by
    intro p hp t' ht' _
    rcases List.mem_append.mp hp with hc | hA
    · exact List.mem_append_left _ (mem_column.mpr ⟨(mem_column.mp hc).1, ht'⟩)
    · exact List.mem_append_right _ (h.up p hA t' ht' ‹_›)

/-- Root pair out: the root row is empty, nothing to add. -/
theorem admissibleF_root_T {VS VF : List Vertex} {A : Shuffle}
    (h : AdmissibleF VS VF A) (hne : ∀ t ∈ VF, t ≠ []) :
    AdmissibleF VS ([] :: VF) A where
  sub := fun p hp => ⟨(h.sub p hp).1, List.mem_cons_of_mem _ (h.sub p hp).2⟩
  down := h.down
  up := by
    intro p hp t' ht' hpre
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exfalso
      rw [List.prefix_nil] at hpre
      exact hne _ (h.sub p hp).2 hpre
    · exact h.up p hp t' ht' hpre

theorem sound_prodS {T : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B ∈ shuffles c T, AdmissibleF (vertices c) (vertices T) B) →
      ∀ (i : Nat), ∀ A ∈ prodS i (cs.map fun c => shuffles c T),
        AdmissibleF (withIdx i (cs.map vertices)) (vertices T) A
  | [], _, i, A, hA => by
    simp [prodS] at hA; subst hA
    exact AdmissibleF.mk (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
  | c :: cs, ih, i, A, hA => by
    simp only [List.map, prodS] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA1
    have h1 := admissibleF_tagS (i := i) (ih c List.mem_cons_self B hB)
    have h2 := sound_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1) A2 hA2
    simp only [List.map, withIdx]
    exact admissibleF_append_S h1 h2 sep_withIdx

theorem sound_prodT {S : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B ∈ shuffles S c, AdmissibleF (vertices S) (vertices c) B) →
      ∀ (j : Nat), ∀ A ∈ prodT j (cs.map fun c => shuffles S c),
        AdmissibleF (vertices S) (withIdx j (cs.map vertices)) A
  | [], _, j, A, hA => by
    simp [prodT] at hA; subst hA
    exact AdmissibleF.mk (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
  | c :: cs, ih, j, A, hA => by
    simp only [List.map, prodT] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA1
    have h1 := admissibleF_tagT (j := j) (ih c List.mem_cons_self B hB)
    have h2 := sound_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1) A2 hA2
    simp only [List.map, withIdx]
    exact admissibleF_append_T h1 h2 sep_withIdx

theorem shuffles_sound_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n → ∀ B ∈ shuffles S T, Admissible S T B := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        intro B hB
        rw [shuffles.eq_1] at hB
        unfold Admissible
        rcases List.mem_append.mp hB with h | h
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h
          have hadm := sound_prodS (T := node ts)
            (fun s hs => by
              have := size_lt_of_mem hs
              exact ih _ (by omega) s (node ts) rfl) 0 A hA
          rw [vertices.eq_1 ss]
          exact admissibleF_root_S hadm (fun s hs => ne_nil_of_mem_withIdx hs)
        · have hadm := sound_prodT (S := node ss)
            (fun t ht => by
              have := size_lt_of_mem ht
              exact ih _ (by omega) (node ss) t rfl) 0 B h
          rw [vertices.eq_1 ts]
          exact admissibleF_root_T hadm (fun t ht => ne_nil_of_mem_withIdx ht)

/-- **(b)** Every entry of `shuffles S T` is an admissible subset of `V(S) × V(T)`. -/
theorem shuffles_sound (S T : Tree) : ∀ B ∈ shuffles S T, Admissible S T B :=
  shuffles_sound_aux _ S T rfl


/-! ## (c) Completeness: every admissible subset is enumerated -/

/-- Does the path start with `i`? -/
def headIs (i : Nat) : Vertex → Bool
  | k :: _ => k == i
  | [] => false

theorem headIs_iff {i : Nat} {v : Vertex} : headIs i v = true ↔ ∃ w, v = i :: w := by
  cases v with
  | nil => simp [headIs]
  | cons k w =>
    simp only [headIs, beq_iff_eq, List.cons.injEq]
    constructor
    · rintro rfl; exact ⟨w, rfl, rfl⟩
    · rintro ⟨w', rfl, _⟩; rfl

/-- Restriction to the `i`-th child subtree of `S`, with the index stripped. -/
def untagS (i : Nat) (A : Shuffle) : Shuffle :=
  A.filterMap fun p => match p with
    | (k :: s, t) => if k = i then some (s, t) else none
    | ([], _) => none

/-- Restriction to the `j`-th child subtree of `T`, with the index stripped. -/
def untagT (j : Nat) (A : Shuffle) : Shuffle :=
  A.filterMap fun p => match p with
    | (s, k :: t) => if k = j then some (s, t) else none
    | (_, []) => none

/-- The pairs whose `S` coordinate does not start with `i`. -/
def restS (i : Nat) (A : Shuffle) : Shuffle := A.filter fun p => !(headIs i p.1)
/-- The pairs whose `T` coordinate does not start with `j`. -/
def restT (j : Nat) (A : Shuffle) : Shuffle := A.filter fun p => !(headIs j p.2)
/-- The pairs not in the root row of `S`. -/
def nonroot (A : Shuffle) : Shuffle := A.filter fun p => !(p.1.isEmpty)

theorem mem_untagS {i : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ untagS i A ↔ (i :: s, t) ∈ A := by
  simp only [untagS, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s0, t0⟩, h, hf⟩
    cases s0 with
    | nil => simp at hf
    | cons k s0 =>
      simp only at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        subst ‹k = i›; exact h
      · simp at hf
  · intro h
    exact ⟨(i :: s, t), h, by simp⟩

theorem mem_untagT {j : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ untagT j A ↔ (s, j :: t) ∈ A := by
  simp only [untagT, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s0, t0⟩, h, hf⟩
    cases t0 with
    | nil => simp at hf
    | cons k t0 =>
      simp only at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        subst ‹k = j›; exact h
      · simp at hf
  · intro h
    exact ⟨(s, j :: t), h, by simp⟩

theorem mem_restS {i : Nat} {A : Shuffle} {p : Vertex × Vertex} :
    p ∈ restS i A ↔ p ∈ A ∧ ∀ w, p.1 ≠ i :: w := by
  simp only [restS, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun w hw => ?_⟩
    have := headIs_iff.mpr ⟨w, hw⟩
    rw [this] at hh; cases hh
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    cases hc : headIs i p.1
    · rfl
    · obtain ⟨w, hw⟩ := headIs_iff.mp hc
      exact absurd hw (hh w)

theorem mem_restT {j : Nat} {A : Shuffle} {p : Vertex × Vertex} :
    p ∈ restT j A ↔ p ∈ A ∧ ∀ w, p.2 ≠ j :: w := by
  simp only [restT, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun w hw => ?_⟩
    have := headIs_iff.mpr ⟨w, hw⟩
    rw [this] at hh; cases hh
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    cases hc : headIs j p.2
    · rfl
    · obtain ⟨w, hw⟩ := headIs_iff.mp hc
      exact absurd hw (hh w)

theorem mem_nonroot {A : Shuffle} {p : Vertex × Vertex} :
    p ∈ nonroot A ↔ p ∈ A ∧ p.1 ≠ [] := by
  simp [nonroot, List.mem_filter]

theorem complete_prodS {T : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ A, AdmissibleF (vertices c) (vertices T) A → ∃ B ∈ shuffles c T, SetEq A B) →
      ∀ (i : Nat) (A : Shuffle), AdmissibleF (withIdx i (cs.map vertices)) (vertices T) A →
        ∃ B ∈ prodS i (cs.map fun c => shuffles c T), SetEq A B
  | [], _, i, A, hA =>
    ⟨[], by simp [prodS], fun p => ⟨fun hp => absurd (hA.sub p hp).1 (by simp [withIdx]),
                                    fun hp => nomatch hp⟩⟩
  | c :: cs, ih, i, A, hA => by
    have hA1 : AdmissibleF (vertices c) (vertices T) (untagS i A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        rintro ⟨s, t⟩ hp
        have hp' := mem_untagS.mp hp
        obtain ⟨h1, h2⟩ := hA.sub _ hp'
        exact ⟨cons_mem_withIdx.mp h1, h2⟩
      ·
        rintro ⟨s, t⟩ hp s' hs' hpre
        have hp' := mem_untagS.mp hp
        have hs'' : i :: s' ∈ withIdx i ((c :: cs).map vertices) := cons_mem_withIdx.mpr hs'
        exact mem_untagS.mpr (hA.down _ hp' (i :: s') hs'' (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))
      ·
        rintro ⟨s, t⟩ hp t' ht' hpre
        exact mem_untagS.mpr (hA.up _ (mem_untagS.mp hp) t' ht' hpre)
    have hA2 : AdmissibleF (withIdx (i + 1) (cs.map vertices)) (vertices T) (restS i A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        intro p hp
        obtain ⟨hp', hh⟩ := mem_restS.mp hp
        obtain ⟨h1, h2⟩ := hA.sub p hp'
        refine ⟨?_, h2⟩
        simp only [List.map, withIdx, List.mem_append, List.mem_map] at h1
        rcases h1 with ⟨w, _, hw⟩ | h1
        · exact absurd hw.symm (hh w)
        · exact h1
      ·
        intro p hp s' hs' hpre
        obtain ⟨hp', _⟩ := mem_restS.mp hp
        have hs'' : s' ∈ withIdx i ((c :: cs).map vertices) := by
          simp only [List.map, withIdx]; exact List.mem_append_right _ hs'
        refine mem_restS.mpr ⟨hA.down p hp' s' hs'' hpre, ?_⟩
        obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx hs'
        intro w' he; simp only [List.cons.injEq] at he; omega
      ·
        intro p hp t' ht' hpre
        obtain ⟨hp', hh⟩ := mem_restS.mp hp
        exact mem_restS.mpr ⟨hA.up p hp' t' ht' hpre, hh⟩
    obtain ⟨B1, hB1, e1⟩ := ih c List.mem_cons_self _ hA1
    obtain ⟨B2, hB2, e2⟩ :=
      complete_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1) _ hA2
    refine ⟨tagS i B1 ++ B2, ?_, ?_⟩
    · simp only [List.map, prodS]
      exact mem_product.mpr ⟨_, List.mem_map.mpr ⟨B1, hB1, rfl⟩, B2, hB2, rfl⟩
    · rintro ⟨s, t⟩
      rw [List.mem_append, mem_tagS]
      constructor
      · intro hp
        obtain ⟨k, w, hk, _⟩ := head_of_mem_withIdx (hA.sub _ hp).1
        simp only at hk; subst hk
        by_cases hki : k = i
        · subst hki
          exact Or.inl ⟨w, rfl, (e1 (w, t)).mp (mem_untagS.mpr hp)⟩
        · refine Or.inr ((e2 _).mp (mem_restS.mpr ⟨hp, fun w' he => hki ?_⟩))
          simp only [List.cons.injEq] at he; exact he.1
      · rintro (⟨s', rfl, h⟩ | h)
        · exact mem_untagS.mp ((e1 _).mpr h)
        · exact (mem_restS.mp ((e2 _).mpr h)).1

theorem complete_prodT {S : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ A, AdmissibleF (vertices S) (vertices c) A → ∃ B ∈ shuffles S c, SetEq A B) →
      ∀ (j : Nat) (A : Shuffle), AdmissibleF (vertices S) (withIdx j (cs.map vertices)) A →
        ∃ B ∈ prodT j (cs.map fun c => shuffles S c), SetEq A B
  | [], _, j, A, hA =>
    ⟨[], by simp [prodT], fun p => ⟨fun hp => absurd (hA.sub p hp).2 (by simp [withIdx]),
                                    fun hp => nomatch hp⟩⟩
  | c :: cs, ih, j, A, hA => by
    have hA1 : AdmissibleF (vertices S) (vertices c) (untagT j A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        rintro ⟨s, t⟩ hp
        have hp' := mem_untagT.mp hp
        obtain ⟨h1, h2⟩ := hA.sub _ hp'
        exact ⟨h1, cons_mem_withIdx.mp h2⟩
      ·
        rintro ⟨s, t⟩ hp s' hs' hpre
        exact mem_untagT.mpr (hA.down _ (mem_untagT.mp hp) s' hs' hpre)
      ·
        rintro ⟨s, t⟩ hp t' ht' hpre
        have hp' := mem_untagT.mp hp
        have ht'' : j :: t' ∈ withIdx j ((c :: cs).map vertices) := cons_mem_withIdx.mpr ht'
        exact mem_untagT.mpr (hA.up _ hp' (j :: t') ht'' (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))
    have hA2 : AdmissibleF (vertices S) (withIdx (j + 1) (cs.map vertices)) (restT j A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        intro p hp
        obtain ⟨hp', hh⟩ := mem_restT.mp hp
        obtain ⟨h1, h2⟩ := hA.sub p hp'
        refine ⟨h1, ?_⟩
        simp only [List.map, withIdx, List.mem_append, List.mem_map] at h2
        rcases h2 with ⟨w, _, hw⟩ | h2
        · exact absurd hw.symm (hh w)
        · exact h2
      ·
        intro p hp s' hs' hpre
        obtain ⟨hp', hh⟩ := mem_restT.mp hp
        exact mem_restT.mpr ⟨hA.down p hp' s' hs' hpre, hh⟩
      ·
        intro p hp t' ht' hpre
        obtain ⟨hp', _⟩ := mem_restT.mp hp
        have ht'' : t' ∈ withIdx j ((c :: cs).map vertices) := by
          simp only [List.map, withIdx]; exact List.mem_append_right _ ht'
        refine mem_restT.mpr ⟨hA.up p hp' t' ht'' hpre, ?_⟩
        obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx ht'
        intro w' he; simp only [List.cons.injEq] at he; omega
    obtain ⟨B1, hB1, e1⟩ := ih c List.mem_cons_self _ hA1
    obtain ⟨B2, hB2, e2⟩ :=
      complete_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1) _ hA2
    refine ⟨tagT j B1 ++ B2, ?_, ?_⟩
    · simp only [List.map, prodT]
      exact mem_product.mpr ⟨_, List.mem_map.mpr ⟨B1, hB1, rfl⟩, B2, hB2, rfl⟩
    · rintro ⟨s, t⟩
      rw [List.mem_append, mem_tagT]
      constructor
      · intro hp
        obtain ⟨k, w, hk, _⟩ := head_of_mem_withIdx (hA.sub _ hp).2
        simp only at hk; subst hk
        by_cases hkj : k = j
        · subst hkj
          exact Or.inl ⟨w, rfl, (e1 (s, w)).mp (mem_untagT.mpr hp)⟩
        · refine Or.inr ((e2 _).mp (mem_restT.mpr ⟨hp, fun w' he => hkj ?_⟩))
          simp only [List.cons.injEq] at he; exact he.1
      · rintro (⟨t', rfl, h⟩ | h)
        · exact mem_untagT.mp ((e1 _).mpr h)
        · exact (mem_restT.mp ((e2 _).mpr h)).1

theorem root_mem_vertices (T : Tree) : [] ∈ vertices T := by
  cases T with
  | node cs => rw [vertices.eq_1]; exact List.mem_cons_self

theorem shuffles_complete_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n →
      ∀ A, Admissible S T A → ∃ B ∈ shuffles S T, SetEq A B := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        intro A hA
        unfold Admissible at hA
        rw [shuffles.eq_1]
        by_cases hroot : ([], []) ∈ A
        · -- root pair in: strip the root column, recurse into the children of S
          rw [vertices.eq_1 ss] at hA
          have hA' : AdmissibleF (withIdx 0 (ss.map vertices)) (vertices (node ts)) (nonroot A) := by
            refine AdmissibleF.mk ?_ ?_ ?_
            ·
              intro p hp
              obtain ⟨hp', hne⟩ := mem_nonroot.mp hp
              obtain ⟨h1, h2⟩ := hA.sub p hp'
              refine ⟨?_, h2⟩
              rcases List.mem_cons.mp h1 with h1 | h1
              · exact absurd h1 hne
              · exact h1
            ·
              intro p hp s' hs' hpre
              obtain ⟨hp', _⟩ := mem_nonroot.mp hp
              exact mem_nonroot.mpr
                ⟨hA.down p hp' s' (List.mem_cons_of_mem _ hs') hpre, ne_nil_of_mem_withIdx hs'⟩
            ·
              intro p hp t' ht' hpre
              obtain ⟨hp', hne⟩ := mem_nonroot.mp hp
              exact mem_nonroot.mpr ⟨hA.up p hp' t' ht' hpre, hne⟩
          obtain ⟨B', hB', e⟩ := complete_prodS (T := node ts)
            (fun s hs => by
              have := size_lt_of_mem hs
              exact ih _ (by omega) s (node ts) rfl) 0 _ hA'
          refine ⟨column (vertices (node ts)) ++ B',
            List.mem_append_left _ (List.mem_map.mpr ⟨B', hB', rfl⟩), ?_⟩
          rintro ⟨s, t⟩
          rw [List.mem_append, mem_column]
          constructor
          · intro hp
            cases s with
            | nil => exact Or.inl ⟨rfl, (hA.sub _ hp).2⟩
            | cons k s => exact Or.inr ((e _).mp (mem_nonroot.mpr ⟨hp, by simp⟩))
          · rintro (⟨hs, ht⟩ | h)
            · simp only at hs ht; subst hs
              exact hA.up ([], []) hroot t ht List.nil_prefix
            · exact (mem_nonroot.mp ((e _).mpr h)).1
        · -- root pair out: the root row is empty, recurse into the children of T
          rw [vertices.eq_1 ts] at hA
          have hA'' : AdmissibleF (vertices (node ss)) (withIdx 0 (ts.map vertices)) A := by
            refine AdmissibleF.mk ?_ ?_ ?_
            ·
              intro p hp
              obtain ⟨h1, h2⟩ := hA.sub p hp
              refine ⟨h1, ?_⟩
              rcases List.mem_cons.mp h2 with h2 | h2
              · exfalso
                have := hA.down p hp [] (root_mem_vertices _) List.nil_prefix
                rw [h2] at this
                exact hroot this
              · exact h2
            · exact hA.down
            · exact fun p hp t' ht' hpre => hA.up p hp t' (List.mem_cons_of_mem _ ht') hpre
          obtain ⟨B, hB, e⟩ := complete_prodT (S := node ss)
            (fun t ht => by
              have := size_lt_of_mem ht
              exact ih _ (by omega) (node ss) t rfl) 0 A hA''
          exact ⟨B, List.mem_append_right _ hB, e⟩

/-- **(c)** Every admissible subset of `V(S) × V(T)` is set-equal to an entry of `shuffles S T`. -/
theorem shuffles_complete (S T : Tree) :
    ∀ A, Admissible S T A → ∃ B ∈ shuffles S T, SetEq A B :=
  shuffles_complete_aux _ S T rfl

/-! ## (d) Injectivity: set-equal entries are equal -/

theorem subset_tagS_of_append {i : Nat} {C1 C2 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD2 : D2 ∈ prodS (i + 1) Ls) (h : ∀ p ∈ tagS i C1, p ∈ tagS i C2 ++ D2) :
    ∀ p ∈ C1, p ∈ C2 := by
  rintro ⟨s, t⟩ hp
  rcases List.mem_append.mp (h _ (cons_mem_tagS.mpr hp)) with h' | h'
  · exact cons_mem_tagS.mp h'
  · obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hD2 _ h'
    simp only [List.cons.injEq] at hk; omega

theorem subset_rest_of_append {i : Nat} {C2 D1 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD1 : D1 ∈ prodS (i + 1) Ls) (h : ∀ p ∈ D1, p ∈ tagS i C2 ++ D2) :
    ∀ p ∈ D1, p ∈ D2 := by
  intro p hp
  rcases List.mem_append.mp (h p hp) with h' | h'
  · exfalso
    obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hD1 p hp
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h'
    rw [← hq] at hk
    simp only [List.cons.injEq] at hk; omega
  · exact h'

theorem subset_tagT_of_append {j : Nat} {C1 C2 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD2 : D2 ∈ prodT (j + 1) Ls) (h : ∀ p ∈ tagT j C1, p ∈ tagT j C2 ++ D2) :
    ∀ p ∈ C1, p ∈ C2 := by
  rintro ⟨s, t⟩ hp
  rcases List.mem_append.mp (h _ (cons_mem_tagT.mpr hp)) with h' | h'
  · exact cons_mem_tagT.mp h'
  · obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hD2 _ h'
    simp only [List.cons.injEq] at hk; omega

theorem subset_restT_of_append {j : Nat} {C2 D1 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD1 : D1 ∈ prodT (j + 1) Ls) (h : ∀ p ∈ D1, p ∈ tagT j C2 ++ D2) :
    ∀ p ∈ D1, p ∈ D2 := by
  intro p hp
  rcases List.mem_append.mp (h p hp) with h' | h'
  · exfalso
    obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hD1 p hp
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h'
    rw [← hq] at hk
    simp only [List.cons.injEq] at hk; omega
  · exact h'

theorem inj_prodS {T : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B1 ∈ shuffles c T, ∀ B2 ∈ shuffles c T, SetEq B1 B2 → B1 = B2) →
      ∀ (i : Nat), ∀ B1 ∈ prodS i (cs.map fun c => shuffles c T),
        ∀ B2 ∈ prodS i (cs.map fun c => shuffles c T), SetEq B1 B2 → B1 = B2
  | [], _, i, B1, h1, B2, h2, _ => by
    simp [prodS] at h1 h2; rw [h1, h2]
  | c :: cs, ih, i, B1, h1, B2, h2, e => by
    simp only [List.map, prodS] at h1 h2
    obtain ⟨A1, hA1, D1, hD1, rfl⟩ := mem_product.mp h1
    obtain ⟨C1, hC1, rfl⟩ := List.mem_map.mp hA1
    obtain ⟨A2, hA2, D2, hD2, rfl⟩ := mem_product.mp h2
    obtain ⟨C2, hC2, rfl⟩ := List.mem_map.mp hA2
    have eC : SetEq C1 C2 := fun p =>
      ⟨subset_tagS_of_append hD2 (fun q hq => (e q).mp (List.mem_append_left _ hq)) p,
       subset_tagS_of_append hD1 (fun q hq => (e q).mpr (List.mem_append_left _ hq)) p⟩
    have eD : SetEq D1 D2 := fun p =>
      ⟨subset_rest_of_append hD1 (fun q hq => (e q).mp (List.mem_append_right _ hq)) p,
       subset_rest_of_append hD2 (fun q hq => (e q).mpr (List.mem_append_right _ hq)) p⟩
    rw [ih c List.mem_cons_self C1 hC1 C2 hC2 eC,
        inj_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1) D1 hD1 D2 hD2 eD]

theorem inj_prodT {S : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B1 ∈ shuffles S c, ∀ B2 ∈ shuffles S c, SetEq B1 B2 → B1 = B2) →
      ∀ (j : Nat), ∀ B1 ∈ prodT j (cs.map fun c => shuffles S c),
        ∀ B2 ∈ prodT j (cs.map fun c => shuffles S c), SetEq B1 B2 → B1 = B2
  | [], _, j, B1, h1, B2, h2, _ => by
    simp [prodT] at h1 h2; rw [h1, h2]
  | c :: cs, ih, j, B1, h1, B2, h2, e => by
    simp only [List.map, prodT] at h1 h2
    obtain ⟨A1, hA1, D1, hD1, rfl⟩ := mem_product.mp h1
    obtain ⟨C1, hC1, rfl⟩ := List.mem_map.mp hA1
    obtain ⟨A2, hA2, D2, hD2, rfl⟩ := mem_product.mp h2
    obtain ⟨C2, hC2, rfl⟩ := List.mem_map.mp hA2
    have eC : SetEq C1 C2 := fun p =>
      ⟨subset_tagT_of_append hD2 (fun q hq => (e q).mp (List.mem_append_left _ hq)) p,
       subset_tagT_of_append hD1 (fun q hq => (e q).mpr (List.mem_append_left _ hq)) p⟩
    have eD : SetEq D1 D2 := fun p =>
      ⟨subset_restT_of_append hD1 (fun q hq => (e q).mp (List.mem_append_right _ hq)) p,
       subset_restT_of_append hD2 (fun q hq => (e q).mpr (List.mem_append_right _ hq)) p⟩
    rw [ih c List.mem_cons_self C1 hC1 C2 hC2 eC,
        inj_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1) D1 hD1 D2 hD2 eD]

theorem root_not_mem_prodT {j : Nat} {Ls : List (List Shuffle)} {A : Shuffle}
    (hA : A ∈ prodT j Ls) : ([], []) ∉ A := by
  intro h
  obtain ⟨k, w, hk, _⟩ := head_of_mem_prodT hA _ h
  cases hk

theorem root_mem_column_append (T : Tree) (A : Shuffle) :
    ([], []) ∈ column (vertices T) ++ A :=
  List.mem_append_left _ (mem_column.mpr ⟨rfl, root_mem_vertices T⟩)

theorem subset_of_column_append {Ls : List (List Shuffle)} {B1 B2 : Shuffle} {VT : List Vertex}
    (h1 : B1 ∈ prodS 0 Ls) (h : ∀ p ∈ B1, p ∈ column VT ++ B2) : ∀ p ∈ B1, p ∈ B2 := by
  intro p hp
  rcases List.mem_append.mp (h p hp) with h' | h'
  · exfalso
    obtain ⟨k, w, hk, _⟩ := head_of_mem_prodS h1 p hp
    rw [(mem_column.mp h').1] at hk
    cases hk
  · exact h'

theorem shuffles_inj_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n →
      ∀ B1 ∈ shuffles S T, ∀ B2 ∈ shuffles S T, SetEq B1 B2 → B1 = B2 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        intro B1 h1 B2 h2 e
        rw [shuffles.eq_1] at h1 h2
        have ihS := fun s (hs : s ∈ ss) => by
          have := size_lt_of_mem hs
          exact ih _ (by omega) s (node ts) rfl
        have ihT := fun t (ht : t ∈ ts) => by
          have := size_lt_of_mem ht
          exact ih _ (by omega) (node ss) t rfl
        rcases List.mem_append.mp h1 with h1 | h1 <;>
          rcases List.mem_append.mp h2 with h2 | h2
        · obtain ⟨A1, hA1, rfl⟩ := List.mem_map.mp h1
          obtain ⟨A2, hA2, rfl⟩ := List.mem_map.mp h2
          have eA : SetEq A1 A2 := fun p =>
            ⟨subset_of_column_append hA1 (fun q hq => (e q).mp (List.mem_append_right _ hq)) p,
             subset_of_column_append hA2 (fun q hq => (e q).mpr (List.mem_append_right _ hq)) p⟩
          rw [inj_prodS ihS 0 A1 hA1 A2 hA2 eA]
        · obtain ⟨A1, _, rfl⟩ := List.mem_map.mp h1
          exact absurd ((e _).mp (root_mem_column_append _ _)) (root_not_mem_prodT h2)
        · obtain ⟨A2, _, rfl⟩ := List.mem_map.mp h2
          exact absurd ((e _).mpr (root_mem_column_append _ _)) (root_not_mem_prodT h1)
        · exact inj_prodT ihT 0 B1 h1 B2 h2 e

/-- **(d)** Two entries of `shuffles S T` with the same members are the same entry. -/
theorem shuffles_inj (S T : Tree) :
    ∀ B1 ∈ shuffles S T, ∀ B2 ∈ shuffles S T, SetEq B1 B2 → B1 = B2 :=
  shuffles_inj_aux _ S T rfl

/-! ## (e) No duplicate entries -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne] at h
  exact h.imp fun hab he => hab (hf _ _ he)

theorem tagS_inj {i : Nat} {A B : Shuffle} (h : tagS i A = tagS i B) : A = B := by
  unfold tagS at h
  rwa [List.map_inj_right] at h
  rintro ⟨s, t⟩ ⟨s', t'⟩ he
  simp only [Prod.mk.injEq, List.cons.injEq] at he
  obtain ⟨⟨_, rfl⟩, rfl⟩ := he
  rfl

theorem tagT_inj {j : Nat} {A B : Shuffle} (h : tagT j A = tagT j B) : A = B := by
  unfold tagT at h
  rwa [List.map_inj_right] at h
  rintro ⟨s, t⟩ ⟨s', t'⟩ he
  simp only [Prod.mk.injEq, List.cons.injEq] at he
  obtain ⟨rfl, ⟨_, rfl⟩⟩ := he
  rfl

/-- If `A, A'` satisfy `P` pointwise and `B, B'` fail it, `A ++ B = A' ++ B'` forces `A = A'`. -/
theorem append_eq_sep {P : Vertex × Vertex → Prop} :
    ∀ {A A' B B' : Shuffle}, (∀ p ∈ A, P p) → (∀ p ∈ A', P p) →
      (∀ p ∈ B, ¬ P p) → (∀ p ∈ B', ¬ P p) → A ++ B = A' ++ B' → A = A'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], a :: A', B, B', _, hA', hB, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    exact absurd (hA' a List.mem_cons_self) (hB a (h ▸ List.mem_cons_self))
  | a :: A, [], B, B', hA, _, _, hB', h => by
    simp only [List.nil_append, List.cons_append] at h
    exact absurd (hA a List.mem_cons_self) (hB' a (h ▸ List.mem_cons_self))
  | a :: A, a' :: A', B, B', hA, hA', hB, hB', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [append_eq_sep (fun p hp => hA p (List.mem_cons_of_mem _ hp))
      (fun p hp => hA' p (List.mem_cons_of_mem _ hp)) hB hB' h]

theorem nodup_product :
    ∀ {L M : List Shuffle}, L.Nodup → M.Nodup →
      (∀ A ∈ L, ∀ A' ∈ L, ∀ B ∈ M, ∀ B' ∈ M, A ++ B = A' ++ B' → A = A') →
      (product L M).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | A :: L, M, hL, hM, hsep => by
    rw [List.nodup_cons] at hL
    simp only [product]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ => List.append_cancel_left) hM,
      nodup_product hL.2 hM (fun A' hA' A'' hA'' =>
        hsep A' (List.mem_cons_of_mem _ hA') A'' (List.mem_cons_of_mem _ hA'')), ?_⟩
    intro C hC C' hC' he
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
    obtain ⟨A', hA', B', hB', rfl⟩ := mem_product.mp hC'
    have := hsep A List.mem_cons_self A' (List.mem_cons_of_mem _ hA') B hB B' hB' he
    subst this
    exact hL.1 hA'

theorem nodup_prodS {T : Tree} :
    ∀ {cs : List Tree}, (∀ c ∈ cs, (shuffles c T).Nodup) →
      ∀ (i : Nat), (prodS i (cs.map fun c => shuffles c T)).Nodup
  | [], _, _ => by simp [prodS]
  | c :: cs, ih, i => by
    simp only [List.map, prodS]
    apply nodup_product
    · exact nodup_map_of_inj (fun _ _ => tagS_inj) (ih c List.mem_cons_self)
    · exact nodup_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1)
    · intro A hA A' hA' B hB B' hB' he
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hA
      obtain ⟨C', _, rfl⟩ := List.mem_map.mp hA'
      have hhead : ∀ (C : Shuffle), ∀ p ∈ tagS i C, ∃ w, p.1 = i :: w := by
        rintro C ⟨s, t⟩ hp
        obtain ⟨s', rfl, _⟩ := mem_tagS.mp hp
        exact ⟨s', rfl⟩
      have hrest : ∀ {D : Shuffle}, D ∈ prodS (i + 1) (cs.map fun c => shuffles c T) →
          ∀ p ∈ D, ¬ ∃ w, p.1 = i :: w := by
        rintro D hD p hp ⟨w, hw⟩
        obtain ⟨k, w', hk, hik⟩ := head_of_mem_prodS hD p hp
        rw [hw] at hk; simp only [List.cons.injEq] at hk; omega
      exact append_eq_sep (hhead C) (hhead C') (hrest hB) (hrest hB') he

theorem nodup_prodT {S : Tree} :
    ∀ {cs : List Tree}, (∀ c ∈ cs, (shuffles S c).Nodup) →
      ∀ (j : Nat), (prodT j (cs.map fun c => shuffles S c)).Nodup
  | [], _, _ => by simp [prodT]
  | c :: cs, ih, j => by
    simp only [List.map, prodT]
    apply nodup_product
    · exact nodup_map_of_inj (fun _ _ => tagT_inj) (ih c List.mem_cons_self)
    · exact nodup_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1)
    · intro A hA A' hA' B hB B' hB' he
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hA
      obtain ⟨C', _, rfl⟩ := List.mem_map.mp hA'
      have hhead : ∀ (C : Shuffle), ∀ p ∈ tagT j C, ∃ w, p.2 = j :: w := by
        rintro C ⟨s, t⟩ hp
        obtain ⟨t', rfl, _⟩ := mem_tagT.mp hp
        exact ⟨t', rfl⟩
      have hrest : ∀ {D : Shuffle}, D ∈ prodT (j + 1) (cs.map fun c => shuffles S c) →
          ∀ p ∈ D, ¬ ∃ w, p.2 = j :: w := by
        rintro D hD p hp ⟨w, hw⟩
        obtain ⟨k, w', hk, hjk⟩ := head_of_mem_prodT hD p hp
        rw [hw] at hk; simp only [List.cons.injEq] at hk; omega
      exact append_eq_sep (hhead C) (hhead C') (hrest hB) (hrest hB') he

theorem shuffles_nodup_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n → (shuffles S T).Nodup := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        rw [shuffles.eq_1, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun _ _ => List.append_cancel_left)
          (nodup_prodS (fun s hs => by
            have := size_lt_of_mem hs
            exact ih _ (by omega) s (node ts) rfl) 0),
          nodup_prodT (fun t ht => by
            have := size_lt_of_mem ht
            exact ih _ (by omega) (node ss) t rfl) 0, ?_⟩
        intro B1 h1 B2 h2 he
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp h1
        have := root_mem_column_append (node ts) A
        rw [he] at this
        exact root_not_mem_prodT h2 this

/-- **(e)** `shuffles S T` lists every shuffle exactly once. -/
theorem shuffles_nodup (S T : Tree) : (shuffles S T).Nodup :=
  shuffles_nodup_aux _ S T rfl

/-! ## The lattice theorem, bundled -/

/-- **Lattice theorem.** `shuffles S T` is a duplicate-free list of length `sh S T`
whose entries are exactly (up to set equality, with no two entries set-equal)
the admissible subsets of `V(S) × V(T)`: the subsets down-closed in `S` and
up-closed in `T`.  Hence `sh S T` is the number of such subsets. -/
theorem lattice_theorem (S T : Tree) :
    (shuffles S T).length = sh S T ∧
    (shuffles S T).Nodup ∧
    (∀ B ∈ shuffles S T, Admissible S T B) ∧
    (∀ A, Admissible S T A → ∃ B ∈ shuffles S T, SetEq A B) ∧
    (∀ B1 ∈ shuffles S T, ∀ B2 ∈ shuffles S T, SetEq B1 B2 → B1 = B2) :=
  ⟨length_shuffles S T, shuffles_nodup S T, shuffles_sound S T,
   shuffles_complete S T, shuffles_inj S T⟩

end Tree
end ShuffleLattice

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
def prnL : List PT → List ShuffleLattice.Tree
  | [] => []
  | .leaf :: ds => prnL ds
  | .node es :: ds => .node (prnL es) :: prnL ds

/-- The vertex poset of a tree with leaves, as a `ShuffleLattice.Tree`
(only meaningful for `t ≠ η`). -/
def prn : PT → ShuffleLattice.Tree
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

theorem prnL_get_inv : ∀ (ds : List PT) (k : Nat) (t : ShuffleLattice.Tree),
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
    x ∈ ShuffleLattice.Tree.withIdx i Vs ↔ ∃ j V w, x = (i + j) :: w ∧ Vs[j]? = some V ∧ w ∈ V := by
  intro Vs
  induction Vs with
  | nil => intro i x; simp [ShuffleLattice.Tree.withIdx]
  | cons V Vs ih =>
    intro i x
    simp only [ShuffleLattice.Tree.withIdx, List.mem_append, List.mem_map, ih (i + 1)]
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

theorem mem_vertices {cs : List ShuffleLattice.Tree} {x : List Nat} :
    x ∈ ShuffleLattice.Tree.vertices (.node cs) ↔
      x = [] ∨ ∃ k c w, x = k :: w ∧ cs[k]? = some c ∧ w ∈ ShuffleLattice.Tree.vertices c := by
  rw [ShuffleLattice.Tree.vertices, List.mem_cons, mem_withIdx]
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
    vmap t p ∈ ShuffleLattice.Tree.vertices (prn t) := by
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
    x ∈ ShuffleLattice.Tree.vertices (prn t) → ∃ p, VPath t p ∧ vmap t p = x := by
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
def toB (S T : PT) (A : ShuffleLattice.Tree.Shuffle) : Pair → Prop :=
  fun x => VPath S x.1 ∧ VPath T x.2 ∧ (vmap S x.1, vmap T x.2) ∉ A

def pairsOf (VS VT : List (List Nat)) : List (List Nat × List Nat) :=
  VS.flatMap fun s => VT.map fun t => (s, t)

/-- From an ideal of `V(S)^op × V(T)` to the complementary `ShuffleLattice` set. -/
noncomputable def toA (S T : PT) (B : Pair → Prop) : ShuffleLattice.Tree.Shuffle :=
  (pairsOf (ShuffleLattice.Tree.vertices (prn S)) (ShuffleLattice.Tree.vertices (prn T))).filter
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
    ShuffleLattice.Tree.Admissible (prn S) (prn T) (toA S T B) where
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

theorem toB_isIdeal {S T : PT} {A : ShuffleLattice.Tree.Shuffle}
    (hA : ShuffleLattice.Tree.Admissible (prn S) (prn T) A) : IsIdeal S T (toB S T A) where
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

theorem toA_toB {S T : PT} {A : ShuffleLattice.Tree.Shuffle}
    (hA : ShuffleLattice.Tree.Admissible (prn S) (prn T) A) (hS : S ≠ .leaf) (hT : T ≠ .leaf) :
    ShuffleLattice.Tree.SetEq (toA S T (toB S T A)) A := by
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

theorem setEq_of_toB {S T : PT} {A A' : ShuffleLattice.Tree.Shuffle}
    (hA : ShuffleLattice.Tree.Admissible (prn S) (prn T) A)
    (hA' : ShuffleLattice.Tree.Admissible (prn S) (prn T) A') (hS : S ≠ .leaf) (hT : T ≠ .leaf)
    (h : ∀ x, toB S T A x ↔ toB S T A' x) : ShuffleLattice.Tree.SetEq A A' := by
  have one : ∀ {A A' : ShuffleLattice.Tree.Shuffle},
      ShuffleLattice.Tree.Admissible (prn S) (prn T) A' →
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
      U.length = ShuffleLattice.Tree.sh (prn S) (prn T) := by
  obtain ⟨hlen, hnd, hsound, hcompl, hinj⟩ := ShuffleLattice.Tree.lattice_theorem (prn S) (prn T)
  obtain ⟨hI, hinjR, hsurj⟩ := reticulo S T
  have hex : ∀ A : ShuffleLattice.Tree.Shuffle, ∃ R : Sh,
      ShuffleLattice.Tree.Admissible (prn S) (prn T) A →
        IsSh [S, T] R ∧ ∀ x, BR S T R x ↔ toB S T A x := by
    intro A
    by_cases hA : ShuffleLattice.Tree.Admissible (prn S) (prn T) A
    · obtain ⟨R, hR, hx⟩ := hsurj _ (toB_isIdeal hA)
      exact ⟨R, fun _ => ⟨hR, hx⟩⟩
    · exact ⟨.leaf, fun h => absurd h hA⟩
  let f := fun A => Classical.choose (hex A)
  have hf : ∀ A, ShuffleLattice.Tree.Admissible (prn S) (prn T) A →
      IsSh [S, T] (f A) ∧ ∀ x, BR S T (f A) x ↔ toB S T A x :=
    fun A => Classical.choose_spec (hex A)
  refine ⟨(ShuffleLattice.Tree.shuffles (prn S) (prn T)).map f, ?_, ?_, ?_⟩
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
    U.length = ShuffleLattice.Tree.sh (prn S) (prn T) := by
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

end ShuffleDendroidal
namespace ShuffleBurnside2

/-! ## 1. List helpers -/

section Helpers
variable {α γ : Type}

theorem nodup_map_on {f : α → γ} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hinj => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on h.2 (fun x hx y hy => hinj x
      (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) he.symm
    exact h.1 (this ▸ hb)

/-- An injective map from a duplicate-free list into another list. -/
theorem length_le_of_injOn {f : α → γ} {l₁ : List α} {l₂ : List γ} (h₁ : l₁.Nodup)
    (hmap : ∀ a ∈ l₁, f a ∈ l₂) (hinj : ∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → a = b) :
    l₁.length ≤ l₂.length := by
  have h := List.Nodup.length_le_of_subset (nodup_map_on h₁ hinj) (l₂ := l₂) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hmap a ha)
  simpa using h

/-- A duplicate-free sublist-by-membership of the same length contains everything. -/
theorem subset_of_length_le {l₁ l₂ : List α} (h₁ : l₁.Nodup) (hsub : l₁ ⊆ l₂)
    (hlen : l₂.length ≤ l₁.length) : l₂ ⊆ l₁ := by
  intro a ha
  refine Classical.byContradiction fun hn => ?_
  have : (a :: l₁).length ≤ l₂.length :=
    List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hn, h₁⟩)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hsub hx)
  simp at this; omega

theorem sum_map_zero (l : List α) (f : α → Nat) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sum_map_add (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_congr {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem mul_sum_map (n : Nat) (l : List α) (f : α → Nat) :
    n * (l.map f).sum = (l.map fun a => n * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-- If `n * f a = c` on a list, then `n * Σ f = |l| * c`. -/
theorem mul_sum_const {l : List α} {f : α → Nat} {n c : Nat} (h : ∀ a ∈ l, n * f a = c) :
    n * (l.map f).sum = l.length * c := by
  rw [mul_sum_map, sum_map_congr h]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

variable [BEq α] [LawfulBEq α]

theorem sum_indicator_eq_one {a : α} : ∀ {O : List α}, O.Nodup → a ∈ O →
    (O.map fun z => if (a == z) = true then 1 else 0).sum = 1
  | [], _, h => absurd h List.not_mem_nil
  | z :: O, hn, h => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases haz : a = z
    · subst haz
      rw [sum_map_zero O _ (fun y hy => by
        have : a ≠ y := fun e => hn.1 (e ▸ hy)
        simp [this])]
      simp
    · have hO : a ∈ O := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h haz
        · exact h
      rw [sum_indicator_eq_one hn.2 hO]
      simp [haz]

/-- Splitting a list into the fibres of a map with values in a duplicate-free list. -/
theorem length_eq_sum_fibres {G : Type} (f : G → α) {O : List α} (hO : O.Nodup) :
    ∀ (l : List G), (∀ g ∈ l, f g ∈ O) →
      l.length = (O.map fun z => (l.filter fun g => f g == z).length).sum
  | [], _ => by rw [sum_map_zero O _ (fun _ _ => by simp)]; rfl
  | g :: l, h => by
    have ih := length_eq_sum_fibres f hO l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have e : (O.map fun z => ((g :: l).filter fun g => f g == z).length) =
        (O.map fun z => (if (f g == z) = true then 1 else 0) +
          (l.filter fun g => f g == z).length) := by
      apply List.map_congr_left
      intro z _
      by_cases hz : (f g == z) = true <;> simp [hz] <;> omega
    rw [e, sum_map_add, sum_indicator_eq_one hO (h g List.mem_cons_self), ← ih]
    simp; omega

omit [BEq α] [LawfulBEq α] in
/-- Double counting of a relation between two lists. -/
theorem sum_filter_comm {G : Type} (R : G → α → Bool) (ys : List α) :
    ∀ gs : List G, (gs.map fun g => (ys.filter (R g)).length).sum =
      (ys.map fun y => (gs.filter fun g => R g y).length).sum
  | [] => by rw [sum_map_zero ys _ (fun _ _ => by simp)]; rfl
  | g :: gs => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_filter_comm R ys gs]
    have e : (ys.map fun y => ((g :: gs).filter fun g => R g y).length) =
        (ys.map fun y => (if R g y = true then 1 else 0) +
          (gs.filter fun g => R g y).length) := by
      apply List.map_congr_left
      intro y _
      by_cases hz : R g y = true <;> simp [hz] <;> omega
    rw [e, sum_map_add]
    congr 1
    clear e
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases hz : R g y = true <;> simp [hz, ih] <;> omega

omit [BEq α] [LawfulBEq α] in
theorem length_filter_split (p q : α → Bool) (l : List α) :
    (l.filter p).length = ((l.filter q).filter p).length + ((l.filter fun x => !q x).filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true <;> by_cases hp : p a = true <;>
      simp [hq, hp, ih] <;> omega

end Helpers

/-! ## 2. Finite groups as lists, finite actions, Burnside's lemma -/

/-- A finite group, given by the duplicate-free list of its elements and the
operations; the group laws are only required on the listed elements. -/
structure FinGroup (G : Type) where
  elems : List G
  mul : G → G → G
  one : G
  inv : G → G
  nodup : elems.Nodup
  one_mem : one ∈ elems
  mul_mem : ∀ a ∈ elems, ∀ b ∈ elems, mul a b ∈ elems
  inv_mem : ∀ a ∈ elems, inv a ∈ elems
  mul_assoc : ∀ a ∈ elems, ∀ b ∈ elems, ∀ c ∈ elems, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a ∈ elems, mul one a = a
  inv_mul : ∀ a ∈ elems, mul (inv a) a = one
  mul_inv : ∀ a ∈ elems, mul a (inv a) = one

namespace FinGroup
variable {G : Type} (Γ : FinGroup G)

theorem left_cancel {a b c : G} (ha : a ∈ Γ.elems) (hb : b ∈ Γ.elems) (hc : c ∈ Γ.elems)
    (h : Γ.mul a b = Γ.mul a c) : b = c := by
  have hi := Γ.inv_mem a ha
  calc b = Γ.mul (Γ.mul (Γ.inv a) a) b := by rw [Γ.inv_mul a ha, Γ.one_mul b hb]
    _ = Γ.mul (Γ.inv a) (Γ.mul a b) := Γ.mul_assoc _ hi _ ha _ hb
    _ = Γ.mul (Γ.inv a) (Γ.mul a c) := by rw [h]
    _ = Γ.mul (Γ.mul (Γ.inv a) a) c := (Γ.mul_assoc _ hi _ ha _ hc).symm
    _ = c := by rw [Γ.inv_mul a ha, Γ.one_mul c hc]

theorem mul_one {a : G} (ha : a ∈ Γ.elems) : Γ.mul a Γ.one = a := by
  have hi := Γ.inv_mem a ha
  calc Γ.mul a Γ.one = Γ.mul a (Γ.mul (Γ.inv a) a) := by rw [Γ.inv_mul a ha]
    _ = Γ.mul (Γ.mul a (Γ.inv a)) a := (Γ.mul_assoc _ ha _ hi _ ha).symm
    _ = a := by rw [Γ.mul_inv a ha, Γ.one_mul a ha]

end FinGroup

/-- A left action of a finite group on a finite duplicate-free list `xs`. -/
structure FinAction {G : Type} (Γ : FinGroup G) (α : Type) where
  xs : List α
  act : G → α → α
  nodup : xs.Nodup
  stable : ∀ g ∈ Γ.elems, ∀ x ∈ xs, act g x ∈ xs
  act_one : ∀ x ∈ xs, act Γ.one x = x
  act_mul : ∀ g ∈ Γ.elems, ∀ h ∈ Γ.elems, ∀ x ∈ xs, act (Γ.mul g h) x = act g (act h x)

section Orbits
variable {G α : Type} [BEq α] [LawfulBEq α]

/-- `y` lies in the orbit of `x`. -/
def inOrb (gs : List G) (act : G → α → α) (x y : α) : Bool := gs.any fun g => act g x == y

/-- Orbit representatives: keep the first element, delete its orbit, repeat
(`n` is fuel; `n = xs.length` suffices). -/
def orbitRepsAux (gs : List G) (act : G → α → α) : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: t => x :: orbitRepsAux gs act n (t.filter fun y => !inOrb gs act x y)

def orbitReps (gs : List G) (act : G → α → α) (xs : List α) : List α :=
  orbitRepsAux gs act xs.length xs

/-- The number of orbits. -/
def orbitCount (gs : List G) (act : G → α → α) (xs : List α) : Nat :=
  (orbitReps gs act xs).length

/-- `|Fix g|`, the number of points of `xs` fixed by `g`. -/
def fixCount (act : G → α → α) (g : G) (xs : List α) : Nat :=
  (xs.filter fun x => act g x == x).length

/-- The stabiliser of `x`, as a sublist of `gs`. -/
def stab (gs : List G) (act : G → α → α) (x : α) : List G :=
  gs.filter fun g => act g x == x

theorem inOrb_iff {gs : List G} {act : G → α → α} {x y : α} :
    inOrb gs act x y = true ↔ ∃ g ∈ gs, act g x = y := by
  simp [inOrb]

theorem length_filter_lt (x : α) (t : List α) (p : α → Bool) :
    (t.filter p).length < (x :: t).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem orbitReps_subset (gs : List G) (act : G → α → α) :
    ∀ n (xs : List α), xs.length ≤ n → orbitRepsAux gs act n xs ⊆ xs
  | n, [], _ => by cases n <;> simp [orbitRepsAux]
  | 0, _ :: _, h => by simp at h
  | n + 1, x :: t, h => by
    rw [orbitRepsAux]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · have := length_filter_lt x t (fun y => !inOrb gs act x y)
      exact List.mem_cons_of_mem _ (List.mem_filter.mp
        (orbitReps_subset gs act n _ (by simp at h this ⊢; omega) hr)).1

/-- Distinct representatives lie in distinct orbits. -/
theorem orbitReps_pairwise (gs : List G) (act : G → α → α) :
    ∀ n (xs : List α), xs.length ≤ n →
      (orbitRepsAux gs act n xs).Pairwise fun r r' => inOrb gs act r r' = false
  | n, [], _ => by cases n <;> simp [orbitRepsAux]
  | 0, _ :: _, h => by simp at h
  | n + 1, x :: t, h => by
    rw [orbitRepsAux]
    have := length_filter_lt x t (fun y => !inOrb gs act x y)
    have hl : (t.filter fun y => !inOrb gs act x y).length ≤ n := by
      simp at h this ⊢; omega
    refine List.Pairwise.cons ?_ (orbitReps_pairwise gs act n _ hl)
    intro r' hr'
    have := orbitReps_subset gs act n _ hl hr'
    simpa using (List.mem_filter.mp this).2

section Laws
variable {G α : Type} [BEq α] [LawfulBEq α] (Γ : FinGroup G) (act : G → α → α) (U : List α)
  (hone : ∀ x ∈ U, act Γ.one x = x)
  (hmul : ∀ g ∈ Γ.elems, ∀ h ∈ Γ.elems, ∀ x ∈ U, act (Γ.mul g h) x = act g (act h x))
include hone hmul

/-- Every point lies in the orbit of some representative. -/
theorem orbitReps_cover : ∀ n (xs : List α), xs.length ≤ n → xs ⊆ U →
    ∀ y ∈ xs, ∃ r ∈ orbitRepsAux Γ.elems act n xs, inOrb Γ.elems act r y = true
  | _, [], _, _, y, hy => absurd hy List.not_mem_nil
  | 0, _ :: _, h, _, _, _ => by simp at h
  | n + 1, x :: t, h, hU, y, hy => by
    rw [orbitRepsAux]
    by_cases hxy : inOrb Γ.elems act x y = true
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · have hyt : y ∈ t := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (inOrb_iff.mpr ⟨Γ.one, Γ.one_mem, hone y (hU List.mem_cons_self)⟩) hxy
        · exact hy
      have := length_filter_lt x t (fun y => !inOrb Γ.elems act x y)
      obtain ⟨r, hr, hry⟩ := orbitReps_cover n (t.filter fun y => !inOrb Γ.elems act x y)
        (by simp at h this ⊢; omega)
        (fun z hz => hU (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)) y
        (List.mem_filter.mpr ⟨hyt, by simpa using hxy⟩)
      exact ⟨r, List.mem_cons_of_mem _ hr, hry⟩

/-- Points in one orbit have the same orbit. -/
theorem inOrb_congr {x y : α} (hx : x ∈ U) (hxy : inOrb Γ.elems act x y = true) (z : α) :
    inOrb Γ.elems act y z = inOrb Γ.elems act x z := by
  obtain ⟨h, hh, rfl⟩ := inOrb_iff.mp hxy
  apply Bool.eq_iff_iff.mpr
  rw [inOrb_iff, inOrb_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨Γ.mul g h, Γ.mul_mem _ hg _ hh, hmul g hg h hh x hx⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨Γ.mul g (Γ.inv h), Γ.mul_mem _ hg _ (Γ.inv_mem _ hh), ?_⟩
    have hgi := Γ.mul_mem _ hg _ (Γ.inv_mem _ hh)
    rw [← hmul _ hgi h hh x hx, Γ.mul_assoc _ hg _ (Γ.inv_mem _ hh) _ hh, Γ.inv_mul _ hh,
      Γ.mul_one hg]

/-- The fibre of `g ↦ g·x` over a point of the orbit has the size of the stabiliser. -/
theorem fibre_length {x z : α} (hx : x ∈ U) (hz : inOrb Γ.elems act x z = true) :
    (Γ.elems.filter fun g => act g x == z).length = (stab Γ.elems act x).length := by
  obtain ⟨h, hh, rfl⟩ := inOrb_iff.mp hz
  have hnd : ∀ p : G → Bool, (Γ.elems.filter p).Nodup := fun p => List.Pairwise.filter _ Γ.nodup
  have hi := Γ.inv_mem _ hh
  unfold stab
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := Γ.mul (Γ.inv h)) (hnd _) ?_ ?_
    · intro g hg
      obtain ⟨hg, he⟩ := List.mem_filter.mp hg
      refine List.mem_filter.mpr ⟨Γ.mul_mem _ hi _ hg, beq_iff_eq.mpr ?_⟩
      rw [hmul _ hi _ hg x hx, beq_iff_eq.mp he, ← hmul _ hi _ hh x hx, Γ.inv_mul _ hh, hone x hx]
    · intro a ha b hb e
      exact Γ.left_cancel hi (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 e
  · refine length_le_of_injOn (f := Γ.mul h) (hnd _) ?_ ?_
    · intro g hg
      obtain ⟨hg, he⟩ := List.mem_filter.mp hg
      refine List.mem_filter.mpr ⟨Γ.mul_mem _ hh _ hg, beq_iff_eq.mpr ?_⟩
      rw [hmul _ hh _ hg x hx, beq_iff_eq.mp he]
    · intro a ha b hb e
      exact Γ.left_cancel hh (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 e

/-- **Orbit–stabiliser**: `|G| = |G·x| · |G_x|`. -/
theorem orbit_stabilizer {xs : List α} (hnd : xs.Nodup) (hsub : xs ⊆ U)
    (hst : ∀ g ∈ Γ.elems, ∀ x ∈ xs, act g x ∈ xs) {x : α} (hx : x ∈ xs) :
    Γ.elems.length = (xs.filter (inOrb Γ.elems act x)).length * (stab Γ.elems act x).length := by
  have hO : (xs.filter (inOrb Γ.elems act x)).Nodup := List.Pairwise.filter _ hnd
  rw [length_eq_sum_fibres (fun g => act g x) hO Γ.elems (fun g hg =>
    List.mem_filter.mpr ⟨hst g hg x hx, inOrb_iff.mpr ⟨g, hg, rfl⟩⟩)]
  have := mul_sum_const (n := 1) (c := (stab Γ.elems act x).length)
    (l := xs.filter (inOrb Γ.elems act x))
    (f := fun z => (Γ.elems.filter fun g => act g x == z).length)
    (fun z hz => by
      rw [Nat.one_mul]
      exact fibre_length Γ act U hone hmul (hsub hx) (List.mem_filter.mp hz).2)
  simpa using this

theorem burnside_aux : ∀ n (xs : List α), xs.length ≤ n → xs.Nodup → xs ⊆ U →
    (∀ g ∈ Γ.elems, ∀ x ∈ xs, act g x ∈ xs) →
    Γ.elems.length * (orbitRepsAux Γ.elems act n xs).length =
      (Γ.elems.map fun g => fixCount act g xs).sum
  | n, [], _, _, _, _ => by
    rw [sum_map_zero _ (fun g => fixCount act g []) (fun _ _ => rfl)]
    cases n <;> simp [orbitRepsAux]
  | 0, _ :: _, h, _, _, _ => by simp at h
  | n + 1, x :: t, h, hnd, hU, hst => by
    rw [orbitRepsAux, List.length_cons]
    have hxU : x ∈ U := hU List.mem_cons_self
    have hxx : inOrb Γ.elems act x x = true :=
      inOrb_iff.mpr ⟨Γ.one, Γ.one_mem, hone x hxU⟩
    have hrest_eq : (x :: t).filter (fun y => !inOrb Γ.elems act x y) =
        t.filter (fun y => !inOrb Γ.elems act x y) := by
      rw [List.filter_cons]; simp [hxx]
    have hsplit : ∀ g, fixCount act g (x :: t) =
        fixCount act g ((x :: t).filter (inOrb Γ.elems act x)) +
        fixCount act g (t.filter (fun y => !inOrb Γ.elems act x y)) := by
      intro g; unfold fixCount; rw [length_filter_split _ (inOrb Γ.elems act x), hrest_eq]
    rw [sum_map_congr (fun g _ => hsplit g), sum_map_add]
    have hlen : (t.filter (fun y => !inOrb Γ.elems act x y)).length ≤ n := by
      have := length_filter_lt x t (fun y => !inOrb Γ.elems act x y)
      simp at h this ⊢; omega
    have hrnd : (t.filter (fun y => !inOrb Γ.elems act x y)).Nodup :=
      List.Pairwise.filter _ (List.nodup_cons.mp hnd).2
    have hrU : (t.filter (fun y => !inOrb Γ.elems act x y)) ⊆ U :=
      fun z hz => hU (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)
    have hrst : ∀ g ∈ Γ.elems, ∀ y ∈ t.filter (fun y => !inOrb Γ.elems act x y),
        act g y ∈ t.filter (fun y => !inOrb Γ.elems act x y) := by
      intro g hg y hy
      obtain ⟨hyt, hyq⟩ := List.mem_filter.mp hy
      have hyq : inOrb Γ.elems act x y = false := by simpa using hyq
      have hgy : act g y ∈ x :: t := hst g hg y (List.mem_cons_of_mem _ hyt)
      have hgq : inOrb Γ.elems act x (act g y) = false := by
        cases hc : inOrb Γ.elems act x (act g y)
        · rfl
        · exfalso
          have h1 : inOrb Γ.elems act (act g y) y = true :=
            inOrb_iff.mpr ⟨Γ.inv g, Γ.inv_mem _ hg, by
              rw [← hmul _ (Γ.inv_mem _ hg) _ hg y (hrU hy), Γ.inv_mul _ hg, hone y (hrU hy)]⟩
          rw [inOrb_congr Γ act U hone hmul hxU hc y, hyq] at h1
          exact Bool.false_ne_true h1
      refine List.mem_filter.mpr ⟨?_, by simp [hgq]⟩
      rcases List.mem_cons.mp hgy with e | e
      · rw [e, hxx] at hgq; exact absurd hgq (by decide)
      · exact e
    rw [← burnside_aux n _ hlen hrnd hrU hrst]
    have hO : (Γ.elems.map fun g =>
        fixCount act g ((x :: t).filter (inOrb Γ.elems act x))).sum = Γ.elems.length := by
      unfold fixCount
      rw [sum_filter_comm (fun g y => act g y == y) _ Γ.elems]
      have hOpos : 0 < ((x :: t).filter (inOrb Γ.elems act x)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_cons_self, hxx⟩)
      have key : ∀ y ∈ (x :: t).filter (inOrb Γ.elems act x),
          ((x :: t).filter (inOrb Γ.elems act x)).length *
            (Γ.elems.filter fun g => act g y == y).length = Γ.elems.length := by
        intro y hy
        obtain ⟨hyxs, hyq⟩ := List.mem_filter.mp hy
        have := orbit_stabilizer Γ act U hone hmul hnd hU hst hyxs
        have hfe : (x :: t).filter (inOrb Γ.elems act y) = (x :: t).filter (inOrb Γ.elems act x) :=
          List.filter_congr (fun z _ => inOrb_congr Γ act U hone hmul hxU hyq z)
        rw [hfe] at this; unfold stab at this; exact this.symm
      have := mul_sum_const key
      exact Nat.eq_of_mul_eq_mul_left hOpos this
    rw [hO, Nat.mul_add, Nat.mul_one, Nat.add_comm]

end Laws
end Orbits

/-- **Burnside's lemma** (counting form): `|G| · #orbits = Σ_g |Fix g|`. -/
theorem burnside {G α : Type} [BEq α] [LawfulBEq α] {Γ : FinGroup G} (A : FinAction Γ α) :
    Γ.elems.length * orbitCount Γ.elems A.act A.xs =
      (Γ.elems.map fun g => fixCount A.act g A.xs).sum :=
  burnside_aux Γ A.act A.xs A.act_one A.act_mul _ _ (Nat.le_refl _) A.nodup
    (List.Subset.refl _) A.stable

/-- `orbitCount` counts orbits: the representatives lie in `xs`, are pairwise in
different orbits, and every point is in the orbit of a representative. -/
theorem orbitReps_spec {G α : Type} [BEq α] [LawfulBEq α] {Γ : FinGroup G} (A : FinAction Γ α) :
    orbitReps Γ.elems A.act A.xs ⊆ A.xs ∧
    (orbitReps Γ.elems A.act A.xs).Pairwise (fun r r' => inOrb Γ.elems A.act r r' = false) ∧
    ∀ y ∈ A.xs, ∃ r ∈ orbitReps Γ.elems A.act A.xs, inOrb Γ.elems A.act r y = true :=
  ⟨orbitReps_subset _ _ _ _ (Nat.le_refl _), orbitReps_pairwise _ _ _ _ (Nat.le_refl _),
    orbitReps_cover Γ A.act A.xs A.act_one A.act_mul _ _ (Nat.le_refl _) (List.Subset.refl _)⟩

/-! ## 3. Permutation groups of a finite list, and products -/

section Perm
variable {β : Type} [BEq β] [LawfulBEq β]

/-- A permutation of the duplicate-free list `B` is stored as its image list
`p` (`p[i]` is the image of `B[i]`); `app B p` is the map it represents. -/
def app (B p : List β) (b : β) : β := p.getD (B.idxOf b) b

/-- Composition `p ∘ q`. -/
def mulP (B p q : List β) : List β := B.map fun b => app B p (app B q b)

/-- Inverse permutation. -/
def invP (B p : List β) : List β := B.map fun c => B.getD (p.idxOf c) c

/-- All ways of inserting `a` into a list. -/
def insertAll (a : β) : List β → List (List β)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertAll a l).map (b :: ·)

/-- All arrangements of a list. -/
def perms : List β → List (List β)
  | [] => [[]]
  | a :: l => (perms l).flatMap (insertAll a)

/-- Remove repetitions. -/
def dedup {γ : Type} [BEq γ] : List γ → List γ
  | [] => []
  | a :: l => if l.contains a then dedup l else a :: dedup l

/-- `p` preserves and reflects the relation `r` on `B`. -/
def autB (r : β → β → Bool) (B p : List β) : Bool :=
  B.all fun a => B.all fun b => r (app B p a) (app B p b) == r a b

/-- The automorphisms of `(B, r)`, by brute force over all arrangements of `B`. -/
def autList (B : List β) (r : β → β → Bool) : List (List β) :=
  dedup ((perms B).filter (autB r B))

theorem mem_dedup {γ : Type} [BEq γ] [LawfulBEq γ] {x : γ} : ∀ {l : List γ}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: l => by
    unfold dedup
    split
    · next h =>
      rw [mem_dedup]
      have ha : a ∈ l := List.contains_iff_mem.mp h
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hx
    · rw [List.mem_cons, List.mem_cons, mem_dedup]

theorem nodup_dedup {γ : Type} [BEq γ] [LawfulBEq γ] : ∀ (l : List γ), (dedup l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · next h =>
      rw [List.nodup_cons, mem_dedup]
      exact ⟨fun ha => h (List.contains_iff_mem.mpr ha), nodup_dedup l⟩

theorem perm_of_mem_insertAll {a : β} : ∀ {l r : List β}, r ∈ insertAll a l → r.Perm (a :: l)
  | [], r, h => by simp [insertAll] at h; subst h; exact List.Perm.refl _
  | b :: l, r, h => by
    simp only [insertAll, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨r', hr', rfl⟩
    · exact List.Perm.refl _
    · exact ((perm_of_mem_insertAll hr').cons b).trans (List.Perm.swap a b l)

theorem mem_insertAll {a : β} : ∀ (q₁ q₂ : List β), q₁ ++ a :: q₂ ∈ insertAll a (q₁ ++ q₂)
  | [], [] => by simp [insertAll]
  | [], b :: q₂ => by simp [insertAll]
  | c :: q₁, q₂ => by
    simp only [List.cons_append, insertAll, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, mem_insertAll q₁ q₂, rfl⟩

theorem mem_perms {q : List β} : ∀ {B : List β}, q ∈ perms B ↔ q.Perm B
  | [] => by simp [perms]
  | a :: l => by
    simp only [perms, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, hq⟩
      exact (perm_of_mem_insertAll hq).trans ((mem_perms.mp hr).cons a)
    · intro hq
      obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem (hq.mem_iff.mpr List.mem_cons_self)
      have : (q₁ ++ q₂).Perm l := (List.perm_cons a).mp (List.perm_middle.symm.trans hq)
      exact ⟨q₁ ++ q₂, mem_perms.mpr this, mem_insertAll q₁ q₂⟩

theorem mem_autList {B : List β} {r : β → β → Bool} {p : List β} :
    p ∈ autList B r ↔ p.Perm B ∧ autB r B p = true := by
  simp [autList, mem_dedup, mem_perms]

theorem nodup_autList (B : List β) (r : β → β → Bool) : (autList B r).Nodup := nodup_dedup _

theorem autB_iff {r : β → β → Bool} {B p : List β} :
    autB r B p = true ↔ ∀ a ∈ B, ∀ b ∈ B, r (app B p a) (app B p b) = r a b := by
  simp [autB]

theorem getD_of_lt {l : List β} {i : Nat} {d : β} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

variable {B : List β} (hB : B.Nodup)
include hB

theorem app_map {f : β → β} {b : β} (hb : b ∈ B) : app B (B.map f) b = f b := by
  have hi : B.idxOf b < B.length := List.idxOf_lt_length_of_mem hb
  unfold app
  rw [getD_of_lt (by simpa using hi), List.getElem_map, List.getElem_idxOf]

theorem app_self {b : β} (hb : b ∈ B) : app B B b = b := by
  have := app_map hB (f := id) hb
  simpa using this

theorem app_mem {p : List β} (hp : p.Perm B) {b : β} (hb : b ∈ B) : app B p b ∈ B := by
  have hi : B.idxOf b < p.length := hp.length_eq ▸ List.idxOf_lt_length_of_mem hb
  unfold app
  rw [getD_of_lt hi]
  exact hp.mem_iff.mp (List.getElem_mem hi)

theorem app_eq {p : List β} (hp : p.Perm B) {i : Nat} (hi : i < B.length) :
    app B p B[i] = p[i]'(hp.length_eq ▸ hi) := by
  unfold app
  rw [List.Nodup.idxOf_getElem hB, getD_of_lt]

theorem app_inj {p : List β} (hp : p.Perm B) {a b : β} (ha : a ∈ B) (hb : b ∈ B)
    (h : app B p a = app B p b) : a = b := by
  have hpn : p.Nodup := hp.nodup_iff.mpr hB
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib] at h ⊢
  rw [app_eq hB hp hia, app_eq hB hp hib] at h
  have := hpn.eq_of_getElem_eq _ _ h
  simp only [this]

theorem app_invP_app {p : List β} (hp : p.Perm B) {b : β} (hb : b ∈ B) :
    app B (invP B p) (app B p b) = b := by
  have hpn : p.Nodup := hp.nodup_iff.mpr hB
  unfold invP
  rw [app_map hB (app_mem hB hp hb)]
  have hia := List.idxOf_lt_length_of_mem hb
  conv => lhs; rw [← List.getElem_idxOf hia]
  rw [app_eq hB hp hia, List.Nodup.idxOf_getElem hpn, getD_of_lt hia, List.getElem_idxOf]

theorem invP_app {p : List β} (hp : p.Perm B) {c : β} (hc : c ∈ B) :
    app B (invP B p) c ∈ B ∧ app B p (app B (invP B p) c) = c := by
  have hcp : c ∈ p := hp.mem_iff.mpr hc
  have hj : p.idxOf c < B.length := hp.length_eq ▸ List.idxOf_lt_length_of_mem hcp
  unfold invP
  rw [app_map hB hc, getD_of_lt hj]
  refine ⟨List.getElem_mem hj, ?_⟩
  rw [app_eq hB hp hj, List.getElem_idxOf]

/-- An image list is determined by the map it represents. -/
theorem ext_app {p q : List β} (hp : p.length = B.length) (hq : q.length = B.length)
    (h : ∀ b ∈ B, app B p b = app B q b) : p = q := by
  apply List.ext_getElem (hp.trans hq.symm)
  intro i hi₁ hi₂
  have hi : i < B.length := hp ▸ hi₁
  have := h B[i] (List.getElem_mem hi)
  unfold app at this
  rw [List.Nodup.idxOf_getElem hB, getD_of_lt hi₁, getD_of_lt hi₂] at this
  exact this

theorem map_perm {f : β → β} (hf : ∀ b ∈ B, f b ∈ B)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b) : (B.map f).Perm B := by
  have hnd := nodup_map_on hB hinj
  have hsub : B.map f ⊆ B := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact hf b hb
  refine (List.perm_ext_iff_of_nodup hnd hB).mpr fun a => ⟨fun h => hsub h, fun h => ?_⟩
  exact subset_of_length_le hnd hsub (by simp) h

theorem app_mulP {p q : List β} {b : β} (hb : b ∈ B) :
    app B (mulP B p q) b = app B p (app B q b) := app_map hB hb

theorem mulP_perm {p q : List β} (hp : p.Perm B) (hq : q.Perm B) : (mulP B p q).Perm B :=
  map_perm hB (fun _ hb => app_mem hB hp (app_mem hB hq hb))
    (fun _ ha _ hb h => app_inj hB hq ha hb (app_inj hB hp (app_mem hB hq ha) (app_mem hB hq hb) h))

theorem invP_perm {p : List β} (hp : p.Perm B) : (invP B p).Perm B := by
  have key := fun c (hc : c ∈ B) => invP_app hB hp hc
  have e : invP B p = B.map (app B (invP B p)) := by
    apply ext_app hB (by simp [invP]) (by simp)
    intro b hb; rw [app_map hB hb]
  rw [e]
  refine map_perm hB (fun c hc => (key c hc).1) (fun a ha b hb h => ?_)
  rw [← (key a ha).2, ← (key b hb).2, h]

/-- The automorphism group of `(B, r)` as a `FinGroup`. -/
def autGroup (r : β → β → Bool) : FinGroup (List β) where
  elems := autList B r
  mul := mulP B
  one := B
  inv := invP B
  nodup := nodup_autList B r
  one_mem := mem_autList.mpr ⟨List.Perm.refl _, autB_iff.mpr fun a ha b hb => by
    rw [app_self hB ha, app_self hB hb]⟩
  mul_mem := fun p hp q hq => by
    obtain ⟨hp, hrp⟩ := mem_autList.mp hp
    obtain ⟨hq, hrq⟩ := mem_autList.mp hq
    refine mem_autList.mpr ⟨mulP_perm hB hp hq, autB_iff.mpr fun a ha b hb => ?_⟩
    rw [app_mulP hB ha, app_mulP hB hb,
      autB_iff.mp hrp _ (app_mem hB hq ha) _ (app_mem hB hq hb), autB_iff.mp hrq _ ha _ hb]
  inv_mem := fun p hp => by
    obtain ⟨hp, hrp⟩ := mem_autList.mp hp
    refine mem_autList.mpr ⟨invP_perm hB hp, autB_iff.mpr fun a ha b hb => ?_⟩
    have := autB_iff.mp hrp _ (invP_app hB hp ha).1 _ (invP_app hB hp hb).1
    rw [(invP_app hB hp ha).2, (invP_app hB hp hb).2] at this
    exact this.symm
  mul_assoc := fun p hp q hq s hs => by
    have hq := (mem_autList.mp hq).1
    have hs := (mem_autList.mp hs).1
    apply ext_app hB (by simp [mulP]) (by simp [mulP])
    intro b hb
    rw [app_mulP hB hb, app_mulP hB hb, app_mulP hB (app_mem hB hs hb), app_mulP hB hb]
  one_mul := fun p hp => by
    have hp := (mem_autList.mp hp).1
    apply ext_app hB (by simp [mulP]) hp.length_eq
    intro b hb
    rw [app_mulP hB hb, app_self hB (app_mem hB hp hb)]
  inv_mul := fun p hp => by
    have hp := (mem_autList.mp hp).1
    apply ext_app hB (by simp [mulP]) rfl
    intro b hb
    rw [app_mulP hB hb, app_invP_app hB hp hb, app_self hB hb]
  mul_inv := fun p hp => by
    have hp := (mem_autList.mp hp).1
    apply ext_app hB (by simp [mulP]) rfl
    intro b hb
    rw [app_mulP hB hb, (invP_app hB hp hb).2, app_self hB hb]

theorem mem_autGroup {r : β → β → Bool} {p : List β} :
    p ∈ (autGroup hB r).elems ↔ p.Perm B ∧ ∀ a ∈ B, ∀ b ∈ B, r (app B p a) (app B p b) = r a b :=
  mem_autList.trans (and_congr Iff.rfl autB_iff)

end Perm

section Prod
variable {G H : Type}

/-- All pairs. -/
def pairList (l₁ : List G) (l₂ : List H) : List (G × H) := l₁.flatMap fun a => l₂.map fun b => (a, b)

theorem mem_pairList {l₁ : List G} {l₂ : List H} {x : G × H} :
    x ∈ pairList l₁ l₂ ↔ x.1 ∈ l₁ ∧ x.2 ∈ l₂ := by
  obtain ⟨a, b⟩ := x
  simp [pairList]

theorem nodup_pairList {l₂ : List H} (h₂ : l₂.Nodup) : ∀ {l₁ : List G}, l₁.Nodup →
    (pairList l₁ l₂).Nodup
  | [], _ => List.nodup_nil
  | a :: l₁, h₁ => by
    rw [List.nodup_cons] at h₁
    have e : pairList (a :: l₁) l₂ = l₂.map (fun b => (a, b)) ++ pairList l₁ l₂ := by
      simp [pairList]
    rw [e, List.nodup_append]
    refine ⟨nodup_map_on h₂ (fun _ _ _ _ h => (Prod.mk.inj h).2), nodup_pairList h₂ h₁.2, ?_⟩
    intro x hx y hy hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    subst hxy
    exact h₁.1 (mem_pairList.mp hy).1

/-- The direct product of two finite groups. -/
def FinGroup.prod (Γ : FinGroup G) (Δ : FinGroup H) : FinGroup (G × H) where
  elems := pairList Γ.elems Δ.elems
  mul := fun x y => (Γ.mul x.1 y.1, Δ.mul x.2 y.2)
  one := (Γ.one, Δ.one)
  inv := fun x => (Γ.inv x.1, Δ.inv x.2)
  nodup := nodup_pairList Δ.nodup Γ.nodup
  one_mem := mem_pairList.mpr ⟨Γ.one_mem, Δ.one_mem⟩
  mul_mem := fun x hx y hy => by
    rw [mem_pairList] at hx hy ⊢
    exact ⟨Γ.mul_mem _ hx.1 _ hy.1, Δ.mul_mem _ hx.2 _ hy.2⟩
  inv_mem := fun x hx => by
    rw [mem_pairList] at hx ⊢
    exact ⟨Γ.inv_mem _ hx.1, Δ.inv_mem _ hx.2⟩
  mul_assoc := fun x hx y hy z hz => by
    rw [mem_pairList] at hx hy hz
    simp only [Γ.mul_assoc _ hx.1 _ hy.1 _ hz.1, Δ.mul_assoc _ hx.2 _ hy.2 _ hz.2]
  one_mul := fun x hx => by
    rw [mem_pairList] at hx
    simp only [Γ.one_mul _ hx.1, Δ.one_mul _ hx.2]
  inv_mul := fun x hx => by
    rw [mem_pairList] at hx
    simp only [Γ.inv_mul _ hx.1, Δ.inv_mul _ hx.2]
  mul_inv := fun x hx => by
    rw [mem_pairList] at hx
    simp only [Γ.mul_inv _ hx.1, Δ.mul_inv _ hx.2]

theorem FinGroup.length_prod (Γ : FinGroup G) (Δ : FinGroup H) :
    (Γ.prod Δ).elems.length = Γ.elems.length * Δ.elems.length := by
  show (pairList Γ.elems Δ.elems).length = _
  unfold pairList
  induction Γ.elems with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

end Prod

/-! ## 4. Actions on a finite poset and on its order ideals -/

section Subsets
variable {β : Type} [BEq β] [LawfulBEq β]

/-- All sublists (= subsets, listed in the order of `P`). -/
def subs : List β → List (List β)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem mem_subs : ∀ {P A : List β}, A ∈ subs P ↔ A.Sublist P
  | [], A => by simp [subs]
  | a :: l, A => by
    simp only [subs, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨A', h, rfl⟩)
      · exact (mem_subs.mp h).cons a
      · exact (mem_subs.mp h).cons_cons a
    · intro h
      cases h with
      | cons _ h => exact Or.inl (mem_subs.mpr h)
      | cons_cons _ h => exact Or.inr ⟨_, mem_subs.mpr h, rfl⟩

theorem nodup_subs : ∀ {P : List β}, P.Nodup → (subs P).Nodup
  | [], _ => by simp [subs]
  | a :: l, h => by
    rw [List.nodup_cons] at h
    simp only [subs]
    rw [List.nodup_append]
    refine ⟨nodup_subs h.2, nodup_map_on (nodup_subs h.2) (fun _ _ _ _ e => (List.cons.inj e).2),
      ?_⟩
    intro A hA B hB hAB
    obtain ⟨B', _, rfl⟩ := List.mem_map.mp hB
    subst hAB
    exact h.1 ((mem_subs.mp hA).subset List.mem_cons_self)

/-- A sublist of a duplicate-free list is recovered from its members. -/
theorem filter_mem_of_sublist {A P : List β} (h : A.Sublist P) (hP : P.Nodup) :
    P.filter (fun x => A.contains x) = A := by
  induction h with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hP
    have ha : ¬ (l₁.contains a = true) := fun e => hP.1 (h.subset (List.contains_iff_mem.mp e))
    rw [List.filter_cons]; simp only [ha]; exact ih hP.2
  | @cons_cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hP
    have : (a :: l₁).contains a = true := by simp
    rw [List.filter_cons]; simp only [this, ite_true]
    conv => rhs; rw [← ih hP.2]
    congr 1
    apply List.filter_congr
    intro x hx
    have hxa : x ≠ a := fun e => hP.1 (e ▸ hx)
    simp [hxa]

theorem eq_of_mem_iff {A A' P : List β} (h : A.Sublist P) (h' : A'.Sublist P) (hP : P.Nodup)
    (he : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := by
  rw [← filter_mem_of_sublist h hP, ← filter_mem_of_sublist h' hP]
  apply List.filter_congr
  intro x _
  simp [he x]

/-- Order ideals (down-sets) of `(P, le)`: `y ≤ x ∈ A` with `y ∈ P` forces `y ∈ A`. -/
def IsIdeal (P : List β) (le : β → β → Bool) (A : List β) : Prop :=
  ∀ x ∈ A, ∀ y ∈ P, le y x = true → y ∈ A

def isIdeal (P : List β) (le : β → β → Bool) (A : List β) : Bool :=
  A.all fun x => P.all fun y => !le y x || A.contains y

theorem isIdeal_iff {P A : List β} {le : β → β → Bool} :
    isIdeal P le A = true ↔ IsIdeal P le A := by
  simp only [isIdeal, IsIdeal, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem]
  constructor
  · intro h x hx y hy hle
    rcases h x hx y hy with h | h
    · rw [hle] at h; exact absurd h (by decide)
    · exact h
  · intro h x hx y hy
    cases hle : le y x
    · exact Or.inl rfl
    · exact Or.inr (h x hx y hy hle)

/-- The order ideals of `(P, le)`, each listed as a sublist of `P`. -/
def ideals (P : List β) (le : β → β → Bool) : List (List β) := (subs P).filter (isIdeal P le)

theorem mem_ideals {P A : List β} {le : β → β → Bool} :
    A ∈ ideals P le ↔ A.Sublist P ∧ IsIdeal P le A := by
  simp [ideals, mem_subs, isIdeal_iff]

theorem nodup_ideals {P : List β} (hP : P.Nodup) (le : β → β → Bool) : (ideals P le).Nodup :=
  List.Pairwise.filter _ (nodup_subs hP)

end Subsets

/-- A finite group acting on a finite set `P` by automorphisms of a relation `le`. -/
structure PosetAction {G : Type} (Γ : FinGroup G) (β : Type) where
  P : List β
  le : β → β → Bool
  act : G → β → β
  nodup : P.Nodup
  maps : ∀ g ∈ Γ.elems, ∀ x ∈ P, act g x ∈ P
  act_one : ∀ x ∈ P, act Γ.one x = x
  act_mul : ∀ g ∈ Γ.elems, ∀ h ∈ Γ.elems, ∀ x ∈ P, act (Γ.mul g h) x = act g (act h x)
  le_act : ∀ g ∈ Γ.elems, ∀ x ∈ P, ∀ y ∈ P, le (act g x) (act g y) = le x y

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

theorem inv_act {g : G} (hg : g ∈ Γ.elems) {x : β} (hx : x ∈ X.P) :
    X.act (Γ.inv g) (X.act g x) = x := by
  rw [← X.act_mul _ (Γ.inv_mem _ hg) _ hg x hx, Γ.inv_mul _ hg, X.act_one x hx]

theorem act_inv {g : G} (hg : g ∈ Γ.elems) {x : β} (hx : x ∈ X.P) :
    X.act g (X.act (Γ.inv g) x) = x := by
  rw [← X.act_mul _ hg _ (Γ.inv_mem _ hg) x hx, Γ.mul_inv _ hg, X.act_one x hx]

theorem act_inj {g : G} (hg : g ∈ Γ.elems) {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P)
    (h : X.act g x = X.act g y) : x = y := by
  rw [← X.inv_act hg hx, ← X.inv_act hg hy, h]

/-- The induced action on subsets: `g·A = {g a : a ∈ A}`, listed as a sublist of `P`. -/
def actSet (g : G) (A : List β) : List β := X.P.filter fun x => A.any fun a => X.act g a == x

theorem mem_actSet {g : G} {A : List β} {x : β} :
    x ∈ X.actSet g A ↔ x ∈ X.P ∧ ∃ a ∈ A, X.act g a = x := by
  simp [actSet]

theorem actSet_sublist (g : G) (A : List β) : (X.actSet g A).Sublist X.P := List.filter_sublist

/-- **(a)** The action maps order ideals to order ideals ... -/
theorem actSet_isIdeal {g : G} (hg : g ∈ Γ.elems) {A : List β} (hA : A ⊆ X.P)
    (hI : IsIdeal X.P X.le A) : IsIdeal X.P X.le (X.actSet g A) := by
  intro x hx y hy hle
  obtain ⟨_, a, ha, rfl⟩ := X.mem_actSet.mp hx
  have hi := Γ.inv_mem _ hg
  have hy' : X.act (Γ.inv g) y ∈ X.P := X.maps _ hi y hy
  have : X.le (X.act (Γ.inv g) y) a = true := by
    rw [← X.le_act g hg _ hy' a (hA ha), X.act_inv hg hy]; exact hle
  exact X.mem_actSet.mpr ⟨hy, _, hI a ha _ hy' this, X.act_inv hg hy⟩

/-- **(a)** ... and preserves their size. -/
theorem length_actSet {g : G} (hg : g ∈ Γ.elems) {A : List β} (hA : A.Sublist X.P) :
    (X.actSet g A).length = A.length := by
  have hAn : A.Nodup := hA.nodup X.nodup
  have hsn : (X.actSet g A).Nodup := (X.actSet_sublist g A).nodup X.nodup
  have hinj : ∀ a ∈ A, ∀ b ∈ A, X.act g a = X.act g b → a = b :=
    fun a ha b hb => X.act_inj hg (hA.subset ha) (hA.subset hb)
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := X.act (Γ.inv g)) hsn ?_ ?_
    · intro x hx
      obtain ⟨_, a, ha, rfl⟩ := X.mem_actSet.mp hx
      rw [X.inv_act hg (hA.subset ha)]; exact ha
    · intro x hx y hy e
      exact X.act_inj (Γ.inv_mem _ hg) (X.mem_actSet.mp hx).1 (X.mem_actSet.mp hy).1 e
  · refine length_le_of_injOn (f := X.act g) hAn ?_ hinj
    intro a ha
    exact X.mem_actSet.mpr ⟨X.maps g hg a (hA.subset ha), a, ha, rfl⟩

/-- A cheaper test for `g·A = A` (used to evaluate `|Fix g|` on the examples). -/
def stableB (g : G) (A : List β) : Bool := A.all fun a => A.contains (X.act g a)

theorem actSet_eq_iff_stableB {g : G} (hg : g ∈ Γ.elems) {A : List β} (hA : A.Sublist X.P) :
    X.actSet g A = A ↔ X.stableB g A = true := by
  have hsub : X.actSet g A ⊆ A ↔ X.stableB g A = true := by
    simp only [stableB, List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro h a ha; exact h (X.mem_actSet.mpr ⟨X.maps g hg a (hA.subset ha), a, ha, rfl⟩)
    · intro h x hx
      obtain ⟨_, a, ha, rfl⟩ := X.mem_actSet.mp hx
      exact h a ha
  rw [← hsub]
  constructor
  · intro h; rw [h]; exact List.Subset.refl _
  · intro h
    have hn : (X.actSet g A).Nodup := (X.actSet_sublist g A).nodup X.nodup
    have h2 := subset_of_length_le hn h (by rw [X.length_actSet hg hA]; exact Nat.le_refl _)
    exact eq_of_mem_iff (X.actSet_sublist g A) hA X.nodup fun x => ⟨fun hx => h hx, fun hx => h2 hx⟩

/-- The action of `G` on the order ideals of `P`, as a `FinAction`. -/
def idealAction : FinAction Γ (List β) where
  xs := ideals X.P X.le
  act := X.actSet
  nodup := nodup_ideals X.nodup X.le
  stable := fun g hg A hA => by
    obtain ⟨hs, hI⟩ := mem_ideals.mp hA
    exact mem_ideals.mpr ⟨X.actSet_sublist g A, X.actSet_isIdeal hg hs.subset hI⟩
  act_one := fun A hA => by
    have hs := (mem_ideals.mp hA).1
    refine eq_of_mem_iff (X.actSet_sublist _ A) hs X.nodup fun x => ?_
    rw [X.mem_actSet]
    constructor
    · rintro ⟨hx, a, ha, rfl⟩; rw [X.act_one a (hs.subset ha)]; exact ha
    · intro hx; exact ⟨hs.subset hx, x, hx, X.act_one x (hs.subset hx)⟩
  act_mul := fun g hg h hh A hA => by
    have hs := (mem_ideals.mp hA).1
    refine eq_of_mem_iff (X.actSet_sublist _ A) (X.actSet_sublist _ _) X.nodup fun x => ?_
    simp only [X.mem_actSet]
    constructor
    · rintro ⟨hx, a, ha, rfl⟩
      refine ⟨hx, X.act h a, ⟨X.maps h hh a (hs.subset ha), a, ha, rfl⟩, ?_⟩
      rw [X.act_mul g hg h hh a (hs.subset ha)]
    · rintro ⟨hx, _, ⟨_, a, ha, rfl⟩, rfl⟩
      exact ⟨hx, a, ha, X.act_mul g hg h hh a (hs.subset ha)⟩

/-- **(c)** Burnside's lemma for the action on order ideals:
`|G| · #(orbits on J(P)) = Σ_g #(ideals fixed by g)`. -/
theorem burnside_ideals :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => fixCount X.actSet g (ideals X.P X.le)).sum :=
  burnside X.idealAction

/-- `|Fix g|` on `J(P)` via the cheaper test `stableB`. -/
theorem fixCount_ideals {g : G} (hg : g ∈ Γ.elems) :
    fixCount X.actSet g (ideals X.P X.le) = ((ideals X.P X.le).filter (X.stableB g)).length := by
  unfold fixCount
  congr 1
  apply List.filter_congr
  intro A hA
  have hs := (mem_ideals.mp hA).1
  rw [Bool.eq_iff_iff, beq_iff_eq, X.actSet_eq_iff_stableB hg hs]

/-- **(c)** Burnside on `J(P)`, with `|Fix g|` computed by `stableB`. -/
theorem burnside_ideals_stableB :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => ((ideals X.P X.le).filter (X.stableB g)).length).sum := by
  rw [X.burnside_ideals]; exact sum_map_congr fun g hg => X.fixCount_ideals hg

/-! ### (b) Fixed ideals and the orbit quotient of a single element -/

/-- `iter g k = g^k` on points. -/
def iter (g : G) : Nat → β → β
  | 0, x => x
  | k + 1, x => X.act g (iter g k x)

/-- `y` is in the `⟨g⟩`-orbit of `x`. -/
def OrbRel (g : G) (x y : β) : Prop := ∃ k, X.iter g k x = y

/-- The order of the quotient `P/⟨g⟩`: the orbit of `x` is below the orbit of `y`. -/
def QLe (g : G) (x y : β) : Prop := ∃ k l, X.le (X.iter g k x) (X.iter g l y) = true

variable {X} {g : G} (hg : g ∈ Γ.elems)
include hg

theorem iter_mem : ∀ (k : Nat) {x : β}, x ∈ X.P → X.iter g k x ∈ X.P
  | 0, _, hx => hx
  | k + 1, _, hx => X.maps g hg _ (iter_mem k hx)

omit hg in
theorem iter_add (m : Nat) : ∀ (n : Nat) (x : β), X.iter g (m + n) x = X.iter g m (X.iter g n x)
  | 0, _ => rfl
  | n + 1, x => by
    show X.act g (X.iter g (m + n) x) = X.iter g m (X.act g (X.iter g n x))
    rw [iter_add m n x]
    clear iter_add
    induction m with
    | zero => rfl
    | succ m ih => show X.act g (X.act g (X.iter g m (X.iter g n x))) = X.act g (X.iter g m _); rw [ih]

theorem le_iter (k : Nat) {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P) :
    X.le (X.iter g k x) (X.iter g k y) = X.le x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show X.le (X.act g _) (X.act g _) = _
    rw [X.le_act g hg _ (iter_mem hg k hx) _ (iter_mem hg k hy), ih]

theorem iter_inj (k : Nat) {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P)
    (h : X.iter g k x = X.iter g k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (X.act_inj hg (iter_mem hg k hx) (iter_mem hg k hy) h)

/-- Every point has finite `⟨g⟩`-orbit: `g^n x = x` for some `n ≥ 1` (pigeonhole). -/
theorem exists_period {x : β} (hx : x ∈ X.P) : ∃ n, 0 < n ∧ X.iter g n x = x := by
  refine Classical.byContradiction fun hno => ?_
  have hinj : ∀ a ∈ List.range (X.P.length + 1), ∀ b ∈ List.range (X.P.length + 1),
      X.iter g a x = X.iter g b x → a = b := by
    intro a _ b _ e
    refine Classical.byContradiction fun hab => ?_
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have e' : X.iter g a x = X.iter g a (X.iter g (b - a) x) := by
        rw [e, ← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
      exact hno ⟨b - a, by omega, (iter_inj hg a hx (iter_mem hg _ hx) e').symm⟩
    · have e' : X.iter g b x = X.iter g b (X.iter g (a - b) x) := by
        rw [← e, ← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
      exact hno ⟨a - b, by omega, (iter_inj hg b hx (iter_mem hg _ hx) e').symm⟩
  have := length_le_of_injOn (l₂ := X.P) List.nodup_range
    (fun a _ => iter_mem hg a hx) hinj
  simp at this; omega

theorem iter_mul_period {n : Nat} {x : β} (hn : X.iter g n x = x) :
    ∀ m, X.iter g (n * m) x = x
  | 0 => rfl
  | m + 1 => by rw [Nat.mul_succ, Nat.add_comm, iter_add, iter_mul_period hn m, hn]

/-- Moving inside an orbit: from `g^b y` one reaches any `g^c y` by a power of `g`. -/
theorem shift {y : β} (hy : y ∈ X.P) (b c : Nat) :
    ∃ m, X.iter g m (X.iter g b y) = X.iter g c y := by
  obtain ⟨n, hn, hper⟩ := exists_period hg hy
  refine ⟨c + (n - 1) * b, ?_⟩
  rw [← iter_add]
  have : c + (n - 1) * b + b = c + n * b := by
    have : n = (n - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [this, iter_add, iter_mul_period hg hper]

/-- **(b)** `A` is fixed by `g` iff it is `g`-saturated. -/
theorem actSet_eq_iff {A : List β} (hA : A.Sublist X.P) :
    X.actSet g A = A ↔ ∀ x ∈ X.P, (x ∈ A ↔ X.act g x ∈ A) := by
  constructor
  · intro h x hx
    constructor
    · intro ha
      rw [← h]; exact X.mem_actSet.mpr ⟨X.maps g hg x hx, x, ha, rfl⟩
    · intro ha
      rw [← h] at ha
      obtain ⟨_, a, ha', e⟩ := X.mem_actSet.mp ha
      rw [← X.act_inj hg (hA.subset ha') hx e]; exact ha'
  · intro h
    refine eq_of_mem_iff (X.actSet_sublist g A) hA X.nodup fun x => ?_
    rw [X.mem_actSet]
    constructor
    · rintro ⟨_, a, ha, rfl⟩; exact (h a (hA.subset ha)).mp ha
    · intro hx
      have hxP := hA.subset hx
      have hi := X.maps _ (Γ.inv_mem _ hg) x hxP
      refine ⟨hxP, X.act (Γ.inv g) x, (h _ hi).mpr ?_, X.act_inv hg hxP⟩
      rw [X.act_inv hg hxP]; exact hx

/-- **(b)** `g`-saturated = union of `⟨g⟩`-orbits. -/
theorem saturated_iff_orbits {A : List β} :
    (∀ x ∈ X.P, (x ∈ A ↔ X.act g x ∈ A)) ↔
      ∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A) := by
  constructor
  · rintro h x hx _ ⟨k, rfl⟩
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact ih.trans (h _ (iter_mem hg k hx))
  · intro h x hx
    exact h x hx _ ⟨1, rfl⟩

/-- **(b)** A union of `⟨g⟩`-orbits is an order ideal of `P` iff it is down-closed for
the quotient order of `P/⟨g⟩`. -/
theorem isIdeal_iff_quotient {A : List β} (hA : A ⊆ X.P)
    (hsat : ∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) :
    IsIdeal X.P X.le A ↔ ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A := by
  constructor
  · rintro hI x hx y hy ⟨k, l, hle⟩
    have h1 : X.iter g l y ∈ A := (hsat y (hA hy) _ ⟨l, rfl⟩).mp hy
    have h2 := hI _ h1 _ (iter_mem hg k hx) hle
    exact (hsat x hx _ ⟨k, rfl⟩).mpr h2
  · intro h x hx y hy hle
    exact h y hy x hx ⟨0, 0, hle⟩

/-- **(b)** The ideals fixed by `g` are exactly the unions of `⟨g⟩`-orbits that are
down-closed for the quotient order, i.e. the ideals of `P/⟨g⟩`. -/
theorem fixed_ideal_iff {A : List β} (hA : A.Sublist X.P) :
    (X.actSet g A = A ∧ IsIdeal X.P X.le A) ↔
      ((∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
        ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A) := by
  rw [actSet_eq_iff hg hA, saturated_iff_orbits hg]
  constructor
  · rintro ⟨hs, hI⟩; exact ⟨hs, (isIdeal_iff_quotient hg hA.subset hs).mp hI⟩
  · rintro ⟨hs, hq⟩; exact ⟨hs, (isIdeal_iff_quotient hg hA.subset hs).mpr hq⟩

/-! The quotient relation is an order on orbits (the paper's "Es un orden"),
assuming `le` is a partial order on `P`. -/

variable (hrefl : ∀ x ∈ X.P, X.le x x = true)
  (htrans : ∀ x ∈ X.P, ∀ y ∈ X.P, ∀ z ∈ X.P, X.le x y = true → X.le y z = true → X.le x z = true)
  (hanti : ∀ x ∈ X.P, ∀ y ∈ X.P, X.le x y = true → X.le y x = true → x = y)

omit hg in
include hrefl in
theorem qle_refl {x : β} (hx : x ∈ X.P) : X.QLe g x x := ⟨0, 0, hrefl x hx⟩

include htrans in
theorem qle_trans {x y z : β} (hx : x ∈ X.P) (hy : y ∈ X.P) (hz : z ∈ X.P)
    (h₁ : X.QLe g x y) (h₂ : X.QLe g y z) : X.QLe g x z := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  obtain ⟨m, hm⟩ := shift hg hy b c
  refine ⟨m + a, d, htrans _ (iter_mem hg _ hx) _ (iter_mem hg c hy) _ (iter_mem hg d hz) ?_ hcd⟩
  rw [iter_add, ← hm, le_iter hg m (iter_mem hg a hx) (iter_mem hg b hy)]
  exact hab

include hrefl htrans hanti in
/-- Antisymmetry: orbits below each other coincide. -/
theorem qle_antisymm {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P)
    (h₁ : X.QLe g x y) (h₂ : X.QLe g y x) : X.OrbRel g x y := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  -- bring the second inequality to start at `g^b y`
  obtain ⟨m, hm⟩ := shift hg hy c b
  have hcd' : X.le (X.iter g b y) (X.iter g (m + d) x) = true := by
    rw [← hm, iter_add, le_iter hg m (iter_mem hg c hy) (iter_mem hg d hx)]; exact hcd
  -- `p = g^a x ≤ g^b y ≤ g^j p`
  have hp : X.iter g a x ∈ X.P := iter_mem hg a hx
  obtain ⟨j, hj⟩ := shift hg hx a (m + d)
  have hpj : X.le (X.iter g a x) (X.iter g j (X.iter g a x)) = true := by
    rw [hj]; exact htrans _ hp _ (iter_mem hg b hy) _ (iter_mem hg _ hx) hab hcd'
  -- `g^j p ≤ g^(kj) p` for all `k ≥ 1`
  have chain : ∀ k, X.le (X.iter g j (X.iter g a x)) (X.iter g (j * (k + 1)) (X.iter g a x)) = true := by
    intro k
    induction k with
    | zero => rw [Nat.mul_one]; exact hrefl _ (iter_mem hg j hp)
    | succ k ih =>
      have step : X.le (X.iter g (j * (k + 1)) (X.iter g a x))
          (X.iter g (j * (k + 1 + 1)) (X.iter g a x)) = true := by
        have e1 : X.iter g (j * (k + 1 + 1)) (X.iter g a x) =
            X.iter g (j * (k + 1)) (X.iter g j (X.iter g a x)) := by
          rw [Nat.mul_succ j (k + 1), iter_add]
        rw [e1, le_iter hg _ hp (iter_mem hg j hp)]
        exact hpj
      exact htrans _ (iter_mem hg j hp) _ (iter_mem hg _ hp) _ (iter_mem hg _ hp) ih step
  obtain ⟨n, hn, hper⟩ := exists_period hg hp
  have hback := chain (n - 1)
  rw [show n - 1 + 1 = n by omega, Nat.mul_comm, iter_mul_period hg hper] at hback
  have hfix : X.iter g j (X.iter g a x) = X.iter g a x :=
    hanti _ (iter_mem hg j hp) _ hp hback hpj
  -- now `p ≤ g^b y ≤ p`, so `g^b y = g^a x`
  have hyb : X.le (X.iter g b y) (X.iter g a x) = true := by
    rw [← hfix, hj]; exact hcd'
  have heq : X.iter g a x = X.iter g b y := hanti _ hp _ (iter_mem hg b hy) hab hyb
  obtain ⟨k, hk⟩ := shift hg hy b 0
  exact ⟨k + a, by rw [iter_add, heq, hk]; rfl⟩

end PosetAction

/-! ## 4'. The quotient poset `P/⟨g⟩` and `|Fix g| = |J(P/⟨g⟩)|` (new in this file)

`P/⟨g⟩` is built as in the paper: its elements are the `⟨g⟩`-orbits of `P`, each
listed as the sublist `{y ∈ P : ∃ k, g^k x = y}` of `P` (`orbit`; `OrbRel` is an
equivalence on `P`, `orbRel_symm`, `orbRel_trans`), without repetitions
(`quot`), ordered by `O ≤ O' :⟺ ∃ p ∈ O, p' ∈ O', p ≤ p'` (`quotLe`); its
ideals are `ideals (X.quot g) (quotLe X.le)`. The bijection `Fix(g) ≅ J(P/⟨g⟩)`
is `toQuot` (a fixed ideal ↦ the orbits it contains) with inverse `ofQuot`
(a set of orbits ↦ their union). -/

section Complement
variable {β : Type} [BEq β] [LawfulBEq β]

/-- The complement `R ∖ A`, listed as a sublist of `R`. -/
def compl (R A : List β) : List β := R.filter fun x => !A.contains x

theorem mem_compl {R A : List β} {x : β} : x ∈ compl R A ↔ x ∈ R ∧ x ∉ A := by
  simp [compl]

/-- The complement of an ideal is an ideal of the opposite relation. -/
theorem compl_mem_ideals {R A : List β} {r : β → β → Bool} (hA : A ∈ ideals R r) :
    compl R A ∈ ideals R (fun a b => r b a) := by
  have hI := (mem_ideals.mp hA).2
  refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
  intro x hx y hy hle
  obtain ⟨hxR, hxA⟩ := mem_compl.mp hx
  exact mem_compl.mpr ⟨hy, fun hyA => hxA (hI y hyA x hxR hle)⟩

theorem compl_compl {R A : List β} (hR : R.Nodup) (hA : A.Sublist R) :
    compl R (compl R A) = A := by
  refine eq_of_mem_iff List.filter_sublist hA hR fun x => ?_
  rw [mem_compl, mem_compl]
  constructor
  · rintro ⟨hx, h⟩; exact Classical.byContradiction fun hn => h ⟨hx, hn⟩
  · intro hx; exact ⟨hA.subset hx, fun h => h.2 hx⟩

/-- `|J(R^op)| = |J(R)|`, via `A ↦ R ∖ A`. -/
theorem length_ideals_flip {R : List β} (hR : R.Nodup) (r : β → β → Bool) :
    (ideals R (fun a b => r b a)).length = (ideals R r).length := by
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := compl R) (nodup_ideals hR _)
      (fun A hA => compl_mem_ideals (r := fun a b => r b a) hA) fun A hA B hB e => ?_
    rw [← compl_compl hR (mem_ideals.mp hA).1, ← compl_compl hR (mem_ideals.mp hB).1, e]
  · refine length_le_of_injOn (f := compl R) (nodup_ideals hR _)
      (fun A hA => compl_mem_ideals hA) fun A hA B hB e => ?_
    rw [← compl_compl hR (mem_ideals.mp hA).1, ← compl_compl hR (mem_ideals.mp hB).1, e]

end Complement

/-- The order of a quotient: `O ≤ O'` iff some `p ∈ O` is `≤` some `p' ∈ O'`. -/
def quotLe {β : Type} (le : β → β → Bool) (O O' : List β) : Bool :=
  O.any fun p => O'.any fun p' => le p p'

theorem quotLe_iff {β : Type} {le : β → β → Bool} {O O' : List β} :
    quotLe le O O' = true ↔ ∃ p ∈ O, ∃ p' ∈ O', le p p' = true := by
  simp [quotLe]

/-- The quotient order of the opposite relation is the opposite of the quotient order. -/
theorem quotLe_flip {β : Type} (le : β → β → Bool) (O O' : List β) :
    quotLe (fun a b => le b a) O O' = quotLe le O' O := by
  apply Bool.eq_iff_iff.mpr
  rw [quotLe_iff, quotLe_iff]
  constructor <;> rintro ⟨p, hp, q, hq, h⟩ <;> exact ⟨q, hq, p, hp, h⟩

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

open Classical in
/-- The `⟨g⟩`-orbit of `x`: `{y ∈ P : ∃ k, g^k x = y}`, listed as a sublist of `P`. -/
noncomputable def orbit (g : G) (x : β) : List β := X.P.filter fun y => decide (X.OrbRel g x y)

/-- `P/⟨g⟩`: the set of `⟨g⟩`-orbits of `P`, without repetitions. -/
noncomputable def quot (g : G) : List (List β) := dedup (X.P.map (X.orbit g))

/-- `Fix(g)`: the ideals of `P` fixed by `g` (`fixCount` is its length). -/
def fixIdeals (g : G) : List (List β) := (ideals X.P X.le).filter fun A => X.actSet g A == A

/-- A fixed set ↦ the set of orbits it contains. -/
noncomputable def toQuot (g : G) (A : List β) : List (List β) :=
  (X.quot g).filter fun O => O.all fun x => A.contains x

/-- A set of orbits ↦ its union, listed as a sublist of `P`. -/
def ofQuot (Os : List (List β)) : List β := X.P.filter fun x => Os.any fun O => O.contains x

theorem mem_orbit {g : G} {x y : β} : y ∈ X.orbit g x ↔ y ∈ X.P ∧ X.OrbRel g x y := by
  simp [orbit]

theorem mem_quot {g : G} {O : List β} : O ∈ X.quot g ↔ ∃ x ∈ X.P, X.orbit g x = O := by
  rw [quot, mem_dedup, List.mem_map]

theorem nodup_quot (g : G) : (X.quot g).Nodup := nodup_dedup _

theorem mem_fixIdeals {g : G} {A : List β} :
    A ∈ X.fixIdeals g ↔ A ∈ ideals X.P X.le ∧ X.actSet g A = A := by
  simp [fixIdeals]

theorem mem_toQuot {g : G} {A O : List β} :
    O ∈ X.toQuot g A ↔ O ∈ X.quot g ∧ ∀ x ∈ O, x ∈ A := by
  simp [toQuot]

theorem mem_ofQuot {Os : List (List β)} {x : β} :
    x ∈ X.ofQuot Os ↔ x ∈ X.P ∧ ∃ O ∈ Os, x ∈ O := by
  simp [ofQuot]

variable {X} {g : G}

theorem self_mem_orbit {x : β} (hx : x ∈ X.P) : x ∈ X.orbit g x := X.mem_orbit.mpr ⟨hx, 0, rfl⟩

theorem orbit_mem_quot {x : β} (hx : x ∈ X.P) : X.orbit g x ∈ X.quot g :=
  X.mem_quot.mpr ⟨x, hx, rfl⟩

theorem quot_sub {O : List β} (hO : O ∈ X.quot g) : O ⊆ X.P := by
  obtain ⟨x, _, rfl⟩ := X.mem_quot.mp hO
  intro y hy; exact (X.mem_orbit.mp hy).1

theorem orbRel_trans {x y z : β} (h₁ : X.OrbRel g x y) (h₂ : X.OrbRel g y z) : X.OrbRel g x z := by
  obtain ⟨k, rfl⟩ := h₁; obtain ⟨l, rfl⟩ := h₂
  exact ⟨l + k, iter_add l k x⟩

variable (hg : g ∈ Γ.elems)
include hg

/-- On a finite set the forward orbit relation is symmetric (an equivalence). -/
theorem orbRel_symm {x y : β} (hx : x ∈ X.P) (h : X.OrbRel g x y) : X.OrbRel g y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := shift hg hx k 0
  exact ⟨m, hm⟩

theorem orbit_eq {x y : β} (hx : x ∈ X.P) (h : X.OrbRel g x y) : X.orbit g x = X.orbit g y := by
  apply List.filter_congr
  intro z _
  rw [decide_eq_decide]
  exact ⟨fun hz => orbRel_trans (orbRel_symm hg hx h) hz, fun hz => orbRel_trans h hz⟩

/-- Every orbit is the orbit of each of its points. -/
theorem eq_orbit_of_mem {O : List β} (hO : O ∈ X.quot g) {y : β} (hy : y ∈ O) :
    O = X.orbit g y := by
  obtain ⟨x, hx, rfl⟩ := X.mem_quot.mp hO
  exact orbit_eq hg hx (X.mem_orbit.mp hy).2

/-- A point is in the union of a set of orbits iff its orbit belongs to the set. -/
theorem mem_ofQuot_iff {Os : List (List β)} (hOs : Os ⊆ X.quot g) {x : β} (hx : x ∈ X.P) :
    x ∈ X.ofQuot Os ↔ X.orbit g x ∈ Os := by
  rw [X.mem_ofQuot]
  constructor
  · rintro ⟨_, O, hO, hxO⟩; rw [← eq_orbit_of_mem hg (hOs hO) hxO]; exact hO
  · intro h; exact ⟨hx, _, h, self_mem_orbit hx⟩

/-- `Fix(g)` = the sublists of `P` that are unions of orbits and down-closed for the
quotient order (`fixed_ideal_iff`). -/
theorem mem_fixIdeals_iff {A : List β} :
    A ∈ X.fixIdeals g ↔ A.Sublist X.P ∧ (∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
      ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A := by
  rw [X.mem_fixIdeals, mem_ideals]
  constructor
  · rintro ⟨⟨hs, hI⟩, hf⟩; exact ⟨hs, (fixed_ideal_iff hg hs).mp ⟨hf, hI⟩⟩
  · rintro ⟨hs, h⟩
    obtain ⟨hf, hI⟩ := (fixed_ideal_iff hg hs).mpr h
    exact ⟨⟨hs, hI⟩, hf⟩

/-- `toQuot` maps `Fix(g)` into `J(P/⟨g⟩)`. -/
theorem toQuot_mem {A : List β} (hA : A ∈ X.fixIdeals g) :
    X.toQuot g A ∈ ideals (X.quot g) (quotLe X.le) := by
  obtain ⟨_, hsat, -⟩ := (mem_fixIdeals_iff hg).mp hA
  have hI := (mem_ideals.mp (X.mem_fixIdeals.mp hA).1).2
  refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
  intro O' hO' O hO hle
  have hO'A := (X.mem_toQuot.mp hO').2
  obtain ⟨p, hp, p', hp', hpp⟩ := quotLe_iff.mp hle
  have hpP := quot_sub hO hp
  have hpA : p ∈ A := hI p' (hO'A p' hp') p hpP hpp
  refine X.mem_toQuot.mpr ⟨hO, fun q hq => ?_⟩
  rw [eq_orbit_of_mem hg hO hp] at hq
  exact (hsat p hpP q (X.mem_orbit.mp hq).2).mp hpA

/-- `ofQuot` maps `J(P/⟨g⟩)` into `Fix(g)`. -/
theorem ofQuot_mem {Os : List (List β)} (hOs : Os ∈ ideals (X.quot g) (quotLe X.le)) :
    X.ofQuot Os ∈ X.fixIdeals g := by
  obtain ⟨hs, hI⟩ := mem_ideals.mp hOs
  have hsub := hs.subset
  refine (mem_fixIdeals_iff hg).mpr ⟨List.filter_sublist, ?_, ?_⟩
  · intro x hx y hxy
    have hy : y ∈ X.P := by obtain ⟨k, rfl⟩ := hxy; exact iter_mem hg k hx
    rw [mem_ofQuot_iff hg hsub hx, mem_ofQuot_iff hg hsub hy, orbit_eq hg hx hxy]
  · intro x hx y hy hq
    have hyP := (X.mem_ofQuot.mp hy).1
    rw [mem_ofQuot_iff hg hsub hyP] at hy
    rw [mem_ofQuot_iff hg hsub hx]
    obtain ⟨k, l, hkl⟩ := hq
    refine hI _ hy _ (orbit_mem_quot hx) (quotLe_iff.mpr ⟨_, ?_, _, ?_, hkl⟩)
    · exact X.mem_orbit.mpr ⟨iter_mem hg k hx, k, rfl⟩
    · exact X.mem_orbit.mpr ⟨iter_mem hg l hyP, l, rfl⟩

/-- `ofQuot ∘ toQuot = id` on `Fix(g)`: a fixed ideal is the union of the orbits it
contains. -/
theorem ofQuot_toQuot {A : List β} (hA : A ∈ X.fixIdeals g) : X.ofQuot (X.toQuot g A) = A := by
  obtain ⟨hs, hsat, -⟩ := (mem_fixIdeals_iff hg).mp hA
  have hsub : X.toQuot g A ⊆ X.quot g := fun O hO => (X.mem_toQuot.mp hO).1
  refine eq_of_mem_iff List.filter_sublist hs X.nodup fun x => ?_
  constructor
  · intro hx
    have hxP := (X.mem_ofQuot.mp hx).1
    rw [mem_ofQuot_iff hg hsub hxP] at hx
    exact (X.mem_toQuot.mp hx).2 x (self_mem_orbit hxP)
  · intro hx
    have hxP := hs.subset hx
    rw [mem_ofQuot_iff hg hsub hxP]
    exact X.mem_toQuot.mpr
      ⟨orbit_mem_quot hxP, fun y hy => (hsat x hxP y (X.mem_orbit.mp hy).2).mp hx⟩

/-- `toQuot ∘ ofQuot = id` on `J(P/⟨g⟩)`: the orbits contained in a union of orbits
are those of the union. -/
theorem toQuot_ofQuot {Os : List (List β)} (hOs : Os ∈ ideals (X.quot g) (quotLe X.le)) :
    X.toQuot g (X.ofQuot Os) = Os := by
  have hs := (mem_ideals.mp hOs).1
  refine eq_of_mem_iff List.filter_sublist hs (X.nodup_quot g) fun O => ?_
  rw [X.mem_toQuot]
  constructor
  · rintro ⟨hO, h⟩
    obtain ⟨x, hx, rfl⟩ := X.mem_quot.mp hO
    exact (mem_ofQuot_iff hg hs.subset hx).mp (h x (self_mem_orbit hx))
  · intro hO
    exact ⟨hs.subset hO, fun y hy => X.mem_ofQuot.mpr ⟨quot_sub (hs.subset hO) hy, O, hO, hy⟩⟩

/-- **`Fix(g) ≅ J(P/⟨g⟩)`**, the explicit bijection: `toQuot` and `ofQuot` map each
set into the other and are mutually inverse. -/
theorem fix_quot_bijection :
    (∀ A ∈ X.fixIdeals g, X.toQuot g A ∈ ideals (X.quot g) (quotLe X.le)) ∧
    (∀ Os ∈ ideals (X.quot g) (quotLe X.le), X.ofQuot Os ∈ X.fixIdeals g) ∧
    (∀ A ∈ X.fixIdeals g, X.ofQuot (X.toQuot g A) = A) ∧
    (∀ Os ∈ ideals (X.quot g) (quotLe X.le), X.toQuot g (X.ofQuot Os) = Os) :=
  ⟨fun _ h => toQuot_mem hg h, fun _ h => ofQuot_mem hg h,
   fun _ h => ofQuot_toQuot hg h, fun _ h => toQuot_ofQuot hg h⟩

/-- **`|Fix(g)| = |J(P/⟨g⟩)|`** for every `g ∈ G`. -/
theorem fixCount_eq_quot :
    fixCount X.actSet g (ideals X.P X.le) = (ideals (X.quot g) (quotLe X.le)).length := by
  show (X.fixIdeals g).length = _
  have hn : (X.fixIdeals g).Nodup := (nodup_ideals X.nodup X.le).filter _
  have hn' := nodup_ideals (X.nodup_quot g) (quotLe X.le)
  apply Nat.le_antisymm
  · refine length_le_of_injOn hn (fun A hA => toQuot_mem hg hA) fun A hA B hB e => ?_
    rw [← ofQuot_toQuot hg hA, ← ofQuot_toQuot hg hB, e]
  · refine length_le_of_injOn hn' (fun Os h => ofQuot_mem hg h) fun A hA B hB e => ?_
    rw [← toQuot_ofQuot hg hA, ← toQuot_ofQuot hg hB, e]

end PosetAction

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

/-- **Burnside with quotients**: `|G| · #(orbits on J(P)) = Σ_g |J(P/⟨g⟩)|`. -/
theorem burnside_quot :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum := by
  rw [X.burnside_ideals]; exact sum_map_congr fun _ hg => fixCount_eq_quot hg

/-- **Burnside with quotients**, division form:
`#(orbits on J(P)) = (1/|G|) Σ_g |J(P/⟨g⟩)|`. -/
theorem orbitCount_eq_div :
    orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum / Γ.elems.length := by
  rw [← X.burnside_quot]
  exact (Nat.mul_div_cancel_left _ (List.length_pos_of_mem Γ.one_mem)).symm

end PosetAction
end ShuffleBurnside2

/-! ## New part: the dendroidal side of `prop:burnside` -/

namespace ShuffleBurnsideDendroidal

open ShuffleDendroidal ShuffleDendroidal.KLattice ShuffleDendroidal.Dendro
open ShuffleBurnside2 (FinGroup FinAction PosetAction app invP mulP autGroup mem_autGroup
  app_mem app_inj app_invP_app invP_app app_self app_mulP app_map map_perm pairList
  mem_pairList nodup_pairList ideals mem_ideals nodup_ideals quotLe orbitReps orbitCount
  fixCount inOrb inOrb_iff orbitReps_spec length_le_of_injOn eq_of_mem_iff)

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
  · refine nodup_map_on ((nodup_ideals X.nodup X.le).filter _) fun A hA B hB e => ?_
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
  rw [h5, ← ShuffleBurnside2.FinGroup.length_prod]; rfl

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
  rw [h5, ← ShuffleBurnside2.FinGroup.length_prod]; rfl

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
