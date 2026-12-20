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
