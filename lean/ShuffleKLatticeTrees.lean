/-!
# The exchange order on k-fold shuffles of stump-free trees is a lattice
(Lean 4 core, no Mathlib)

Companion to `latex/extensiones/borradores/klattice.tex` and
`klattice_lean.tex`. Standalone: Part 1 (the abstract `GreedySystem` and its
theorems) and the type definitions `PT`, `Sh`, `Letter`, `PT.size`,
`PT.sizeL`, `prodLists` (and, in the faithfulness section, `State`, `PT.sub`,
`PT.isLeaf`, `push`, `cur`, `gen`, `fuelOf`, `init`, `allSh`, `kidAt`,
`headTree`, `arityOf`, `rootEx`, `up`, `upL`) are copied literally from
`ShuffleKLattice.lean`.

**Main theorem.** `exchange_isLattice ts hsf a b`: for every list `ts` of
stump-free trees (`hsf : ∀ t ∈ ts, t.SF`) and all k-fold shuffles `a b` of
`ts`, `a` and `b` have a join and a meet for `exLe ts`, the reflexive-transitive
closure of the ascending exchanges. It is obtained by instantiating Part 1
(`system ts : GreedySystem (ShOf ts) Tri`), every hypothesis of which is proved
here for actual shuffles; no step uses `native_decide` or examples. Also:
`exLe_iff_inv_subset` / `exLe_iff_invW_subset` (Thm. kreticulo (i), Cor.
kmultinomial), `lazy_isLUB` (Thm. kreticulo (ii)), `lazy_inv_self`
(`G(Inv R) = R`), `inv_injective`, `word_injective`.

**The model.** Everything is stated *relative to the current subtrees*: a
list `ts : List PT` plays the role of `(S_1[e_1], …, S_k[e_k])` at a state `e`
(`tr ts i`, with `η` out of range), and crossing the root of `ts[i]` through its
input `a` gives `descend ts i a`. At the top level (`e` = the root edges) the
current subtrees are the trees themselves and relative paths are absolute.

* `IsSh ts R` (k-fold shuffles): `R = η` if all trees are `η`; otherwise
  `R = node i cs` with `tr ts i = node ds`, `|cs| = |ds|` and `cs[a]` a shuffle
  of `descend ts i a`. This is the root decomposition used in the paper
  (proof of Prop. reck): the root of a shuffle is a copy of the root `r_i` of
  some non-trivial `S_i`, and above its input `a` sits a shuffle of
  `S^(i,a)`. `mem_allSh_iff` proves that `IsSh ts R ↔ R ∈ allSh ts`, the
  executable generator of `ShuffleKLattice.lean` (Part 2), written with
  absolute states. The bijection between these terms and the paper's trees
  with k-tuple edges (Def. of k-fold shuffle) is the same one as there:
  `node i cs` is the vertex `(e_1, …, v_i, …, e_k)` with `v_i` the root of
  `S_i[e_i]`, the state `e` being recorded by the path from the root.
* `Step R R'` (ascending exchange, Def. kintercambio): `root` is the exchange
  at the root, `lowerSh i j m n G → upperSh i j m n G` with `i < j`, `m ≥ 1`:
  a copy of `v ∈ S_i` with inputs `a < m`, each carrying a copy of the same
  `w ∈ S_j` with inputs `b < n` and `G a b` above, becomes a copy of `w`
  carrying copies of `v`, with `G a b` above the input `(a, b)`; `cong` performs
  an exchange inside the shuffle above one input (exchange at a non-root
  vertex). `isSh_step`: exchanges map shuffles to shuffles. `step_iff_up`:
  on shuffles, `Step R R'` iff `R' ∈ up R`, the executable exchange function
  of `ShuffleKLattice.lean`. The order is
  `exLe ts := Le (fun x y : ShOf ts => Step x.1 y.1)` on
  `ShOf ts = {R // IsSh ts R}`.
* `Inv ts R` (branch inversions): a triple `(λ, u, u')` is a branch `λ` (one
  leaf path per tree, as a function `Nat → List Nat`) and two letters
  `(tree, vertex path)`. `Inv` is defined recursively (`Root`: the inversions
  `(λ, u, v_i)` created by the root; `lift`: those above an input, with paths
  prefixed). `inv_iff_invW` proves it equals `InvW`, the paper's definition:
  `λ` a branch, `t(u) < t(u')` and `u'` before `u` in the word `W_λ(R)`.
* `greedyF` is the lazy shuffle `G(X)` of Def. kperezoso for
  `X = ⋃_{R ∈ L} Inv(R)`: `Blocked ts L i` iff some `(λ, v_i, u') ∈ X`;
  `choice` picks the least non-trivial non-blocked index.

**Proof outline** (see `klattice_lean.tex` for where it departs from the paper).
`step_inv` (Prop. korden (i)); `greedyF_isSh`, `greedyF_cover` (Lemma
kperezoso (i)); `inv_decomp`, `inv_of_restr`, `restr_of_inv` (restriction of
a shuffle to the state above an input, `restr`); `blocked_restr` (Step 1 of
Lemma kclave, by induction along the shuffle instead of Prop. kfamilias (i));
`descent` (Lemma kclave, by induction on the fuel/size); `exists_enum`
(finiteness); potential `rankSh R` = number of shuffles whose `Inv` is
contained in `Inv R`.
-/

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

end KLattice
