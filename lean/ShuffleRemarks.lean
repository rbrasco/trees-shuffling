/-!
# Paper-only remarks of `extensiones.tex`, formalised (Lean 4 core, no Mathlib)

Standalone, no imports. Two independent parts:

**Part I (namespace `KLattice`).** Lines up to "Part 5" are copied literally
from `ShuffleKOrder.lean` (which itself copies `ShuffleKLatticeTrees.lean`):
the model `PT`, `Sh`, `IsSh`, `Step`, `exLe`, `Inv`, `word`, `InvW`,
`ChainShuffle`, `Consistent`, `rmax`, and the theorems used below
(`mem_allSh_iff`, `exLe_iff_inv_subset`, `inv_iff_invW`, `le_rmax`,
`consistent_iff_word`). Part 5 is new and certifies the two negative remarks of
sec. kgraduado on their explicit examples, by kernel computation
(`decide`/`rfl`, no `native_decide`):

* Obs. kproducto, `(C_2, L_1, L_1)`, `R = a(bc|cb)`, `R' = ba(c|c)`:
  `kproducto_product_join` (in `M_λ × M_μ`, inclusion of word inversions, the
  join of the images is `(bac, cba)`), `kproducto_not_image` (no `Sh` term has
  these branch words; the family is not consistent), `kproducto_join` (in
  `Sh(S)`, `cba = R_max` is the only upper bound of `R, R'`, hence `R ∨ R'`;
  its words `(cba, cba)` are strictly above `(bac, cba)`). So the image of
  `Sh(S)` in `∏_λ M_λ` is not a sublattice.
* Obs. kpares, `(L_1, L_1, C_2)`, `R = c(ab|ba)`: `kpares` (two branches that
  agree on `S_1, S_2` order `a, b` differently, so no `Sh` term `Q` has the
  restricted words `W_λ(R)|_{S_1,S_2}` as its words on the restricted branches:
  the restriction to a pair of trees is not a 2-fold shuffle).

**Part II (namespace `ShuffleGrowth`).** Sections A–F are copied literally from
`ShuffleGrowth.lean` (word model `e cs m n`, `e_upper`, `e_superadd`,
`growth_lower_pow`); `e_pos` is copied from `ShuffleLimits.lean`. Section G is
new: the error term of Thm. gamma (iii), `e(S,L_n) = n_S^{n_S n - O(√n log n)}`,
in integer form. With `m = n_S`, `D = Δ_S` (grading `h i = Δ_S - depth(i)`,
identification `e (chainCs S) n_S n = e(S, L_n)` in `ShuffleChains2.lean`):

* `e_blocks`: `m^(mn) ≤ m^(m(2D+1)k) (mk+1)^((m-1)⌊n/k⌋) e(n)` for `k ≥ 1`, `n ≥ D`;
* `e_sqrt` (`k = ⌊√n⌋`, core `Nat.sqrt`):
  `m^(mn) ≤ m^(m(2D+1)⌊√n⌋) (mn+1)^((m-1)(⌊√n⌋+2)) e(n)` for `n ≥ max(1, D)`;
* `clog_spec`: `clog b x = ⌈log_b x⌉`;
* **`gamma_error`**: `m^(mn - errE m D n) ≤ e(n) ≤ m^(mn)` for `m ≥ 2`,
  `n ≥ max(1, D)`, with `errE m D n = m (⌊√n⌋+2) (2D+1+⌈log_m(mn+1)⌉)`
  (`e_lower_errE`: `m^(mn) ≤ m^(errE) e(n)`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in the two `example`s at the very end (they evaluate
`Nat.sqrt`, which the kernel does not reduce well).
-/

/-!
# The exchange order on k-fold shuffles: covers, bounds, reversal, word families
(Lean 4 core, no Mathlib)

Standalone. Everything up to "Part 3" is copied literally from
`ShuffleKLatticeTrees.lean` (definitions and proofs: `IsSh`, `Step`, `exLe`,
`Inv`, `word`, `InvW`, `system`, `exLe_iff_inv_subset`, `inv_injective`,
`word_injective`, `lazy_isLUB`, `exchange_isLattice`, …). Part 3 is new and
formalises, for every list `ts` of stump-free trees (`hsf : ∀ t ∈ ts, t.SF`),
the parts of `latex/extensiones/extensiones.tex`, sec. kgraduado, that were not
in `ShuffleKLatticeTrees.lean`:

* Prop. korden (ii): `step_isCover` (every ascending exchange is a cover), via
  `step_unique` (two exchanges from the same shuffle with nested `Inv` agree).
* Prop. korden (iii) and Cor. kqprop (iii): `rmin`/`rmax` (cross the first/last
  non-trivial tree at every state), `rmin_le`, `le_rmax`, `inv_empty_iff`
  (`R_min` is the only shuffle with `Inv = ∅`), `inv_rmax_iff` (`Inv(R_max) = 𝒢`),
  `inv_full_iff`, `lazy_nil_eq_rmin`, `rmax_eq_rev_rmin`.
* Prop. korden (iv): `revSh`, `revOf`, `exLe_rev_iff`, `reverse_antiIso`.
* Thm. kreticulo (iii), meet by reversal: `meetRev`, `meetRev_isGLB`.
* Prop. kfamilias: `word_agree` ((i)), `word_chainShuffle`, `word_consistent`,
  `exists_of_consistent`, `consistent_iff_word`, `existsUnique_of_consistent` ((ii)).

No `sorry`, no `native_decide`; the examples at the end are checked by `rfl`.
-/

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

/-! ### The minimum `R_min` and the maximum `R_max` (Prop. korden (iii)) -/

def PT.isNode : PT → Bool
  | .leaf => false
  | .node _ => true

theorem isNode_false {t : PT} (h : t.isNode = false) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node _ => cases h

theorem isNode_true {t : PT} (h : t ≠ .leaf) : t.isNode = true := by
  cases t with
  | leaf => exact absurd rfl h
  | node _ => rfl

theorem tr_of_ge {ts : List PT} {l : Nat} (h : ts.length ≤ l) : tr ts l = .leaf := by
  simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- The first non-trivial current tree. -/
def firstNT (ts : List PT) : Option Nat := firstFrom (fun i => (tr ts i).isNode) 0 ts.length

/-- Last `i < n` with `p i`. -/
def lastBelow (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if p n then some n else lastBelow p n

/-- The last non-trivial current tree. -/
def lastNT (ts : List PT) : Option Nat := lastBelow (fun i => (tr ts i).isNode) ts.length

theorem lastBelow_some (p : Nat → Bool) : ∀ n l, lastBelow p n = some l →
    l < n ∧ p l = true ∧ ∀ i, l < i → i < n → p i = false := by
  intro n
  induction n with
  | zero => intro l h; cases h
  | succ n ih =>
    intro l h
    simp only [lastBelow] at h
    by_cases hn : p n = true
    · simp only [hn, ite_true] at h; cases h
      exact ⟨by omega, hn, fun i h1 h2 => absurd h2 (by omega)⟩
    · simp only [hn] at h
      obtain ⟨h1, h2, h3⟩ := ih l h
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      by_cases e : i = n
      · subst e; simpa using hn
      · exact h3 i hi1 (by omega)

theorem lastBelow_none (p : Nat → Bool) : ∀ n, lastBelow p n = none → ∀ i, i < n → p i = false := by
  intro n
  induction n with
  | zero => intro _ i h; omega
  | succ n ih =>
    intro h i hi
    simp only [lastBelow] at h
    by_cases hn : p n = true
    · simp only [hn, ite_true] at h; cases h
    · simp only [hn] at h
      by_cases e : i = n
      · subst e; simpa using hn
      · exact ih h i (by omega)

theorem firstNT_some {ts : List PT} {l : Nat} (h : firstNT ts = some l) :
    tr ts l ≠ .leaf ∧ ∀ i, i < l → tr ts i = .leaf := by
  obtain ⟨_, _, h3, h4⟩ := firstFrom_some _ _ _ _ h
  refine ⟨fun e => (by rw [e] at h3; cases h3), fun i hi => isNode_false (h4 i (Nat.zero_le _) hi)⟩

theorem all_leaf_of_isNode {ts : List PT} (h : ∀ i, i < ts.length → (tr ts i).isNode = false) :
    ∀ l, tr ts l = .leaf := by
  intro l
  by_cases hl : l < ts.length
  · exact isNode_false (h l hl)
  · exact tr_of_ge (by omega)

theorem firstNT_none {ts : List PT} (h : firstNT ts = none) : ∀ l, tr ts l = .leaf :=
  all_leaf_of_isNode fun i hi => firstFrom_none _ _ _ h i (Nat.zero_le _) (by omega)

theorem lastNT_some {ts : List PT} {l : Nat} (h : lastNT ts = some l) :
    tr ts l ≠ .leaf ∧ ∀ i, l < i → tr ts i = .leaf := by
  obtain ⟨_, h2, h3⟩ := lastBelow_some _ _ _ h
  refine ⟨fun e => (by rw [e] at h2; cases h2), fun i hi => ?_⟩
  by_cases hi' : i < ts.length
  · exact isNode_false (h3 i hi hi')
  · exact tr_of_ge (by omega)

theorem lastNT_none {ts : List PT} (h : lastNT ts = none) : ∀ l, tr ts l = .leaf :=
  all_leaf_of_isNode fun i hi => lastBelow_none _ _ h i hi

/-- The shuffle that, at every state, crosses the index chosen by `sel`. -/
def byChoice (sel : List PT → Option Nat) : Nat → List PT → Sh
  | 0, _ => .leaf
  | f + 1, ts =>
    match sel ts with
    | none => .leaf
    | some l => .node l ((List.range (tr ts l).arity).map fun b => byChoice sel f (descend ts l b))

theorem byChoice_some {sel : List PT → Option Nat} {f : Nat} {ts : List PT} {l : Nat}
    (h : sel ts = some l) : byChoice sel (f + 1) ts =
      .node l ((List.range (tr ts l).arity).map fun b => byChoice sel f (descend ts l b)) := by
  simp only [byChoice, h]

theorem byChoice_none {sel : List PT → Option Nat} {f : Nat} {ts : List PT}
    (h : sel ts = none) : byChoice sel (f + 1) ts = .leaf := by
  simp only [byChoice, h]

theorem byChoice_isSh {sel : List PT → Option Nat}
    (hnone : ∀ ts, sel ts = none → ∀ l, tr ts l = .leaf)
    (hsome : ∀ ts l, sel ts = some l → tr ts l ≠ .leaf) :
    ∀ f ts, PT.sizeL ts < f → IsSh ts (byChoice sel f ts) := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf
    cases hc : sel ts with
    | none => rw [byChoice_none hc]; exact .leaf (hnone ts hc)
    | some l =>
      rw [byChoice_some hc]
      have hn := hsome ts l hc
      cases hl : tr ts l with
      | leaf => exact absurd hl hn
      | node dl =>
        refine .node hl (by simp [PT.arity]) ?_
        intro b c hbc
        obtain ⟨hb, rfl⟩ := getElem?_range_map hbc
        exact ih _ (by have := sizeL_descend (a := b) hl; omega)

/-- `R_min`: at every state, cross the first non-trivial tree
(Cor. kqprop (iii)). -/
def rmin (ts : List PT) : Sh := byChoice firstNT (PT.sizeL ts + 1) ts

/-- `R_max`: at every state, cross the last non-trivial tree. -/
def rmax (ts : List PT) : Sh := byChoice lastNT (PT.sizeL ts + 1) ts

theorem rmin_isSh (ts : List PT) : IsSh ts (rmin ts) :=
  byChoice_isSh (fun _ h => firstNT_none h) (fun _ _ h => (firstNT_some h).1) _ ts
    (Nat.lt_succ_self _)

theorem rmax_isSh (ts : List PT) : IsSh ts (rmax ts) :=
  byChoice_isSh (fun _ h => lastNT_none h) (fun _ _ h => (lastNT_some h).1) _ ts
    (Nat.lt_succ_self _)

/-- A letter on a branch belongs to a non-trivial current tree. -/
theorem inChain_ne_leaf {ts : List PT} {lam : Br} {u : Letter} (hb : IsBranch ts lam)
    (hu : InChain lam u) : tr ts u.1 ≠ .leaf := by
  intro e
  obtain ⟨r, hr, he⟩ := hu
  have := hb u.1
  rw [e] at this
  rw [this.leaf_inv] at he
  exact hr (List.append_eq_nil_iff.mp he.symm).2

/-- `R_min` has no branch inversions. -/
theorem not_inv_rmin : ∀ f ts g, ¬ Inv ts (byChoice firstNT f ts) g := by
  intro f
  induction f with
  | zero => intro ts g h; exact not_inv_leaf h
  | succ f ih =>
    intro ts g h
    cases hc : firstNT ts with
    | none => rw [byChoice_none hc] at h; exact not_inv_leaf h
    | some l =>
      rw [byChoice_some hc] at h
      rcases inv_node_iff.mp h with hr | ⟨a, c, g', hc', rfl, hg'⟩
      · obtain ⟨_, hbr, hlt, hu⟩ := hr
        exact inChain_ne_leaf hbr hu ((firstNT_some hc).2 _ hlt)
      · obtain ⟨_, rfl⟩ := getElem?_range_map hc'
        exact ih _ _ hg'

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

/-- Every candidate inversion is an inversion of `R_max`. -/
theorem gall_inv_rmax : ∀ f ts, PT.sizeL ts < f → ∀ g, Gall ts g →
    Inv ts (byChoice lastNT f ts) g := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf ⟨lam, u, u'⟩ ⟨hb, hlt, hu, hu'⟩
    simp only at hb hlt hu hu'
    have hnt := inChain_ne_leaf hb hu'
    cases hc : lastNT ts with
    | none => exact absurd (lastNT_none hc _) hnt
    | some L =>
      rw [byChoice_some hc]
      obtain ⟨hL, hLmax⟩ := lastNT_some hc
      have hu'L : u'.1 ≤ L := by
        apply Classical.byContradiction
        intro hgt
        exact hnt (hLmax _ (by omega))
      cases hl : tr ts L with
      | leaf => exact absurd hl hL
      | node dl =>
        by_cases hroot : u' = (L, [])
        · exact .root ⟨hroot, hb, by rw [hroot] at hlt; exact hlt, hu⟩
        · obtain ⟨a, p, hp, ha, hbr⟩ := branch_descend hb hl
          obtain ⟨u0', he', hu0'⟩ := inChain_unlift hu' hp hroot
          have hne : u ≠ (L, []) := by
            intro e; rw [e] at hlt; simp only at hlt; omega
          obtain ⟨u0, he, hu0⟩ := inChain_unlift hu hp hne
          have hg : liftT L a (upd lam L p, u0, u0') = (lam, u, u') := by
            simp only [liftT, upd_same, upd_upd, he, he', upd_eq_self hp]
          rw [← hg]
          refine .lift (getElem?_range_map_of _ ha) ?_
          apply ih _ (by have := sizeL_descend (a := a) hl; omega)
          refine ⟨hbr, ?_, hu0, hu0'⟩
          rw [← he, ← he', liftL_fst, liftL_fst] at hlt
          exact hlt

section minmax
variable (ts : List PT)

/-- `Inv(R_max) = 𝒢`. -/
theorem inv_rmax_iff (g : Tri) : Inv ts (rmax ts) g ↔ Gall ts g :=
  ⟨inv_gall (rmax_isSh ts) g, gall_inv_rmax _ ts (Nat.lt_succ_self _) g⟩

theorem not_inv_rmin' (g : Tri) : ¬ Inv ts (rmin ts) g := not_inv_rmin _ ts g

/-- Prop. korden (iii): `R_min` is the minimum of the exchange order. -/
theorem rmin_le (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) : exLe ts ⟨rmin ts, rmin_isSh ts⟩ R :=
  (exLe_iff_inv_subset ts hsf _ R).mpr fun g h => absurd h (not_inv_rmin' ts g)

/-- Prop. korden (iii): `R_max` is the maximum of the exchange order. -/
theorem le_rmax (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) : exLe ts R ⟨rmax ts, rmax_isSh ts⟩ :=
  (exLe_iff_inv_subset ts hsf R _).mpr fun g h => (inv_rmax_iff ts g).mpr (inv_gall R.2 g h)

/-- Cor. kqprop (iii), order version: `R_min` is the only shuffle without inversions. -/
theorem inv_empty_iff (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) :
    (∀ g, ¬ Inv ts R.1 g) ↔ R.1 = rmin ts := by
  constructor
  · intro h
    have := inv_injective ts hsf R ⟨rmin ts, rmin_isSh ts⟩
      fun g => ⟨fun h' => absurd h' (h g), fun h' => absurd h' (not_inv_rmin' ts g)⟩
    rw [this]
  · intro h g; rw [h]; exact not_inv_rmin' ts g

/-- `R_max` is the only shuffle whose inversion set is all of `𝒢`. -/
theorem inv_full_iff (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) :
    (∀ g, Gall ts g → Inv ts R.1 g) ↔ R.1 = rmax ts := by
  constructor
  · intro h
    have := inv_injective ts hsf R ⟨rmax ts, rmax_isSh ts⟩
      fun g => ⟨fun h' => (inv_rmax_iff ts g).mpr (inv_gall R.2 g h'),
        fun h' => h g ((inv_rmax_iff ts g).mp h')⟩
    rw [this]
  · intro h g hg; rw [h]; exact (inv_rmax_iff ts g).mpr hg

/-- The lazy shuffle of the empty family is `R_min` (Thm. kreticulo (ii), `T = ∅`). -/
theorem lazy_nil_eq_rmin (hsf : ∀ t ∈ ts, t.SF) :
    ((system ts (SFL_of_mem hsf)).greedy []).1 = rmin ts := by
  have := (system ts (SFL_of_mem hsf)).le_antisymm
    ((system ts (SFL_of_mem hsf)).greedy_nil_le ⟨rmin ts, rmin_isSh ts⟩)
    (rmin_le ts hsf _)
  rw [this]

end minmax

/-! ### Reversing the list of trees (Prop. korden (iv), Thm. kreticulo (iii)) -/

mutual
/-- Reverse the tree indices `i ↦ k - 1 - i` (the bijection of Prop. kinversion). -/
def revSh (k : Nat) : Sh → Sh
  | .leaf => .leaf
  | .node i cs => .node (k - 1 - i) (revShL k cs)
def revShL (k : Nat) : List Sh → List Sh
  | [] => []
  | c :: cs => revSh k c :: revShL k cs
end

theorem revShL_eq (k : Nat) (cs : List Sh) : revShL k cs = cs.map (revSh k) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [revShL, ih]

theorem revSh_node (k i : Nat) (cs : List Sh) :
    revSh k (.node i cs) = .node (k - 1 - i) (cs.map (revSh k)) := by
  simp [revSh, revShL_eq]

/-- `ts'` is `ts` reversed, as lists of current trees with `k` slots:
`tr ts' l = tr ts (k - 1 - l)` for `l < k`, and both are `η` from `k` on. -/
def RevRel (k : Nat) (ts ts' : List PT) : Prop :=
  (∀ l, k ≤ l → tr ts l = .leaf) ∧ (∀ l, k ≤ l → tr ts' l = .leaf) ∧
    ∀ l, l < k → tr ts' l = tr ts (k - 1 - l)

theorem revRel_symm {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') : RevRel k ts' ts := by
  refine ⟨h.2.1, h.1, fun l hl => ?_⟩
  rw [h.2.2 (k - 1 - l) (by omega)]
  congr 1; omega

theorem revRel_lt {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') {i : Nat}
    (hi : tr ts i ≠ .leaf) : i < k :=
  Classical.byContradiction fun hk => hi (h.1 i (by omega))

theorem revRel_descend {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') {i : Nat} (hi : i < k)
    (a : Nat) : RevRel k (descend ts i a) (descend ts' (k - 1 - i) a) := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · rw [tr_descend_ne (by omega)]; exact h.1 l hl
  · rw [tr_descend_ne (by omega)]; exact h.2.1 l hl
  · rw [tr_descend, tr_descend]
    by_cases e : l = k - 1 - i
    · have e' : k - 1 - l = i := by omega
      subst e
      have : k - 1 - (k - 1 - i) = i := by omega
      rw [this, h.2.2 _ (by omega), this]
      simp
    · have e' : ¬ k - 1 - l = i := by omega
      simp only [e, e', ite_false]
      exact h.2.2 l hl

theorem revRel_reverse (ts : List PT) : RevRel ts.length ts ts.reverse := by
  refine ⟨fun l hl => tr_of_ge hl, fun l hl => tr_of_ge (by simpa using hl), fun l hl => ?_⟩
  simp only [tr, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse hl]

theorem sfl_rev {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') (hsf : SFL ts) : SFL ts' := by
  intro l
  by_cases hl : l < k
  · rw [h.2.2 l hl]; exact hsf _
  · rw [h.2.1 l (by omega)]; exact .leaf

theorem isSh_rev {ts : List PT} {R : Sh} (hR : IsSh ts R) :
    ∀ {k ts'}, RevRel k ts ts' → IsSh ts' (revSh k R) := by
  induction hR with
  | @leaf ts hl =>
    intro k ts' h
    refine .leaf fun l => ?_
    by_cases hlk : l < k
    · rw [h.2.2 l hlk]; exact hl _
    · exact h.2.1 l (by omega)
  | @node ts i ds cs hi hlen _ ih =>
    intro k ts' h
    have hik := revRel_lt h (by rw [hi]; intro e; cases e)
    rw [revSh_node]
    refine .node (ds := ds) ?_ (by rw [List.length_map]; exact hlen) ?_
    · rw [h.2.2 _ (by omega)]
      have : k - 1 - (k - 1 - i) = i := by omega
      rw [this]; exact hi
    · intro a c' hc'
      obtain ⟨c, hc, rfl⟩ := getElem?_map_eq hc'
      exact ih a c hc (revRel_descend h hik a)

theorem revSh_revSh {ts : List PT} {R : Sh} (hR : IsSh ts R) :
    ∀ {k}, (∀ l, k ≤ l → tr ts l = .leaf) → revSh k (revSh k R) = R := by
  induction hR with
  | leaf => intro k _; rfl
  | @node ts i ds cs hi _ _ ih =>
    intro k h
    have hik : i < k := Classical.byContradiction fun hk => by
      rw [h i (by omega)] at hi; cases hi
    rw [revSh_node, revSh_node, List.map_map]
    have : k - 1 - (k - 1 - i) = i := by omega
    rw [this]
    congr 1
    apply List.ext_getElem?
    intro a
    rw [List.getElem?_map]
    cases hc : cs[a]? with
    | none => rfl
    | some c =>
      show some (revSh k (revSh k c)) = some c
      rw [ih a c hc (fun l hl => by rw [tr_descend_ne (by omega)]; exact h l hl)]

/-- Reversal turns ascending exchanges into ascending exchanges in the opposite
direction. -/
theorem rev_step {R R' : Sh} (hs : Step R R') : ∀ k ts ts', RevRel k ts ts' → SFL ts →
    IsSh ts R → IsSh ts R' → Step (revSh k R') (revSh k R) := by
  induction hs with
  | root i j m n G hij hm =>
    intro k ts ts' h hsf hR _
    obtain ⟨di, dj, _, _, hj, hn⟩ := isSh_lower hR hm (Nat.ne_of_lt hij)
    have hjk := revRel_lt h (by rw [hj]; intro e; cases e)
    have hn0 : 0 < n := by
      have := hsf j
      rw [hj] at this
      cases this with
      | node hne _ =>
        cases dj with
        | nil => exact absurd rfl hne
        | cons _ _ => simp at hn; omega
    have e1 : revSh k (upperSh i j m n G) =
        lowerSh (k - 1 - j) (k - 1 - i) n m (fun b a => revSh k (G a b)) := by
      simp only [upperSh, lowerSh, revSh_node, List.map_map, Function.comp_def]
    have e2 : revSh k (lowerSh i j m n G) =
        upperSh (k - 1 - j) (k - 1 - i) n m (fun b a => revSh k (G a b)) := by
      simp only [upperSh, lowerSh, revSh_node, List.map_map, Function.comp_def]
    rw [e1, e2]
    exact .root _ _ _ _ _ (by omega) hn0
  | cong i b cs c c' hc _ ih =>
    intro k ts ts' h hsf hR hR'
    obtain ⟨di, hi, _, hch⟩ := hR.node_inv
    obtain ⟨_, _, _, hch'⟩ := hR'.node_inv
    have hik := revRel_lt h (by rw [hi]; intro e; cases e)
    have ih' := ih k _ _ (revRel_descend h hik b) (SFL_descend hsf i b) (hch b c hc)
      (hch' b c' (getElem?_set_of hc))
    have hcm : (cs.map (revSh k))[b]? = some (revSh k c) := by rw [List.getElem?_map, hc]; rfl
    have := Step.cong (k - 1 - i) b ((cs.map (revSh k)).set b (revSh k c')) (revSh k c')
      (revSh k c) (getElem?_set_of hcm) ih'
    rw [List.set_set, set_self_of hcm] at this
    rw [revSh_node, revSh_node, List.map_set]
    exact this

section reversal
variable {k : Nat} {ts ts' : List PT}

/-- The reversal map `Sh(S_1, …, S_k) → Sh(S_k, …, S_1)`. -/
def revOf (h : RevRel k ts ts') (a : ShOf ts) : ShOf ts' := ⟨revSh k a.1, isSh_rev a.2 h⟩

theorem revOf_revOf (h : RevRel k ts ts') (a : ShOf ts) :
    revOf (revRel_symm h) (revOf h a) = a :=
  Subtype.ext (revSh_revSh a.2 h.1)

theorem exLe_rev (h : RevRel k ts ts') (hsf : SFL ts) {a b : ShOf ts} (hab : exLe ts a b) :
    exLe ts' (revOf h b) (revOf h a) := by
  induction hab with
  | refl => exact .refl _
  | @tail b c _ hs ih =>
    have hst : Step (revOf h c).1 (revOf h b).1 := rev_step hs k ts ts' h hsf b.2 c.2
    exact Le.trans (.tail (.refl _) hst) ih

/-- Prop. korden (iv), general form: reversal is an order anti-isomorphism. -/
theorem exLe_rev_iff (h : RevRel k ts ts') (hsf : SFL ts) (a b : ShOf ts) :
    exLe ts a b ↔ exLe ts' (revOf h b) (revOf h a) := by
  constructor
  · exact exLe_rev h hsf
  · intro h'
    have := exLe_rev (revRel_symm h) (sfl_rev h hsf) h'
    rwa [revOf_revOf, revOf_revOf] at this

end reversal

section reverseMain
variable (ts : List PT)

/-- Prop. korden (iv): reversing the list of trees, `R ↦ revOf (revRel_reverse ts) R`,
is a bijection `Sh(S_1, …, S_k) → Sh(S_k, …, S_1)` (with inverse the reversal
back) that reverses the exchange order. -/
theorem reverse_antiIso (hsf : ∀ t ∈ ts, t.SF) :
    (∀ a : ShOf ts, revOf (revRel_symm (revRel_reverse ts)) (revOf (revRel_reverse ts) a) = a) ∧
    (∀ b : ShOf ts.reverse,
      revOf (revRel_reverse ts) (revOf (revRel_symm (revRel_reverse ts)) b) = b) ∧
    ∀ a b : ShOf ts, exLe ts a b ↔
      exLe ts.reverse (revOf (revRel_reverse ts) b) (revOf (revRel_reverse ts) a) :=
  ⟨revOf_revOf _, revOf_revOf (revRel_symm (revRel_reverse ts)),
    exLe_rev_iff _ (SFL_of_mem hsf)⟩

theorem sf_reverse (hsf : ∀ t ∈ ts, t.SF) : ∀ t ∈ ts.reverse, t.SF :=
  fun t ht => hsf t (List.mem_reverse.mp ht)

/-- The meet by reversal: the image under reversal of the join (lazy shuffle)
in `Sh(S_k, …, S_1)` of the images of `a` and `b`. -/
noncomputable def meetRev (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) : ShOf ts :=
  revOf (revRel_symm (revRel_reverse ts))
    ((system ts.reverse (SFL_of_mem (sf_reverse ts hsf))).greedy
      [revOf (revRel_reverse ts) a, revOf (revRel_reverse ts) b])

/-- Thm. kreticulo (iii), second description: `meetRev a b` is the meet of `a` and `b`. -/
theorem meetRev_isGLB (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    exLe ts (meetRev ts hsf a b) a ∧ exLe ts (meetRev ts hsf a b) b ∧
    ∀ x, exLe ts x a → exLe ts x b → exLe ts x (meetRev ts hsf a b) := by
  have h := revRel_reverse ts
  have hs := SFL_of_mem hsf
  have hs' := SFL_of_mem (sf_reverse ts hsf)
  have hJ := (system ts.reverse hs').greedy_isLUB [revOf h a, revOf h b]
  have back : ∀ x y : ShOf ts.reverse, exLe ts.reverse x y →
      exLe ts (revOf (revRel_symm h) y) (revOf (revRel_symm h) x) :=
    fun x y hxy => exLe_rev (revRel_symm h) hs' hxy
  refine ⟨?_, ?_, ?_⟩
  · have := back _ _ (hJ.1 (revOf h a) (by simp))
    rwa [revOf_revOf] at this
  · have := back _ _ (hJ.1 (revOf h b) (by simp))
    rwa [revOf_revOf] at this
  · intro x hxa hxb
    have := back _ _ (hJ.2 (revOf h x) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact exLe_rev h hs hxa
      · exact exLe_rev h hs hxb))
    rwa [revOf_revOf] at this

/-- Prop. korden (iii), last sentence: `R_max` is the image of the minimum of
`Sh(S_k, …, S_1)` under reversal. -/
theorem rmax_eq_rev_rmin (hsf : ∀ t ∈ ts, t.SF) :
    rmax ts = revSh ts.length (rmin ts.reverse) := by
  have h := revRel_symm (revRel_reverse ts)
  let M : ShOf ts := revOf h ⟨rmin ts.reverse, rmin_isSh _⟩
  have hM : ∀ R : ShOf ts, exLe ts R M := by
    intro R
    have := exLe_rev h (SFL_of_mem (sf_reverse ts hsf))
      (rmin_le ts.reverse (sf_reverse ts hsf) (revOf (revRel_reverse ts) R))
    rwa [revOf_revOf] at this
  have := (system ts (SFL_of_mem hsf)).le_antisymm (le_rmax ts hsf M) (hM _)
  exact (congrArg Subtype.val this).symm

end reverseMain

/-! ### Consistent families of branch words (Prop. kfamilias) -/

/-- `x = (l, p)` is a separation letter of the branches `λ`, `μ` in `S_l`: the
paths `λ_l` and `μ_l` agree up to `p` and leave the vertex `p` by different inputs. -/
def IsSep (lam mu : Br) (x : Letter) : Prop :=
  ∃ a b r s, a ≠ b ∧ lam x.1 = x.2 ++ a :: r ∧ mu x.1 = x.2 ++ b :: s

/-- The condition of Prop. kfamilias (i): `w` and `w'` coincide up to the first
separation letter of `λ`, `μ` occurring in them, inclusive (the same in both). -/
def Agree (lam mu : Br) (w w' : List Letter) : Prop :=
  ∃ v x r r', w = v ++ x :: r ∧ w' = v ++ x :: r' ∧ IsSep lam mu x ∧ ∀ y ∈ v, ¬ IsSep lam mu y

/-- `w` is a shuffle of the chains `C_1(λ), …, C_k(λ)`: every letter of every
chain occurs exactly once, and the letters of each chain occur in their order
(from the root). -/
def ChainShuffle (lam : Br) (w : List Letter) : Prop :=
  w.Nodup ∧ (∀ u, u ∈ w ↔ InChain lam u) ∧
  ∀ l p q, q ≠ [] → InChain lam (l, p ++ q) → Before w (l, p) (l, p ++ q)

/-- A consistent family of branch words (Prop. kfamilias (ii)). -/
def Consistent (ts : List PT) (F : Br → List Letter) : Prop :=
  (∀ lam, IsBranch ts lam → ChainShuffle lam (F lam)) ∧
  ∀ lam mu, IsBranch ts lam → IsBranch ts mu → lam ≠ mu → Agree lam mu (F lam) (F mu)

theorem branch_eq_of_leaf {ts : List PT} (hl : ∀ l, tr ts l = .leaf) {lam : Br}
    (hb : IsBranch ts lam) : lam = fun _ => [] := by
  funext l
  have := hb l
  rw [hl] at this
  exact this.leaf_inv

theorem upd_ne_upd {lam mu : Br} {i a : Nat} {p q : List Nat} (hl : lam i = a :: p)
    (hm : mu i = a :: q) (hne : lam ≠ mu) : upd lam i p ≠ upd mu i q := by
  intro e
  apply hne
  funext l
  by_cases h : l = i
  · subst h
    have := congrFun e l
    rw [upd_same, upd_same] at this
    rw [hl, hm, this]
  · have := congrFun e l
    rwa [upd_ne _ _ h, upd_ne _ _ h] at this

/-- Separation letters and lifting through the root of the `i`-th tree. -/
theorem isSep_lift_iff {lam mu : Br} {i a : Nat} {p q : List Nat} (hl : lam i = a :: p)
    (hm : mu i = a :: q) (y : Letter) :
    IsSep lam mu (liftL i a y) ↔ IsSep (upd lam i p) (upd mu i q) y := by
  obtain ⟨l, yp⟩ := y
  by_cases h : l = i
  · subst h
    simp only [IsSep, liftL, ite_true, upd_same, hl, hm, List.cons_append, List.cons.injEq,
      true_and]
  · simp only [IsSep, liftL, h, ite_false, upd_ne _ _ h]

theorem not_isSep_root {lam mu : Br} {i a : Nat} {p q : List Nat} (hl : lam i = a :: p)
    (hm : mu i = a :: q) : ¬ IsSep lam mu (i, []) := by
  intro ⟨a', b', r, s, hab, h1, h2⟩
  simp only [List.nil_append] at h1 h2
  rw [hl] at h1; rw [hm] at h2
  simp only [List.cons.injEq] at h1 h2
  exact hab (h1.1.symm.trans h2.1)

/-- Prop. kfamilias (i). -/
theorem word_agree {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ lam mu, IsBranch ts lam → IsBranch ts mu → lam ≠ mu →
      Agree lam mu (word R lam) (word R mu) := by
  induction h with
  | @leaf ts hl =>
    intro lam mu hb hb' hne
    exact absurd ((branch_eq_of_leaf hl hb).trans (branch_eq_of_leaf hl hb').symm) hne
  | @node ts i ds cs hi hlen _ ih =>
    intro lam mu hb hb' hne
    obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hi
    obtain ⟨b, q, hq, hb2, hbq⟩ := branch_descend hb' hi
    have hca := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
    have hcb := List.getElem?_eq_getElem (hlen ▸ hb2 : b < cs.length)
    rw [word_node hp hca, word_node hq hcb]
    by_cases e : a = b
    · subst e
      obtain ⟨v, x, r, r', h1, h2, hx, hv⟩ := ih a _ hca _ _ hbp hbq (upd_ne_upd hp hq hne)
      refine ⟨(i, []) :: v.map (liftL i a), liftL i a x, r.map (liftL i a), r'.map (liftL i a),
        by rw [h1]; simp, by rw [h2]; simp, (isSep_lift_iff hp hq x).mpr hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact not_isSep_root hp hq
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
        rw [isSep_lift_iff hp hq]; exact hv y0 hy0
    · refine ⟨[], (i, []), _, _, rfl, rfl, ⟨a, b, p, q, e, hp, hq⟩, fun y hy => by cases hy⟩

theorem before_mem {w : List Letter} {x y : Letter} (h : Before w x y) : x ∈ w ∧ y ∈ w := by
  induction h with
  | head hy => exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
  | tail _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem not_before_head {w : List Letter} {x y : Letter} (hn : (y :: w).Nodup) :
    ¬ Before (y :: w) x y := by
  intro h
  have hy := (List.nodup_cons.mp hn).1
  cases h with
  | head h' => exact hy h'
  | tail h' => exact hy (before_mem h').2

theorem before_cons_ne {w : List Letter} {x y z : Letter} (h : Before (z :: w) x y) (hx : x ≠ z) :
    Before w x y := by
  cases h with
  | head => exact absurd rfl hx
  | tail h' => exact h'

theorem nodup_map_of_inj {f : Letter → Letter} (hf : ∀ x y, f x = f y → x = y) :
    ∀ w : List Letter, w.Nodup → (w.map f).Nodup := by
  intro w
  induction w with
  | nil => intro _; exact List.nodup_nil
  | cons x w ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact h1 (hf _ _ he ▸ hy)

theorem nodup_of_map {f : Letter → Letter} : ∀ w : List Letter, (w.map f).Nodup → w.Nodup := by
  intro w
  induction w with
  | nil => intro _; exact List.nodup_nil
  | cons x w ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => h1 (List.mem_map_of_mem hm), ih h2⟩

/-- `W_λ(R)` is a shuffle of the chains of `λ`. -/
theorem word_chainShuffle {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ lam, IsBranch ts lam → ChainShuffle lam (word R lam) := by
  have hmw := mem_word h
  induction h with
  | @leaf ts hl =>
    intro lam hb
    refine ⟨List.nodup_nil, fun u => hmw lam u hb, fun l p q _ hc => ?_⟩
    exact absurd (hl l) (inChain_ne_leaf hb hc)
  | @node ts i ds cs hi hlen hch ih =>
    intro lam hb
    refine ⟨?_, fun u => hmw lam u hb, ?_⟩
    · obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hi
      have hca := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
      rw [word_node hp hca]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inj (fun _ _ e => liftL_inj e) _
        (ih a _ hca (mem_word (hch a _ hca)) _ hbp).1⟩
      obtain ⟨y, _, he⟩ := List.mem_map.mp hm
      exact liftL_ne_root i a y he
    · intro l p0 q hq hc
      obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hi
      have hca := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
      have ihc := ih a _ hca (mem_word (hch a _ hca)) _ hbp
      rw [word_node hp hca]
      by_cases hl : l = i
      · subst hl
        cases p0 with
        | nil =>
          refine .head ?_
          have hm := (hmw lam _ hb).mpr hc
          rw [word_node hp hca] at hm
          rcases List.mem_cons.mp hm with e | hm
          · simp only [List.nil_append, Prod.mk.injEq, true_and] at e; exact absurd e hq
          · exact hm
        | cons b p1 =>
          obtain ⟨r, hr, he⟩ := hc
          simp only [hp, List.cons_append, List.append_assoc, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          have hc' : InChain (upd lam l p) (l, p1 ++ q) := ⟨r, hr, by
            simp only [upd_same, List.append_assoc]; exact he⟩
          have := before_map (liftL l a) _ _ _ (ihc.2.2 l p1 q hq hc')
          simp only [liftL, ite_true] at this
          exact .tail this
      · have hc' : InChain (upd lam i p) (l, p0 ++ q) := by
          obtain ⟨r, hr, he⟩ := hc
          exact ⟨r, hr, by simp only [upd_ne _ _ hl]; exact he⟩
        have := before_map (liftL i a) _ _ _ (ihc.2.2 l p0 q hq hc')
        rw [liftL_of_ne hl, liftL_of_ne hl] at this
        exact .tail this

/-- Prop. kfamilias (i), as a statement on the whole family: the words of a shuffle
form a consistent family. -/
theorem word_consistent {ts : List PT} {R : Sh} (h : IsSh ts R) :
    Consistent ts (word R) :=
  ⟨word_chainShuffle h, word_agree h⟩

/-- Undo `liftL i a`. -/
def unliftL (i : Nat) (u : Letter) : Letter := if u.1 = i then (u.1, u.2.tail) else u

theorem unliftL_liftL (i a : Nat) (u : Letter) : unliftL i (liftL i a u) = u := by
  obtain ⟨l, p⟩ := u
  by_cases h : l = i
  · subst h; simp [liftL, unliftL]
  · simp [liftL, unliftL, h]

theorem inChain_lift_iff {lam : Br} {i a : Nat} (u : Letter) :
    InChain (upd lam i (a :: lam i)) (liftL i a u) ↔ InChain lam u := by
  constructor
  · intro h
    have hne := liftL_ne_root i a u
    obtain ⟨u0, he, h0⟩ := inChain_unlift h (upd_same _ _ _) hne
    rw [liftL_inj he] at h0
    rwa [upd_upd, upd_eq_self rfl] at h0
  · intro h; exact inChain_lift h i a

/-- The lifted branch `λ ↦ λ[i ← a :: λ_i]`. -/
theorem upBr_inj {lam mu : Br} {i a : Nat}
    (h : upd lam i (a :: lam i) = upd mu i (a :: mu i)) : lam = mu := by
  funext l
  have := congrFun h l
  by_cases hl : l = i
  · subst hl; rw [upd_same, upd_same] at this; exact (List.cons.inj this).2
  · rwa [upd_ne _ _ hl, upd_ne _ _ hl] at this

/-- Prop. kfamilias (ii), existence: every consistent family of branch words is the
family of words of some shuffle. -/
theorem exists_of_consistent : ∀ f ts, PT.sizeL ts < f → SFL ts → ∀ F, Consistent ts F →
    ∃ R, IsSh ts R ∧ ∀ lam, IsBranch ts lam → word R lam = F lam := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf hsf F ⟨hcs, hag⟩
    obtain ⟨lam0, hlam0⟩ := exists_branch hsf
    by_cases hall : ∀ l, tr ts l = .leaf
    · refine ⟨.leaf, .leaf hall, fun lam hb => ?_⟩
      simp only [word]
      cases hw : F lam with
      | nil => rfl
      | cons u w =>
        have := ((hcs lam hb).2.1 u).mp (by rw [hw]; exact List.mem_cons_self ..)
        exact absurd (hall _) (inChain_ne_leaf hb this)
    · -- the first letter of every word is the root of some non-trivial tree
      obtain ⟨l0, hl0⟩ : ∃ l, tr ts l ≠ .leaf :=
        Classical.byContradiction fun h => hall fun l =>
          Classical.byContradiction fun h' => h ⟨l, h'⟩
      have hfirst : ∀ lam, IsBranch ts lam → ∃ i w, F lam = (i, []) :: w := by
        intro lam hb
        have hne : (l0, []) ∈ F lam := ((hcs lam hb).2.1 _).mpr (by
          cases hl : tr ts l0 with
          | leaf => exact absurd hl hl0
          | node ds => exact inChain_root (branch_ne_nil hb hl))
        cases hw : F lam with
        | nil => rw [hw] at hne; cases hne
        | cons u w =>
          obtain ⟨i, p⟩ := u
          cases p with
          | nil => exact ⟨i, w, rfl⟩
          | cons c p =>
            have hin : InChain lam (i, [] ++ c :: p) :=
              ((hcs lam hb).2.1 _).mp (by rw [hw]; exact List.mem_cons_self ..)
            have := (hcs lam hb).2.2 i [] (c :: p) (List.cons_ne_nil _ _) hin
            rw [hw] at this
            have hnd := (hcs lam hb).1
            rw [hw] at hnd
            exact absurd this (not_before_head hnd)
      have hsame : ∀ lam mu, IsBranch ts lam → IsBranch ts mu → (F lam).head? = (F mu).head? := by
        intro lam mu hb hb'
        by_cases e : lam = mu
        · rw [e]
        · obtain ⟨v, x, r, r', h1, h2, _, _⟩ := hag lam mu hb hb' e
          rw [h1, h2]; cases v <;> rfl
      obtain ⟨i, w0, hw0⟩ := hfirst lam0 hlam0
      have hhead : ∀ lam, IsBranch ts lam → ∃ w, F lam = (i, []) :: w := by
        intro lam hb
        obtain ⟨i', w, hw⟩ := hfirst lam hb
        have := hsame lam lam0 hb hlam0
        rw [hw, hw0] at this
        simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq, and_true] at this
        exact ⟨w, by rw [hw, this]⟩
      have hin0 : InChain lam0 (i, []) := ((hcs lam0 hlam0).2.1 _).mp (by
        rw [hw0]; exact List.mem_cons_self ..)
      have hi := inChain_ne_leaf hlam0 hin0
      cases hti : tr ts i with
      | leaf => exact absurd hti hi
      | node di =>
        -- the family above the input `a` of the root of `S_i`
        let Fa : Nat → Br → List Letter := fun a mu =>
          ((F (upd mu i (a :: mu i))).tail).map (unliftL i)
        have hlift : ∀ a lam p, IsBranch ts lam → lam i = a :: p →
            F lam = (i, []) :: (Fa a (upd lam i p)).map (liftL i a) := by
          intro a lam p hb hp
          obtain ⟨w, hw⟩ := hhead lam hb
          have hl : upd (upd lam i p) i (a :: upd lam i p i) = lam := upd_lift_back hp
          show F lam = (i, []) :: (((F (upd (upd lam i p) i (a :: upd lam i p i))).tail).map
            (unliftL i)).map (liftL i a)
          rw [hl, hw, List.tail_cons, List.map_map]
          congr 1
          have hnd := (hcs lam hb).1
          rw [hw] at hnd
          have key : ∀ u ∈ w, (liftL i a ∘ unliftL i) u = id u := by
            intro u hu
            have hne : u ≠ (i, []) := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hu)
            have hc := ((hcs lam hb).2.1 u).mp (by rw [hw]; exact List.mem_cons_of_mem _ hu)
            obtain ⟨u0, rfl, _⟩ := inChain_unlift hc hp hne
            simp only [Function.comp, unliftL_liftL, id]
          rw [List.map_congr_left key, List.map_id]
        have hm : ∀ a, a < di.length → ∃ Ra, IsSh (descend ts i a) Ra ∧
            ∀ mu, IsBranch (descend ts i a) mu → word Ra mu = Fa a mu := by
          intro a ha
          refine ih _ (by have := sizeL_descend (a := a) hti; omega) (SFL_descend hsf i a) (Fa a) ?_
          have hup : ∀ mu, IsBranch (descend ts i a) mu → IsBranch ts (upd mu i (a :: mu i)) :=
            fun mu hb => branch_ascend hb hti ha
          have hF : ∀ mu, IsBranch (descend ts i a) mu →
              F (upd mu i (a :: mu i)) = (i, []) :: (Fa a mu).map (liftL i a) := by
            intro mu hb
            have := hlift a _ (mu i) (hup mu hb) (upd_same _ _ _)
            rwa [upd_upd, upd_eq_self rfl] at this
          refine ⟨fun mu hb => ?_, fun mu nu hb hb' hne => ?_⟩
          · obtain ⟨hnd, hmem, hord⟩ := hcs _ (hup mu hb)
            rw [hF mu hb] at hnd hmem hord
            refine ⟨nodup_of_map _ (List.nodup_cons.mp hnd).2, fun u => ?_, fun l p q hq hc => ?_⟩
            · rw [← inChain_lift_iff (i := i) (a := a), ← hmem, List.mem_cons]
              constructor
              · intro h; exact .inr (List.mem_map_of_mem h)
              · rintro (h | h)
                · exact absurd h (liftL_ne_root i a u)
                · obtain ⟨u0, hu0, he⟩ := List.mem_map.mp h; rw [← liftL_inj he]; exact hu0
            · have hc' := (inChain_lift_iff (lam := mu) (i := i) (a := a) _).mpr hc
              have key : ∃ p', liftL i a (l, p) = (l, p') ∧ liftL i a (l, p ++ q) = (l, p' ++ q) := by
                by_cases hl : l = i
                · subst hl; exact ⟨a :: p, by simp [liftL], by simp [liftL]⟩
                · exact ⟨p, liftL_of_ne hl, liftL_of_ne hl⟩
              obtain ⟨p', e1, e2⟩ := key
              rw [e2] at hc'
              have hb1 := hord l p' q hq hc'
              rw [← e1, ← e2] at hb1
              have hb2 := before_cons_ne hb1 (liftL_ne_root i a _)
              obtain ⟨x0, y0, hx, hy, hb3⟩ := before_map_inv _ _ _ _ hb2
              rw [liftL_inj hx, liftL_inj hy]; exact hb3
          · have hne' : upd mu i (a :: mu i) ≠ upd nu i (a :: nu i) := fun e => hne (upBr_inj e)
            obtain ⟨v, x, r, r', h1, h2, hx, hv⟩ := hag _ _ (hup mu hb) (hup nu hb') hne'
            rw [hF mu hb] at h1; rw [hF nu hb'] at h2
            have hroot : ¬ IsSep (upd mu i (a :: mu i)) (upd nu i (a :: nu i)) (i, []) :=
              not_isSep_root (upd_same _ _ _) (upd_same _ _ _)
            have hsep : ∀ y, IsSep (upd mu i (a :: mu i)) (upd nu i (a :: nu i)) (liftL i a y) ↔
                IsSep mu nu y := by
              intro y
              have := isSep_lift_iff (upd_same mu i (a :: mu i)) (upd_same nu i (a :: nu i)) y
              rwa [upd_upd, upd_eq_self rfl, upd_upd, upd_eq_self rfl] at this
            cases v with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at h1
              exact absurd (h1.1 ▸ hx) hroot
            | cons y v =>
              simp only [List.cons_append, List.cons.injEq] at h1 h2
              obtain ⟨-, h1⟩ := h1
              obtain ⟨-, h2⟩ := h2
              have hxm : x ∈ (Fa a mu).map (liftL i a) := by rw [h1]; simp
              obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hxm
              refine ⟨v.map (unliftL i), x0, r.map (unliftL i), r'.map (unliftL i), ?_, ?_,
                (hsep x0).mp hx, ?_⟩
              · have := congrArg (List.map (unliftL i)) h1
                simpa [List.map_map, Function.comp_def, unliftL_liftL] using this
              · have := congrArg (List.map (unliftL i)) h2
                simpa [List.map_map, Function.comp_def, unliftL_liftL] using this
              · intro y0 hy0
                obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hy0
                have hym : y1 ∈ (Fa a mu).map (liftL i a) := by rw [h1]; simp [hy1]
                obtain ⟨y2, _, rfl⟩ := List.mem_map.mp hym
                rw [unliftL_liftL]
                intro hs
                exact hv _ (List.mem_cons_of_mem _ hy1) ((hsep y2).mpr hs)
        have hch : ∀ a, ∃ Ra, a < di.length → (IsSh (descend ts i a) Ra ∧
            ∀ mu, IsBranch (descend ts i a) mu → word Ra mu = Fa a mu) := by
          intro a
          by_cases ha : a < di.length
          · obtain ⟨Ra, h1, h2⟩ := hm a ha; exact ⟨Ra, fun _ => ⟨h1, h2⟩⟩
          · exact ⟨.leaf, fun h => absurd h ha⟩
        let Rf : Nat → Sh := fun a => Classical.choose (hch a)
        have hRf : ∀ a, a < di.length → (IsSh (descend ts i a) (Rf a) ∧
            ∀ mu, IsBranch (descend ts i a) mu → word (Rf a) mu = Fa a mu) :=
          fun a => Classical.choose_spec (hch a)
        refine ⟨.node i ((List.range di.length).map Rf), .node hti (by simp) ?_, ?_⟩
        · intro a c hc
          obtain ⟨ha, rfl⟩ := getElem?_range_map hc
          exact (hRf a ha).1
        · intro lam hb
          obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hti
          rw [word_node hp (getElem?_range_map_of _ ha), (hRf a ha).2 _ hbp, hlift a lam p hb hp]

theorem consistent_congr {ts : List PT} {F F' : Br → List Letter}
    (h : ∀ lam, IsBranch ts lam → F lam = F' lam) (hF : Consistent ts F) : Consistent ts F' := by
  refine ⟨fun lam hb => ?_, fun lam mu hb hb' hne => ?_⟩
  · rw [← h lam hb]; exact hF.1 lam hb
  · rw [← h lam hb, ← h mu hb']; exact hF.2 lam mu hb hb' hne

section families
variable (ts : List PT)

/-- Prop. kfamilias (i) + (ii): the families of branch words of the shuffles of `ts`
are exactly the consistent families. -/
theorem consistent_iff_word (hsf : ∀ t ∈ ts, t.SF) (F : Br → List Letter) :
    Consistent ts F ↔ ∃ R : ShOf ts, ∀ lam, IsBranch ts lam → word R.1 lam = F lam := by
  constructor
  · intro hF
    obtain ⟨R, hR, hw⟩ := exists_of_consistent _ ts (Nat.lt_succ_self _) (SFL_of_mem hsf) F hF
    exact ⟨⟨R, hR⟩, hw⟩
  · rintro ⟨R, hw⟩
    exact consistent_congr hw (word_consistent R.2)

/-- Prop. kfamilias (ii): a consistent family is the family of words of a unique shuffle. -/
theorem existsUnique_of_consistent (hsf : ∀ t ∈ ts, t.SF) (F : Br → List Letter)
    (hF : Consistent ts F) :
    ∃ R : ShOf ts, (∀ lam, IsBranch ts lam → word R.1 lam = F lam) ∧
      ∀ R' : ShOf ts, (∀ lam, IsBranch ts lam → word R'.1 lam = F lam) → R' = R := by
  obtain ⟨R, hR⟩ := (consistent_iff_word ts hsf F).mp hF
  exact ⟨R, hR, fun R' hR' =>
    word_injective ts hsf R' R fun lam hb => (hR' lam hb).trans (hR lam hb).symm⟩

end families

/-! ### Examples: `(L_1, L_1, C_2)` (Ex. kpolis: `R_min = abc`, `R_max = c(ba|ba)`) -/

example : rmin [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]] =
    .node 0 [.node 1 [.node 2 [.leaf, .leaf]]] := rfl

example : rmax [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]] =
    .node 2 [.node 1 [.node 0 [.leaf]], .node 1 [.node 0 [.leaf]]] := rfl

example : revSh 3 (rmin [.node [.leaf, .leaf], .node [.leaf], .node [.leaf]]) =
    rmax [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]] := rfl


/-! ## Part 5 (new in `ShuffleRemarks.lean`): Remarks kproducto and kpares

Both remarks are negative statements about explicit examples; everything is
proved by kernel computation (`decide`, `rfl`) plus the general theorems above
(`exLe_iff_inv_subset`, `inv_iff_invW`, `mem_allSh_iff`, `le_rmax`,
`consistent_iff_word`). -/

-- Decidable equality of `Sh` terms (for the finite checks below).
mutual
def shDecEq : (a b : Sh) → Decidable (a = b)
  | .leaf, .leaf => isTrue rfl
  | .leaf, .node _ _ => isFalse (fun h => by cases h)
  | .node _ _, .leaf => isFalse (fun h => by cases h)
  | .node i cs, .node j ds =>
    if hij : i = j then
      match shListDecEq cs ds with
      | isTrue h => isTrue (by rw [hij, h])
      | isFalse h => isFalse (fun e => by injection e; contradiction)
    else isFalse (fun e => by injection e; contradiction)
def shListDecEq : (a b : List Sh) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => by cases h)
  | _ :: _, [] => isFalse (fun h => by cases h)
  | c :: cs, d :: ds =>
    match shDecEq c d with
    | isTrue h =>
      match shListDecEq cs ds with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (fun e => by injection e; contradiction)
    | isFalse h => isFalse (fun e => by injection e; contradiction)
end

instance : DecidableEq Sh := shDecEq

theorem mem_of_bex {l : List Sh} {R : Sh} (h : ∃ V ∈ l, V = R) : R ∈ l := by
  obtain ⟨V, hV, rfl⟩ := h; exact hV

/-! ### `Before` is decidable; transitivity on lists without repetitions -/

def befB : List Letter → Letter → Letter → Bool
  | [], _, _ => false
  | z :: w, x, y => (decide (z = x) && w.any (fun u => decide (u = y))) || befB w x y

theorem befB_iff : ∀ (w : List Letter) (x y : Letter), befB w x y = true ↔ Before w x y
  | [], x, y => by
    simp only [befB, Bool.false_eq_true, false_iff]
    intro h; cases h
  | z :: w, x, y => by
    simp only [befB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (⟨rfl, u, hu, rfl⟩ | h)
      · exact Before.head hu
      · exact Before.tail ((befB_iff w x y).mp h)
    · intro h
      cases h with
      | head hy => exact Or.inl ⟨rfl, y, hy, rfl⟩
      | tail h => exact Or.inr ((befB_iff w x y).mpr h)

instance (w : List Letter) (x y : Letter) : Decidable (Before w x y) :=
  decidable_of_iff _ (befB_iff w x y)

theorem before_trans : ∀ {w : List Letter} {x y z : Letter}, w.Nodup →
    Before w x y → Before w y z → Before w x z
  | [], _, _, _, _, h, _ => by cases h
  | t :: w, x, y, z, hn, h1, h2 => by
    have hn' := List.nodup_cons.mp hn
    cases h1 with
    | head hy =>
      cases h2 with
      | head _ => exact absurd hy hn'.1
      | tail h2 => exact Before.head (before_mem h2).2
    | tail h1 =>
      cases h2 with
      | head _ => exact absurd (before_mem h1).2 hn'.1
      | tail h2 => exact Before.tail (before_trans hn'.2 h1 h2)

/-! ### The order of `M_λ`: inclusion of inversions of branch words -/

/-- `(u, u')` is an inversion of the branch word `w`: `t(u) < t(u')` and `u'`
precedes `u` (the condition of `InvW`). -/
def WInvL (w : List Letter) (u u' : Letter) : Prop := u.1 < u'.1 ∧ Before w u' u

/-- The order of `M_λ` (weak order of the multinomial lattice): inclusion of
inversions. -/
def MLe (w w' : List Letter) : Prop := ∀ u u', WInvL w u u' → WInvL w' u u'

theorem mle_of_check {w w' : List Letter}
    (h : ∀ u ∈ w, ∀ u' ∈ w, u.1 < u'.1 → Before w u' u → Before w' u' u) : MLe w w' :=
  fun u u' ⟨hlt, hb⟩ => ⟨hlt, h u (before_mem hb).2 u' (before_mem hb).1 hlt hb⟩

theorem mle_iff_check (w w' : List Letter) :
    MLe w w' ↔ ∀ u ∈ w, ∀ u' ∈ w, u.1 < u'.1 → Before w u' u → Before w' u' u :=
  ⟨fun h u _ u' _ hlt hb => (h u u' ⟨hlt, hb⟩).2, mle_of_check⟩

instance (w w' : List Letter) : Decidable (MLe w w') :=
  decidable_of_iff _ (mle_iff_check w w').symm

/-! ### Remark kproducto: `(C_2, L_1, L_1)`, `R = a(bc|cb)`, `R' = ba(c|c)` -/

/-- The letters `a`, `b`, `c` (roots of the three trees). -/
def lA : Letter := (0, [])
def lB : Letter := (1, [])
def lC : Letter := (2, [])

/-- `S_1 = C_2`, `S_2 = S_3 = L_1`. -/
def tsP : List PT := [.node [.leaf, .leaf], .node [.leaf], .node [.leaf]]

/-- `R = a(bc|cb)`. -/
def RP : Sh := .node 0 [.node 1 [.node 2 [.leaf]], .node 2 [.node 1 [.leaf]]]

/-- `R' = ba(c|c)`. -/
def RP' : Sh := .node 1 [.node 0 [.node 2 [.leaf], .node 2 [.leaf]]]

/-- `cba`, the join of `R` and `R'` in `Sh(S)`. -/
def JP : Sh := .node 2 [.node 1 [.node 0 [.leaf, .leaf]]]

/-- The two branches: `λ = brP 0` and `μ = brP 1` (the two inputs of `a`). -/
def brP (x : Nat) : Br := fun l => if l = 0 then [x] else if l ≤ 2 then [0] else []

theorem sf_L1 : (PT.node [.leaf]).SF :=
  .node (by simp) (fun d hd => by simp at hd; subst hd; exact .leaf)

theorem sf_C2 : (PT.node [.leaf, .leaf]).SF :=
  .node (by simp) (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact .leaf)

theorem tsP_sf : ∀ t ∈ tsP, t.SF := by
  intro t ht
  simp only [tsP, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact sf_C2
  · exact sf_L1
  · exact sf_L1

theorem brP_branch (x : Nat) (hx : x < 2) : IsBranch tsP (brP x) := by
  intro l
  match l with
  | 0 =>
    show LeafPath (PT.node [.leaf, .leaf]) [x]
    exact .node (d := .leaf) (by rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl) .leaf
  | 1 => exact .node (d := .leaf) rfl .leaf
  | 2 => exact .node (d := .leaf) rfl .leaf
  | l + 3 =>
    show LeafPath (tr tsP (l + 3)) []
    rw [show tr tsP (l + 3) = .leaf from rfl]
    exact .leaf

theorem RP_isSh : IsSh tsP RP := (mem_allSh_iff tsP RP).mp (mem_of_bex (by decide))
theorem RP'_isSh : IsSh tsP RP' := (mem_allSh_iff tsP RP').mp (mem_of_bex (by decide))
theorem JP_eq_rmax : rmax tsP = JP := rfl

/-- The branch words of `R`, `R'` and `cba`. -/
theorem kproducto_words :
    word RP (brP 0) = [lA, lB, lC] ∧ word RP (brP 1) = [lA, lC, lB] ∧
    word RP' (brP 0) = [lB, lA, lC] ∧ word RP' (brP 1) = [lB, lA, lC] ∧
    word JP (brP 0) = [lC, lB, lA] ∧ word JP (brP 1) = [lC, lB, lA] := by decide

theorem split_one {x : Nat} {p r : List Nat} (hr : r ≠ []) (h : [x] = p ++ r) : p = [] := by
  cases p with
  | nil => rfl
  | cons a p =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (List.append_eq_nil_iff.mp h.2.symm).2 hr

/-- The chains of the branch `brP x` are `[a]`, `[b]`, `[c]`. -/
theorem inChain_brP {x : Nat} (u : Letter) :
    InChain (brP x) u ↔ u = lA ∨ u = lB ∨ u = lC := by
  obtain ⟨l, p⟩ := u
  constructor
  · rintro ⟨r, hr, he⟩
    match l, he with
    | 0, he => have := split_one hr he; subst this; exact Or.inl rfl
    | 1, he => have := split_one hr he; subst this; exact Or.inr (Or.inl rfl)
    | 2, he => have := split_one hr he; subst this; exact Or.inr (Or.inr rfl)
    | l + 3, he =>
      rw [show brP x (l + 3) = [] by
        simp only [brP]; split <;> (try split) <;> first | rfl | omega] at he
      exact absurd (List.append_eq_nil_iff.mp he.symm).2 hr
  · rintro (h | h | h) <;> simp only [lA, lB, lC, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨[x], by simp, rfl⟩
    · exact ⟨[0], by simp, rfl⟩
    · exact ⟨[0], by simp, rfl⟩

theorem chainShuffle_brP {x : Nat} (w : List Letter) (hw : w.Nodup)
    (hm : ∀ u, u ∈ w ↔ u = lA ∨ u = lB ∨ u = lC) : ChainShuffle (brP x) w := by
  refine ⟨hw, fun u => (hm u).trans (inChain_brP u).symm, ?_⟩
  intro l p q hq h
  exfalso
  rcases (inChain_brP _).mp h with h | h | h <;>
    simp only [lA, lB, lC, Prod.mk.injEq, List.append_eq_nil_iff] at h <;> exact hq h.2.2

theorem chainShuffle_perm {x : Nat} (w : List Letter)
    (hw : w = [lA, lB, lC] ∨ w = [lA, lC, lB] ∨ w = [lB, lA, lC] ∨ w = [lC, lB, lA]) :
    ChainShuffle (brP x) w := by
  apply chainShuffle_brP
  · rcases hw with rfl | rfl | rfl | rfl <;> decide
  · intro u
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]

/-- **Remark kproducto, the product side.** In `M_λ × M_μ` the join of the
images `(abc, acb)` of `R` and `(bac, bac)` of `R'` is `(bac, cba)`: it is an
upper bound, and every upper bound in `M_λ × M_μ` lies above it. -/
theorem kproducto_product_join :
    ChainShuffle (brP 0) (word RP (brP 0)) ∧ ChainShuffle (brP 1) (word RP (brP 1)) ∧
    ChainShuffle (brP 0) (word RP' (brP 0)) ∧ ChainShuffle (brP 1) (word RP' (brP 1)) ∧
    ChainShuffle (brP 0) [lB, lA, lC] ∧ ChainShuffle (brP 1) [lC, lB, lA] ∧
    MLe (word RP (brP 0)) [lB, lA, lC] ∧ MLe (word RP' (brP 0)) [lB, lA, lC] ∧
    MLe (word RP (brP 1)) [lC, lB, lA] ∧ MLe (word RP' (brP 1)) [lC, lB, lA] ∧
    ∀ w₁ w₂, ChainShuffle (brP 0) w₁ → ChainShuffle (brP 1) w₂ →
      MLe (word RP (brP 0)) w₁ → MLe (word RP' (brP 0)) w₁ →
      MLe (word RP (brP 1)) w₂ → MLe (word RP' (brP 1)) w₂ →
      MLe [lB, lA, lC] w₁ ∧ MLe [lC, lB, lA] w₂ := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := kproducto_words
  rw [h1, h2, h3, h4]
  refine ⟨chainShuffle_perm _ (by simp), chainShuffle_perm _ (by simp),
    chainShuffle_perm _ (by simp), chainShuffle_perm _ (by simp),
    chainShuffle_perm _ (by simp), chainShuffle_perm _ (by simp),
    by decide, by decide, by decide, by decide, ?_⟩
  intro w₁ w₂ _ hw₂ _ h₁' h₂ h₂'
  -- the inversions used: `(a,b)` (from `R'`) and `(b,c)` (from `R`, branch `μ`)
  have hab₁ : Before w₁ lB lA := (h₁' lA lB ⟨by decide, by decide⟩).2
  have hab₂ : Before w₂ lB lA := (h₂' lA lB ⟨by decide, by decide⟩).2
  have hbc₂ : Before w₂ lC lB := (h₂ lB lC ⟨by decide, by decide⟩).2
  have hac₂ : Before w₂ lC lA := before_trans hw₂.1 hbc₂ hab₂
  constructor
  · apply mle_of_check
    intro u hu u' hu' hlt hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl <;>
      first | exact absurd hlt (by decide) | exact absurd hb (by decide) | exact hab₁
  · apply mle_of_check
    intro u hu u' hu' hlt hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl <;>
      first | exact absurd hlt (by decide) | exact absurd hb (by decide) | exact hab₂ | exact hbc₂ | exact hac₂

/-- The first letter of a branch word does not depend on the branch. -/
theorem word_head_eq {R : Sh} {lam mu : Br} {x y : Letter} {w w' : List Letter}
    (h1 : word R lam = x :: w) (h2 : word R mu = y :: w') : x = y := by
  cases R with
  | leaf => simp [word] at h1
  | node i cs =>
    simp only [word] at h1 h2
    split at h1
    · simp at h1
    · split at h2
      · simp at h2
      · simp only [List.cons.injEq] at h1 h2
        exact h1.1.symm.trans h2.1

/-- **Remark kproducto, the negative claim.** The join `(bac, cba)` in the
product is not in the image: no `Sh` term at all has these branch words, and
the family is not consistent (Prop. kfamilias), since the two words do not
start with the same letter. Hence the image of `Sh(S)` in `∏_λ M_λ` is not a
sublattice. -/
theorem kproducto_not_image :
    (¬ ∃ R : Sh, word R (brP 0) = [lB, lA, lC] ∧ word R (brP 1) = [lC, lB, lA]) ∧
    ∀ F : Br → List Letter, F (brP 0) = [lB, lA, lC] → F (brP 1) = [lC, lB, lA] →
      ¬ Consistent tsP F := by
  have hno : ¬ ∃ R : Sh, word R (brP 0) = [lB, lA, lC] ∧ word R (brP 1) = [lC, lB, lA] :=
    fun ⟨_, h1, h2⟩ => absurd (word_head_eq h1 h2) (by decide)
  refine ⟨hno, fun F hF0 hF1 hc => hno ?_⟩
  obtain ⟨R, hR⟩ := (consistent_iff_word tsP tsP_sf F).mp hc
  exact ⟨R.1, (hR _ (brP_branch 0 (by decide))).trans hF0,
    (hR _ (brP_branch 1 (by decide))).trans hF1⟩

/-- **Remark kproducto, the join in `Sh(S)`.** `cba` (`= R_max`) is an upper
bound of `R` and `R'` for the exchange order, and it is the only one; so it is
the join `R ∨ R'`. Its two branch words are `cba`, strictly above the join
`(bac, cba)` in the product (strictly in `M_λ`). -/
theorem kproducto_join :
    exLe tsP ⟨RP, RP_isSh⟩ ⟨JP, rmax_isSh tsP⟩ ∧ exLe tsP ⟨RP', RP'_isSh⟩ ⟨JP, rmax_isSh tsP⟩ ∧
    (∀ U : ShOf tsP, exLe tsP ⟨RP, RP_isSh⟩ U → exLe tsP ⟨RP', RP'_isSh⟩ U →
      U = ⟨JP, rmax_isSh tsP⟩) ∧
    word JP (brP 0) = [lC, lB, lA] ∧ word JP (brP 1) = [lC, lB, lA] ∧
    MLe [lB, lA, lC] [lC, lB, lA] ∧ ¬ MLe [lC, lB, lA] [lB, lA, lC] ∧
    MLe [lC, lB, lA] [lC, lB, lA] := by
  refine ⟨le_rmax tsP tsP_sf _, le_rmax tsP tsP_sf _, ?_, by decide, by decide, by decide,
    by decide, by decide⟩
  intro U hU hU'
  have hi := (exLe_iff_inv_subset tsP tsP_sf _ U).mp hU
  have hi' := (exLe_iff_inv_subset tsP tsP_sf _ U).mp hU'
  have get : ∀ (V : ShOf tsP) (x : Nat), x < 2 → ∀ u u' : Letter,
      Inv tsP V.1 (brP x, u, u') → Before (word V.1 (brP x)) u' u :=
    fun V x _ u u' h => ((inv_iff_invW V.2 _).mp h).2.2
  have mk : ∀ (V : ShOf tsP) (x : Nat), x < 2 → ∀ u u' : Letter, u.1 < u'.1 →
      Before (word V.1 (brP x)) u' u → Inv tsP V.1 (brP x, u, u') :=
    fun V x hx u u' hlt hb => (inv_iff_invW V.2 _).mpr ⟨brP_branch x hx, hlt, hb⟩
  have e1 := get U 0 (by decide) lA lB (hi' _ (mk _ 0 (by decide) lA lB (by decide) (by decide)))
  have e2 := get U 1 (by decide) lA lB (hi' _ (mk _ 1 (by decide) lA lB (by decide) (by decide)))
  have e3 := get U 1 (by decide) lB lC (hi _ (mk _ 1 (by decide) lB lC (by decide) (by decide)))
  have key : ∀ V ∈ allSh tsP, Before (word V (brP 0)) lB lA → Before (word V (brP 1)) lB lA →
      Before (word V (brP 1)) lC lB → V = JP := by decide
  exact Subtype.ext (key U.1 ((mem_allSh_iff tsP U.1).mpr U.2) e1 e2 e3)

/-! ### Remark kpares: `(L_1, L_1, C_2)`, `R = c(ab|ba)` -/

/-- `S_1 = S_2 = L_1`, `S_3 = C_2` (vertices `a`, `b`, `c`). -/
def tsQ : List PT := [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]]

/-- `R = c(ab|ba)`. -/
def RQ : Sh := .node 2 [.node 0 [.node 1 [.leaf]], .node 1 [.node 0 [.leaf]]]

/-- The two branches (the two inputs of `c`). -/
def brQ (x : Nat) : Br := fun l => if l = 2 then [x] else if l < 2 then [0] else []

/-- Restriction of a branch to the first two trees. -/
def restr2 (lam : Br) : Br := fun l => if l < 2 then lam l else []

/-- Restriction of a branch word to the letters of the first two trees. -/
def first2 (w : List Letter) : List Letter := w.filter (fun u => decide (u.1 < 2))

theorem brQ_branch (x : Nat) (hx : x < 2) : IsBranch tsQ (brQ x) := by
  intro l
  match l with
  | 0 => exact .node (d := .leaf) rfl .leaf
  | 1 => exact .node (d := .leaf) rfl .leaf
  | 2 =>
    show LeafPath (PT.node [.leaf, .leaf]) [x]
    exact .node (d := .leaf) (by rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl) .leaf
  | l + 3 =>
    show LeafPath (tr tsQ (l + 3)) []
    rw [show tr tsQ (l + 3) = .leaf from rfl]
    exact .leaf

/-- **Remark kpares.** `c(ab|ba)` is a shuffle of `(L_1, L_1, C_2)`; its two
branches agree on `S_1` and `S_2`, but `a` comes before `b` in one branch word
and after it in the other. Hence there is no restriction of `R` to `(S_1, S_2)`:
no `Sh` term `Q` (in particular no shuffle of `(S_1, S_2)`) has, for every branch
`λ`, the restriction of `W_λ(R)` to the letters of `S_1, S_2` as its word on the
restricted branch. -/
theorem kpares :
    IsSh tsQ RQ ∧ IsBranch tsQ (brQ 0) ∧ IsBranch tsQ (brQ 1) ∧
    restr2 (brQ 0) = restr2 (brQ 1) ∧
    word RQ (brQ 0) = [lC, lA, lB] ∧ word RQ (brQ 1) = [lC, lB, lA] ∧
    Before (word RQ (brQ 0)) lA lB ∧ Before (word RQ (brQ 1)) lB lA ∧
    ¬ ∃ Q : Sh, ∀ lam, IsBranch tsQ lam → first2 (word RQ lam) = word Q (restr2 lam) := by
  have hr : restr2 (brQ 0) = restr2 (brQ 1) := by
    funext l
    simp only [restr2, brQ]
    split <;> simp_all <;> omega
  refine ⟨(mem_allSh_iff tsQ RQ).mp (mem_of_bex (by decide)), brQ_branch 0 (by decide),
    brQ_branch 1 (by decide), hr, by decide, by decide, by decide, by decide, ?_⟩
  intro ⟨Q, hQ⟩
  have h0 := hQ _ (brQ_branch 0 (by decide))
  have h1 := hQ _ (brQ_branch 1 (by decide))
  rw [hr, ← h1] at h0
  exact absurd h0 (by decide)

end KLattice

/-! # Part II: the error term of Thm. gamma (iii) -/

namespace ShuffleGrowth

/-! ## A. Finite sums and products over `i < m` -/

def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumR f m + f m

def prodR (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prodR f m * f m

theorem sumR_congr {f g : Nat → Nat} : ∀ m, (∀ i, i < m → f i = g i) → sumR f m = sumR g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumR]
    rw [sumR_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem sumR_le {f g : Nat → Nat} : ∀ m, (∀ i, i < m → f i ≤ g i) → sumR f m ≤ sumR g m
  | 0, _ => Nat.le_refl _
  | m + 1, h => by
    simp only [sumR]
    exact Nat.add_le_add (sumR_le m (fun i hi => h i (by omega))) (h m (by omega))

theorem sumR_mul (f : Nat → Nat) (c : Nat) : ∀ m, sumR f m * c = sumR (fun i => f i * c) m
  | 0 => by simp [sumR]
  | m + 1 => by simp only [sumR]; rw [Nat.add_mul, sumR_mul f c m]

theorem sumR_add (f g : Nat → Nat) : ∀ m, sumR (fun i => f i + g i) m = sumR f m + sumR g m
  | 0 => rfl
  | m + 1 => by simp only [sumR]; rw [sumR_add f g m]; omega

theorem sumR_const (c : Nat) : ∀ m, sumR (fun _ => c) m = m * c
  | 0 => by simp [sumR]
  | m + 1 => by simp only [sumR]; rw [sumR_const c m, Nat.succ_mul]

theorem sumR_eq_zero {f : Nat → Nat} : ∀ m, sumR f m = 0 → ∀ i, i < m → f i = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, h, i, hi => by
    simp only [sumR] at h
    by_cases him : i = m
    · subst him; omega
    · exact sumR_eq_zero m (by omega) i (by omega)

/-- Shift: `∑_{i<m+1} f i = f 0 + ∑_{i<m} f (i+1)`. -/
theorem sumR_succ' (f : Nat → Nat) : ∀ m, sumR f (m + 1) = f 0 + sumR (fun i => f (i + 1)) m
  | 0 => by simp [sumR]
  | m + 1 => by
    rw [sumR, sumR_succ' f m, sumR]; omega

theorem prodR_congr {f g : Nat → Nat} : ∀ m, (∀ i, i < m → f i = g i) → prodR f m = prodR g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [prodR]
    rw [prodR_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem prodR_const (c : Nat) : ∀ m, prodR (fun _ => c) m = c ^ m
  | 0 => rfl
  | m + 1 => by simp only [prodR]; rw [prodR_const c m, Nat.pow_succ]

theorem prodR_pos {f : Nat → Nat} : ∀ m, (∀ i, i < m → 0 < f i) → 0 < prodR f m
  | 0, _ => Nat.one_pos
  | m + 1, h => by
    simp only [prodR]
    exact Nat.mul_pos (prodR_pos m (fun i hi => h i (by omega))) (h m (by omega))

/-! ## B. Factorials -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-! ## C. The word model -/

abbrev State := Nat → Nat

/-- Add one occurrence of the letter `i`. -/
def upd (x : State) (i : Nat) : State := fun j => if j = i then x i + 1 else x j

theorem upd_self (x : State) (i : Nat) : upd x i i = x i + 1 := by simp [upd]

theorem upd_ne {x : State} {i j : Nat} (h : j ≠ i) : upd x i j = x j := by simp [upd, h]

/-- Validity of a state: `x b ≤ x a` for every `(a, b) ∈ cs`. -/
def ok (cs : List (Nat × Nat)) (x : State) : Bool := cs.all fun p => decide (x p.2 ≤ x p.1)

theorem ok_iff {cs : List (Nat × Nat)} {x : State} :
    ok cs x = true ↔ ∀ p ∈ cs, x p.2 ≤ x p.1 := by
  simp [ok, List.all_eq_true]

/-- Number of valid paths from `x` to `d` in `f` steps. -/
def paths (cs : List (Nat × Nat)) (m : Nat) : Nat → State → State → Nat
  | 0, _, _ => 1
  | f + 1, x, d => sumR (fun i => if x i < d i ∧ ok cs (upd x i) = true
      then paths cs m f (upd x i) d else 0) m

/-- `e(S, L_n)` in the word model. -/
def e (cs : List (Nat × Nat)) (m n : Nat) : Nat := paths cs m (m * n) (fun _ => 0) (fun _ => n)

/-- The number of words with `k` occurrences of each of `m` letters. -/
def multi (m k : Nat) : Nat := paths [] m (m * k) (fun _ => 0) (fun _ => k)

/-- `∑_{i<m} (d i - x i)`: the number of steps from `x` to `d`. -/
def dist (m : Nat) (x d : State) : Nat := sumR (fun i => d i - x i) m

theorem dist_upd {m : Nat} {x d : State} {i : Nat} (hi : i < m) (hxd : x i < d i) :
    dist m (upd x i) d + 1 = dist m x d := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [dist, sumR] at ih ⊢
    by_cases him : i = m
    · subst him
      rw [sumR_congr i (g := fun j => d j - x j) (fun j hj => by rw [upd_ne (by omega)]),
        upd_self]
      omega
    · have := ih (by omega)
      rw [upd_ne (Ne.symm him)]
      omega

theorem eq_of_dist_zero {m : Nat} {x d : State} (h : dist m x d = 0)
    (hle : ∀ i, i < m → x i ≤ d i) : ∀ i, i < m → x i = d i := by
  intro i hi
  have h1 : d i - x i = 0 := sumR_eq_zero m h i hi
  have := hle i hi
  omega

theorem dist_add {m : Nat} {x y z : State} (hxy : ∀ i, i < m → x i ≤ y i)
    (hyz : ∀ i, i < m → y i ≤ z i) : dist m x z = dist m x y + dist m y z := by
  unfold dist
  rw [← sumR_add]
  exact sumR_congr m (fun i hi => by have := hxy i hi; have := hyz i hi; omega)

theorem ok_congr {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m)
    {x y : State} (h : ∀ i, i < m → x i = y i) : ok cs x = ok cs y := by
  apply Bool.eq_iff_iff.mpr
  rw [ok_iff, ok_iff]
  constructor
  · intro H p hp
    have := H p hp
    rwa [← h p.1 (hcs p hp).1, ← h p.2 (hcs p hp).2]
  · intro H p hp
    have := H p hp
    rwa [h p.1 (hcs p hp).1, h p.2 (hcs p hp).2]

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem ok_nil (x : State) : ok [] x = true := rfl

theorem le_upd (x : State) (i j : Nat) : x j ≤ upd x i j := by
  by_cases h : j = i
  · subst h; rw [upd_self]; omega
  · rw [upd_ne h]; omega

theorem upd_le {m : Nat} {x y : State} {i : Nat} (hxy : ∀ j, j < m → x j ≤ y j) (hi : x i < y i) :
    ∀ j, j < m → upd x i j ≤ y j := by
  intro j hj
  by_cases h : j = i
  · subst h; rw [upd_self]; omega
  · rw [upd_ne h]; exact hxy j hj

theorem prodR_upd {m : Nat} {x d : State} {i : Nat} (hi : i < m) (hxd : x i < d i) :
    prodR (fun j => fact (d j - x j)) m = (d i - x i) * prodR (fun j => fact (d j - upd x i j)) m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prodR]
    by_cases him : i = m
    · subst him
      rw [prodR_congr i (f := fun j => fact (d j - upd x i j)) (g := fun j => fact (d j - x j))
          (fun j hj => by rw [upd_ne (by omega)]),
        upd_self, show d i - x i = (d i - (x i + 1)) + 1 by omega, fact, Nat.mul_left_comm]
    · rw [ih (by omega), upd_ne (Ne.symm him), Nat.mul_assoc]

/-! ## D. Properties of `paths` -/

section paths
variable {cs : List (Nat × Nat)} {m : Nat}

theorem paths_zero (x d : State) : paths cs m 0 x d = 1 := rfl

theorem paths_succ (f : Nat) (x d : State) : paths cs m (f + 1) x d =
    sumR (fun i => if x i < d i ∧ ok cs (upd x i) = true then paths cs m f (upd x i) d else 0) m :=
  rfl

/-- `paths` only depends on the coordinates `< m` of the starting state. -/
theorem paths_congr (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) :
    ∀ (f : Nat) (x x' d : State), (∀ i, i < m → x i = x' i) →
      paths cs m f x d = paths cs m f x' d
  | 0, _, _, _, _ => rfl
  | f + 1, x, x', d, h => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i hi
    have hu : ∀ j, j < m → upd x i j = upd x' i j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [upd_self, upd_self, h j hj]
      · rw [upd_ne hji, upd_ne hji, h j hj]
    rw [ok_congr hcs hu, paths_congr hcs f (upd x i) (upd x' i) d hu, h i hi]

/-- `paths` only depends on the coordinates `< m` of the target. -/
theorem paths_congr_d : ∀ (f : Nat) (x d d' : State), (∀ i, i < m → d i = d' i) →
    paths cs m f x d = paths cs m f x d'
  | 0, _, _, _, _ => rfl
  | f + 1, x, d, d', h => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i hi
    rw [paths_congr_d f (upd x i) d d' h, h i hi]

theorem paths_le_free : ∀ (f : Nat) (x d : State), paths cs m f x d ≤ paths [] m f x d
  | 0, _, _ => Nat.le_refl _
  | f + 1, x, d => by
    rw [paths_succ, paths_succ]
    apply sumR_le m
    intro i _
    by_cases h1 : x i < d i
    · by_cases h2 : ok cs (upd x i) = true
      · rw [ite_t ⟨h1, h2⟩, ite_t ⟨h1, ok_nil _⟩]; exact paths_le_free f _ d
      · rw [ite_f (fun h => h2 h.2)]; exact Nat.zero_le _
    · rw [ite_f (fun h => h1 h.1)]; exact Nat.zero_le _

theorem free_le_pow : ∀ (f : Nat) (x d : State), paths [] m f x d ≤ m ^ f
  | 0, _, _ => Nat.le_refl _
  | f + 1, x, d => by
    rw [paths_succ, Nat.pow_succ, Nat.mul_comm, ← sumR_const]
    apply sumR_le m
    intro i _
    split
    · exact free_le_pow f _ d
    · exact Nat.zero_le _

/-- Concatenation of paths. -/
theorem paths_concat (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) :
    ∀ (f g : Nat) (x y d : State), (∀ i, i < m → x i ≤ y i) → (∀ i, i < m → y i ≤ d i) →
      dist m x y = f → paths cs m f x y * paths cs m g y d ≤ paths cs m (f + g) x d
  | 0, g, x, y, d, hxy, _, hf => by
    rw [paths_zero, Nat.one_mul, Nat.zero_add,
      paths_congr hcs g x y d (eq_of_dist_zero hf hxy)]
    exact Nat.le_refl _
  | f + 1, g, x, y, d, hxy, hyd, hf => by
    rw [show f + 1 + g = (f + g) + 1 by omega, paths_succ, paths_succ, sumR_mul]
    apply sumR_le m
    intro i hi
    by_cases hc : x i < y i ∧ ok cs (upd x i) = true
    · rw [ite_t hc, ite_t ⟨Nat.lt_of_lt_of_le hc.1 (hyd i hi), hc.2⟩]
      apply paths_concat hcs f g (upd x i) y d (upd_le hxy hc.1) hyd
      have := dist_upd (m := m) (d := y) hi hc.1
      omega
    · rw [ite_f hc, Nat.zero_mul]; exact Nat.zero_le _

/-- If every state of the box `[x, d]` is valid, the constraints play no role. -/
theorem paths_box : ∀ (f : Nat) (x d : State), (∀ i, i < m → x i ≤ d i) →
    (∀ z : State, (∀ i, i < m → x i ≤ z i ∧ z i ≤ d i) → ok cs z = true) →
      paths cs m f x d = paths [] m f x d
  | 0, _, _, _, _ => rfl
  | f + 1, x, d, hxd, hbox => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i _
    by_cases hlt : x i < d i
    · have hb' : ∀ z : State, (∀ j, j < m → upd x i j ≤ z j ∧ z j ≤ d j) → ok cs z = true :=
        fun z hz => hbox z (fun j hj => ⟨Nat.le_trans (le_upd x i j) (hz j hj).1, (hz j hj).2⟩)
      have hu := upd_le hxd hlt
      have hz : ok cs (upd x i) = true := hb' _ (fun j hj => ⟨Nat.le_refl _, hu j hj⟩)
      rw [ite_t ⟨hlt, hz⟩, ite_t ⟨hlt, ok_nil _⟩, paths_box f (upd x i) d hu hb']
    · rw [ite_f (fun h => hlt h.1), ite_f (fun h => hlt h.1)]

/-- The unconstrained count is a multinomial coefficient. -/
theorem free_closed : ∀ (f : Nat) (x d : State), (∀ i, i < m → x i ≤ d i) → dist m x d = f →
    paths [] m f x d * prodR (fun i => fact (d i - x i)) m = fact f
  | 0, x, d, hxd, hf => by
    rw [paths_zero, Nat.one_mul, prodR_congr m (g := fun _ => 1) (fun i hi => by
      rw [show d i - x i = 0 by have := eq_of_dist_zero hf hxd i hi; omega]; rfl),
      prodR_const, Nat.one_pow]
    rfl
  | f + 1, x, d, hxd, hf => by
    rw [paths_succ, sumR_mul, sumR_congr m (g := fun i => (d i - x i) * fact f) ?_, ← sumR_mul]
    · show dist m x d * fact f = fact (f + 1)
      rw [hf]; rfl
    · intro i hi
      by_cases hlt : x i < d i
      · rw [ite_t ⟨hlt, ok_nil _⟩, prodR_upd hi hlt, Nat.mul_left_comm,
          free_closed f (upd x i) d (upd_le hxd hlt)
            (by have := dist_upd (m := m) (d := d) hi hlt; omega)]
      · rw [ite_f (fun h => hlt h.1), Nat.zero_mul, show d i - x i = 0 by omega, Nat.zero_mul]

theorem free_pos {f : Nat} {x d : State} (hxd : ∀ i, i < m → x i ≤ d i) (hf : dist m x d = f) :
    0 < paths [] m f x d := by
  have h := free_closed f x d hxd hf
  have h1 := fact_pos f
  rw [← h] at h1
  exact Nat.pos_of_mul_pos_right h1

theorem dist_const (a b : Nat) : dist m (fun _ => a) (fun _ => b) = m * (b - a) :=
  sumR_const (b - a) m

theorem multi_closed (k : Nat) : multi m k * fact k ^ m = fact (m * k) := by
  have h := free_closed (m := m) (m * k) (fun _ => 0) (fun _ => k) (fun _ _ => Nat.zero_le _)
    (by rw [dist_const, Nat.sub_zero])
  rw [prodR_const] at h
  exact h

theorem multi_pos (k : Nat) : 0 < multi m k :=
  free_pos (fun _ _ => Nat.zero_le _) (by rw [dist_const, Nat.sub_zero])

/-- Upper bound: `e(S, L_n) ≤ m^(m n)`. -/
theorem e_upper (n : Nat) : e cs m n ≤ m ^ (m * n) :=
  Nat.le_trans (paths_le_free _ _ _) (free_le_pow _ _ _)

/-- Upper bound: `e(S, L_n) ≤ (m n)! / (n!)^m`. -/
theorem e_upper_multinomial (n : Nat) : e cs m n * fact n ^ m ≤ fact (m * n) := by
  rw [← multi_closed (m := m) n]
  exact Nat.mul_le_mul_right _ (paths_le_free _ _ _)

/-! ### Translation invariance and supermultiplicativity -/

theorem upd_shift (x : State) (c i : Nat) :
    upd (fun j => x j + c) i = fun j => upd x i j + c := by
  funext j
  by_cases h : j = i
  · subst h; rw [upd_self, upd_self]; omega
  · rw [upd_ne h, upd_ne h]

theorem ok_shift (y : State) (c : Nat) : ok cs (fun j => y j + c) = ok cs y := by
  apply Bool.eq_iff_iff.mpr
  rw [ok_iff, ok_iff]
  constructor
  · intro H p hp; have := H p hp; omega
  · intro H p hp; have := H p hp; omega

theorem paths_shift (c : Nat) : ∀ (f : Nat) (x d : State),
    paths cs m f (fun i => x i + c) (fun i => d i + c) = paths cs m f x d
  | 0, _, _ => rfl
  | f + 1, x, d => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i _
    rw [upd_shift, ok_shift, paths_shift c f (upd x i) d]
    by_cases h : x i < d i
    · simp only [Nat.add_lt_add_iff_right, h]
    · simp only [Nat.add_lt_add_iff_right, h]

/-- `e(S, L_a) e(S, L_b) ≤ e(S, L_{a+b})` (paper, Prop. `prop:cadenasgen`(iv)). -/
theorem e_superadd (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (a b : Nat) :
    e cs m a * e cs m b ≤ e cs m (a + b) := by
  have h := paths_concat (cs := cs) hcs (m * a) (m * b) (fun _ => 0) (fun _ => a) (fun _ => a + b)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_add_right _ _) (by rw [dist_const, Nat.sub_zero])
  have hs := paths_shift (cs := cs) (m := m) a (m * b) (fun _ => 0) (fun _ => b)
  simp only [Nat.zero_add] at hs
  rw [show (fun _ : Nat => b + a) = (fun _ : Nat => a + b) by funext; omega] at hs
  unfold e
  rw [← hs, Nat.mul_add]
  exact h

/-! ### Chains of boxes -/

theorem chain_mono (s : Nat → State) (hmono : ∀ j i, i < m → s j i ≤ s (j + 1) i) :
    ∀ J i, i < m → s 0 i ≤ s J i
  | 0, _, _ => Nat.le_refl _
  | J + 1, i, hi => Nat.le_trans (chain_mono s hmono J i hi) (hmono J i hi)

theorem paths_chain (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (s : Nat → State)
    (hmono : ∀ j i, i < m → s j i ≤ s (j + 1) i) : ∀ J,
    prodR (fun j => paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1))) J ≤
      paths cs m (dist m (s 0) (s J)) (s 0) (s J)
  | 0 => by
    have : dist m (s 0) (s 0) = 0 := by
      unfold dist
      rw [sumR_congr m (g := fun _ => 0) (fun i _ => Nat.sub_self _), sumR_const, Nat.mul_zero]
    rw [this]; exact Nat.le_refl _
  | J + 1 => by
    have h0J := chain_mono s hmono J
    rw [prodR, dist_add (m := m) h0J (hmono J)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (paths_chain hcs s hmono J))
      (paths_concat hcs _ _ _ _ _ h0J (hmono J) rfl)

/-! ### The staircase -/

/-- `s_j(i) = k · min(L, j + h(i) - D)`: the letter `i` starts moving at time
`D - h(i)`, by `k` per box, until it reaches `k L`. -/
def stair (k L D : Nat) (h : Nat → Nat) (j : Nat) : State := fun i => k * min L (j + h i - D)

theorem stair_mono (k L D : Nat) (h : Nat → Nat) (j i : Nat) :
    stair k L D h j i ≤ stair k L D h (j + 1) i :=
  Nat.mul_le_mul_left k (by omega)

theorem stair_zero (k L D : Nat) (h : Nat → Nat) (hD : ∀ i, h i ≤ D) :
    stair k L D h 0 = fun _ => 0 := by
  funext i
  have := hD i
  simp only [stair, show min L (0 + h i - D) = 0 by omega, Nat.mul_zero]

theorem stair_top (k L D : Nat) (h : Nat → Nat) (i : Nat) :
    stair k L D h (L + D) i = k * L := by
  simp only [stair, show min L (L + D + h i - D) = L by omega]

/-- Every state between two consecutive steps of the staircase is valid. -/
theorem stair_box (k L D : Nat) (h : Nat → Nat) (hh : ∀ p ∈ cs, h p.2 < h p.1) (j : Nat)
    (z : State) (hz : ∀ i, i < m → stair k L D h j i ≤ z i ∧ z i ≤ stair k L D h (j + 1) i)
    (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) : ok cs z = true := by
  rw [ok_iff]
  intro p hp
  have h1 := (hz p.2 (hcs p hp).2).2
  have h2 := (hz p.1 (hcs p hp).1).1
  have h3 : stair k L D h (j + 1) p.2 ≤ stair k L D h j p.1 :=
    Nat.mul_le_mul_left k (by have := hh p hp; omega)
  omega

/-- In the boxes `D ≤ j < L` every letter moves by exactly `k`. -/
theorem stair_full (k L D : Nat) (h : Nat → Nat) (hD : ∀ i, h i ≤ D) (j : Nat) (hj1 : D ≤ j)
    (hj2 : j < L) (i : Nat) : stair k L D h (j + 1) i - stair k L D h j i = k := by
  simp only [stair]
  rw [show min L (j + 1 + h i - D) = min L (j + h i - D) + 1 by have := hD i; omega,
    Nat.mul_succ]
  omega

/-- `∏_{j<J} g j ≥ M^N` if `g ≥ 1` and `g = M` on `[D, D+N)`. -/
theorem pow_le_prodR (g : Nat → Nat) (M D N : Nat) (h1 : ∀ j, 1 ≤ g j)
    (h2 : ∀ j, D ≤ j → j < D + N → g j = M) : ∀ J, M ^ (min J (D + N) - D) ≤ prodR g J
  | 0 => by simp [prodR]
  | J + 1 => by
    have ih := pow_le_prodR g M D N h1 h2 J
    rw [prodR]
    by_cases hJ : D ≤ J ∧ J < D + N
    · rw [show min (J + 1) (D + N) - D = min J (D + N) - D + 1 by omega, Nat.pow_succ,
        h2 J hJ.1 hJ.2]
      exact Nat.mul_le_mul_right _ ih
    · rw [show min (J + 1) (D + N) - D = min J (D + N) - D by omega, ← Nat.mul_one (M ^ _)]
      exact Nat.mul_le_mul ih (h1 J)

/-- **Lower bound (staircase construction).** If `h` is a strict grading of the
constraints bounded by `D`, then `e(S, L_{k(N+D)}) ≥ multi(m,k)^N`. -/
theorem growth_lower (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (k N : Nat) :
    multi m k ^ N ≤ e cs m (k * (N + D)) := by
  let L := N + D
  let s := stair k L D h
  have hmono : ∀ j i, i < m → s j i ≤ s (j + 1) i := fun j i _ => stair_mono k L D h j i
  -- every box count is the unconstrained one
  have hbox : ∀ j, paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) =
      paths [] m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) := fun j =>
    paths_box _ _ _ (hmono j) (fun z hz => stair_box k L D h hh j z hz hcs)
  have hg1 : ∀ j, 1 ≤ paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) := fun j => by
    rw [hbox j]; exact free_pos (hmono j) rfl
  have hg2 : ∀ j, D ≤ j → j < D + N →
      paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) = multi m k := fun j hj1 hj2 => by
    have hfull : ∀ i, s (j + 1) i - s j i = k := stair_full k L D h hD j hj1 (by omega)
    have hd : dist m (s j) (s (j + 1)) = m * k := by
      unfold dist; rw [sumR_congr m (g := fun _ => k) (fun i _ => hfull i), sumR_const]
    rw [hbox j]
    have h1 := free_closed (m := m) _ (s j) (s (j + 1)) (hmono j) rfl
    rw [prodR_congr m (g := fun _ => fact k) (fun i _ => by rw [hfull i]), prodR_const, hd,
      ← multi_closed (m := m) k] at h1
    rw [hd]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (fact_pos k)) h1
  have hprod := pow_le_prodR _ (multi m k) D N hg1 hg2 (L + D)
  rw [show min (L + D) (D + N) - D = N by omega] at hprod
  have hchain := paths_chain hcs s hmono (L + D)
  have hd : dist m (s 0) (s (L + D)) = m * (k * L) := by
    unfold dist
    rw [sumR_congr m (g := fun _ => k * L) (fun i _ => by
      show stair k L D h (L + D) i - stair k L D h 0 i = k * L
      rw [stair_top, stair_zero k L D h hD]; rfl), sumR_const]
  rw [hd, show s 0 = (fun _ => 0) from stair_zero k L D h hD,
    paths_congr_d _ _ _ (fun _ => k * L) (fun i _ => stair_top k L D h i)] at hchain
  exact Nat.le_trans hprod hchain

end paths

/-! ## E. The binomial theorem and the maximal term -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, i + 1 => choose n i + choose n (i + 1)

theorem choose_eq_zero : ∀ n i, n < i → choose n i = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i + 1, h => by
    rw [choose, choose_eq_zero n i (by omega), choose_eq_zero n (i + 1) (by omega)]

theorem choose_mul_fact : ∀ n i, i ≤ n → choose n i * fact i * fact (n - i) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, i + 1, h => by
    rw [choose, show n + 1 - (i + 1) = n - i by omega]
    by_cases hin : i = n
    · subst hin
      rw [choose_eq_zero i (i + 1) (by omega), Nat.add_zero]
      have hc : choose i i * fact i = fact i := by
        have := choose_mul_fact i i (Nat.le_refl i)
        rw [Nat.sub_self, show fact 0 = 1 from rfl, Nat.mul_one] at this
        exact this
      rw [Nat.sub_self]
      show choose i i * ((i + 1) * fact i) * fact 0 = (i + 1) * fact i
      rw [show fact 0 = 1 from rfl, Nat.mul_one, Nat.mul_left_comm, hc]
    · have e1 := choose_mul_fact n i (by omega)
      have e2 := choose_mul_fact n (i + 1) (by omega)
      obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
      rw [ht, fact] at e1
      rw [show n - (i + 1) = t by omega, fact] at e2
      rw [ht, fact, fact]
      show _ = (n + 1) * fact n
      rw [show n + 1 = (i + 1) + (t + 1) by omega, Nat.add_mul]
      calc (choose n i * ((i + 1) * fact i) + choose n (i + 1) * ((i + 1) * fact i)) *
              ((t + 1) * fact t)
          = (i + 1) * (choose n i * fact i * ((t + 1) * fact t)) +
              (t + 1) * (choose n (i + 1) * ((i + 1) * fact i) * fact t) := by grind
        _ = (i + 1 + (t + 1)) * fact n := by rw [e1, e2, ← Nat.add_mul]

theorem choose_succ_mul (n i : Nat) : choose n (i + 1) * (i + 1) = choose n i * (n - i) := by
  by_cases h : i < n
  · have e1 := choose_mul_fact n i (by omega)
    have e2 := choose_mul_fact n (i + 1) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
    rw [ht, fact] at e1
    rw [show n - (i + 1) = t by omega, fact] at e2
    rw [ht]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos i) (fact_pos t))
    rw [← e2] at e1
    grind
  · rw [choose_eq_zero n (i + 1) (by omega), show n - i = 0 by omega, Nat.zero_mul, Nat.mul_zero]

/-- The binomial theorem: `∑_{i ≤ n} C(n,i) j^(n-i) = (j+1)^n`. -/
theorem binomial (j : Nat) : ∀ n, sumR (fun i => choose n i * j ^ (n - i)) (n + 1) = (j + 1) ^ n
  | 0 => by simp [sumR, choose]
  | n + 1 => by
    have ih := binomial j n
    rw [sumR_succ', sumR_congr (n + 1)
      (g := fun i => choose n i * j ^ (n - i) + choose n (i + 1) * j ^ (n - i))
      (fun i _ => by
        simp only [choose, show n + 1 - (i + 1) = n - i by omega]; rw [Nat.add_mul]),
      sumR_add, ih, sumR, choose_eq_zero n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    have hj : (j + 1) ^ n * j = j ^ (n + 1) + sumR (fun i => choose n (i + 1) * j ^ (n - i)) n := by
      rw [← ih, sumR_mul, sumR_succ']
      simp only [choose, Nat.sub_zero, Nat.one_mul, Nat.pow_succ]
      congr 1
      apply sumR_congr n
      intro i hi
      rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one, show n - (i + 1) + 1 = n - i by omega]
    rw [Nat.pow_succ, Nat.mul_succ, hj]
    simp only [choose, Nat.sub_zero, Nat.one_mul]
    omega

/-- The `i`-th term of `(j+1)^N = ∑ C(N,i) j^(N-i)`. -/
def term (N j i : Nat) : Nat := choose N i * j ^ (N - i)

theorem term_ratio (N j i : Nat) (hi : i < N) :
    term N j (i + 1) * (j * (i + 1)) = term N j i * (N - i) := by
  unfold term
  have hp : j ^ (N - (i + 1)) * j = j ^ (N - i) := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hc := choose_succ_mul N i
  generalize choose N (i + 1) = c1 at *
  generalize choose N i = c0 at *
  generalize N - i = r at *
  rw [← hp]
  calc c1 * j ^ (N - (i + 1)) * (j * (i + 1)) = (c1 * (i + 1)) * (j ^ (N - (i + 1)) * j) := by
        grind
    _ = (c0 * r) * (j ^ (N - (i + 1)) * j) := by rw [hc]
    _ = c0 * (j ^ (N - (i + 1)) * j) * r := by grind

theorem term_up {N j k i : Nat} (hj : 1 ≤ j) (hN : N = (j + 1) * k) (hik : i < k) :
    term N j i ≤ term N j (i + 1) := by
  have h1 : j * (i + 1) ≤ j * k := Nat.mul_le_mul_left j hik
  have h2 : (j + 1) * k = j * k + k := Nat.succ_mul j k
  have hpos : 0 < j * (i + 1) := Nat.mul_pos hj (Nat.succ_pos i)
  have hr := term_ratio N j i (by omega)
  have hle : j * (i + 1) ≤ N - i := by
    generalize j * k = a at *; generalize j * (i + 1) = b at *; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [hr]
  exact Nat.mul_le_mul_left _ hle

theorem term_down {N j k i : Nat} (hN : N = (j + 1) * k) (hki : k ≤ i) (hiN : i < N) :
    term N j (i + 1) ≤ term N j i := by
  have h1 : j * k ≤ j * (i + 1) := Nat.mul_le_mul_left j (by omega)
  have h2 : (j + 1) * k = j * k + k := Nat.succ_mul j k
  have hr := term_ratio N j i hiN
  have hle : N - i ≤ j * (i + 1) := by
    generalize j * k = a at *; generalize j * (i + 1) = b at *; omega
  by_cases hj : j = 0
  · subst hj
    unfold term
    rw [Nat.zero_pow (by omega), Nat.mul_zero]; exact Nat.zero_le _
  · have hpos : 0 < j * (i + 1) := Nat.mul_pos (by omega) (Nat.succ_pos i)
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [hr]
    exact Nat.mul_le_mul_left _ hle

/-- The maximal term is the `k`-th one when `N = (j+1) k`. -/
theorem term_le_max {N j k : Nat} (hj : 1 ≤ j) (hN : N = (j + 1) * k) :
    ∀ i, i ≤ N → term N j i ≤ term N j k := by
  have hkN : k ≤ N := by rw [hN, Nat.succ_mul]; omega
  have up : ∀ d i, i + d = k → term N j i ≤ term N j k := by
    intro d
    induction d with
    | zero => intro i h; rw [show i = k by omega]; exact Nat.le_refl _
    | succ d ih =>
      intro i h
      exact Nat.le_trans (term_up hj hN (by omega)) (ih (i + 1) (by omega))
  have down : ∀ i, k ≤ i → i ≤ N → term N j i ≤ term N j k := by
    intro i
    induction i with
    | zero => intro h _; rw [show k = 0 by omega]; exact Nat.le_refl _
    | succ i ih =>
      intro h1 h2
      by_cases hk : k = i + 1
      · rw [hk]; exact Nat.le_refl _
      · exact Nat.le_trans (term_down hN (by omega) (by omega)) (ih (by omega) (by omega))
  intro i hi
  by_cases h : i ≤ k
  · exact up (k - i) i (by omega)
  · exact down i (by omega) hi

/-- `(j+1)^((j+1)k) k! (jk)! ≤ ((j+1)k+1) ((j+1)k)! j^(jk)`. -/
theorem binom_step (j k : Nat) (hj : 1 ≤ j) :
    (j + 1) ^ ((j + 1) * k) * fact k * fact (j * k) ≤
      ((j + 1) * k + 1) * fact ((j + 1) * k) * j ^ (j * k) := by
  have hNk : (j + 1) * k - k = j * k := by rw [Nat.succ_mul]; omega
  have hkN : k ≤ (j + 1) * k := by rw [Nat.succ_mul]; omega
  have hmax : (j + 1) ^ ((j + 1) * k) ≤ ((j + 1) * k + 1) * term ((j + 1) * k) j k := by
    rw [← binomial j ((j + 1) * k), ← sumR_const (term ((j + 1) * k) j k) ((j + 1) * k + 1)]
    exact sumR_le _ (fun i hi => term_le_max hj rfl i (by omega))
  have hc := choose_mul_fact ((j + 1) * k) k hkN
  rw [hNk] at hc
  calc (j + 1) ^ ((j + 1) * k) * fact k * fact (j * k)
      ≤ ((j + 1) * k + 1) * term ((j + 1) * k) j k * fact k * fact (j * k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmax)
    _ = ((j + 1) * k + 1) * (choose ((j + 1) * k) k * fact k * fact (j * k)) * j ^ (j * k) := by
        unfold term; rw [hNk]; grind
    _ = ((j + 1) * k + 1) * fact ((j + 1) * k) * j ^ (j * k) := by rw [hc]

/-- `m^(mk) (k!)^m ≤ (mk+1)^(m-1) (mk)!`. -/
theorem pow_fact_le (k : Nat) : ∀ m, 1 ≤ m → m ^ (m * k) * fact k ^ m ≤ (m * k + 1) ^ (m - 1) * fact (m * k)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_fact_le k (m + 1) (by omega)
    have hb := binom_step (m + 1) k (by omega)
    have hq : ((m + 1) * k + 1) ^ m ≤ ((m + 2) * k + 1) ^ m :=
      Nat.pow_le_pow_left (by have := Nat.mul_le_mul_right k (show m + 1 ≤ m + 2 by omega); omega) m
    have hX := fact_pos ((m + 1) * k)
    rw [show m + 1 - 1 = m by omega] at ih
    rw [show m + 2 - 1 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega] at *
    generalize (m + 2) ^ ((m + 2) * k) = A at *
    generalize fact k = F at *
    generalize fact ((m + 1) * k) = X at *
    generalize (m + 2) * k + 1 = B at *
    generalize fact ((m + 2) * k) = Y at *
    generalize (m + 1) ^ ((m + 1) * k) = W at *
    generalize ((m + 1) * k + 1) ^ m = Q at *
    apply Nat.le_of_mul_le_mul_right _ hX
    calc A * F ^ (m + 2) * X = (A * F * X) * F ^ (m + 1) := by rw [Nat.pow_succ]; grind
      _ ≤ (B * Y * W) * F ^ (m + 1) := Nat.mul_le_mul_right _ hb
      _ = B * Y * (W * F ^ (m + 1)) := by grind
      _ ≤ B * Y * (Q * X) := Nat.mul_le_mul_left _ ih
      _ ≤ B * Y * (B ^ m * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
      _ = B ^ (m + 1) * Y * X := by rw [Nat.pow_succ]; grind

/-- `m^(mk) ≤ (mk+1)^(m-1) · multi(m,k)`: `multi(m,k)^{1/k} → m^m`. -/
theorem pow_le_multi (m k : Nat) (hm : 1 ≤ m) : m ^ (m * k) ≤ (m * k + 1) ^ (m - 1) * multi m k := by
  have h := pow_fact_le k m hm
  rw [← multi_closed (m := m) k, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (fact_pos k))

/-! ## F. Main theorem -/

/-- **`γ(S) = n_S^{n_S}` in integer form.** For every strictly graded constraint
system and all `k, N`: `m^(mkN) ≤ (mk+1)^((m-1)N) · e(S, L_{k(N+D)})`. -/
theorem growth_lower_pow {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m)
    (h : Nat → Nat) (D : Nat) (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m)
    (k N : Nat) : m ^ (m * k * N) ≤ (m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + D)) :=
  calc m ^ (m * k * N) = (m ^ (m * k)) ^ N := Nat.pow_mul _ _ _
    _ ≤ ((m * k + 1) ^ (m - 1) * multi m k) ^ N := Nat.pow_le_pow_left (pow_le_multi m k hm) N
    _ = (m * k + 1) ^ ((m - 1) * N) * multi m k ^ N := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ (m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + D)) :=
        Nat.mul_le_mul_left _ (growth_lower hcs h D hD hh k N)

/-- Naturally labelled posets (`a < b` for every constraint `(a, b)`; e.g. the
pairs `(parent, child)` of a tree with its vertices in preorder): take
`h i = m - i`, `D = m`. -/
theorem growth_natural {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < p.2 ∧ p.2 < m)
    (hm : 1 ≤ m) (k N : Nat) :
    m ^ (m * k * N) ≤ (m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + m)) :=
  growth_lower_pow (fun p hp => by have := hcs p hp; omega) (fun i => m - i) m
    (fun i => Nat.sub_le m i) (fun p hp => by have := hcs p hp; omega) hm k N


/-! ## G (new in `ShuffleRemarks.lean`): the error term in Thm. gamma (iii)

The paper states `e(S, L_n) = n_S^{n_S n - O(√n log n)}`, with the constant
depending on `n_S` and `Δ_S`. In the word model (`m = n_S`, `D = Δ_S`, `cs`
the ancestor–descendant pairs and `h i = Δ_S - depth(i)`; see the header) this
is `gamma_error` below, with the explicit defect
`errE m D n = m (⌊√n⌋ + 2) (2D + 1 + ⌈log_m (mn+1)⌉)`. -/

section errorTerm
variable {cs : List (Nat × Nat)} {m : Nat}

/-- Copied from `ShuffleLimits.lean`: `e(S, L_n) ≥ 1` for `n ≥ D` (staircase
with `k = 1`). -/
theorem e_pos (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (r : Nat) (hr : D ≤ r) :
    1 ≤ e cs m r := by
  have := growth_lower hcs h D hD hh 1 (r - D)
  rw [Nat.one_mul, Nat.sub_add_cancel hr] at this
  exact Nat.le_trans (Nat.pow_pos (multi_pos (m := m) 1)) this

/-- **Blocks of length `k`.** For all `k ≥ 1` and `n ≥ D`,
`m^(mn) ≤ m^(m(2D+1)k) · (mk+1)^((m-1)⌊n/k⌋) · e(S, L_n)`: `growth_lower_pow`
with `N = ⌊n/k⌋ - 2D` blocks, and a remainder `kD + (n mod k) ≥ D` absorbed by
`e_superadd` and `e_pos`. -/
theorem e_blocks (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m) (k n : Nat)
    (hk : 1 ≤ k) (hn : D ≤ n) :
    m ^ (m * n) ≤ m ^ (m * (2 * D + 1) * k) * (m * k + 1) ^ ((m - 1) * (n / k)) * e cs m n := by
  have hdiv := Nat.div_add_mod n k
  have hmod := Nat.mod_lt n (by omega : k > 0)
  generalize n / k = q at hdiv ⊢
  generalize n % k = r at hdiv hmod
  have hepos : 1 ≤ e cs m n := e_pos hcs h D hD hh n hn
  have hQ : 1 ≤ (m * k + 1) ^ ((m - 1) * q) := Nat.pow_pos (by omega)
  have hkD : D ≤ k * D := Nat.le_mul_of_pos_left D hk
  by_cases hq : 2 * D ≤ q
  · obtain ⟨N, rfl⟩ : ∃ N, q = N + 2 * D := ⟨q - 2 * D, by omega⟩
    have hsplit : n = k * (N + D) + (k * D + r) := by
      rw [← hdiv, Nat.mul_add, Nat.mul_add, Nat.two_mul, Nat.mul_add]; omega
    have hg := growth_lower_pow hcs h D hD hh hm k N
    have hrest : 1 ≤ e cs m (k * D + r) := e_pos hcs h D hD hh _ (by omega)
    have hblk : e cs m (k * (N + D)) ≤ e cs m n := by
      have := e_superadd hcs (k * (N + D)) (k * D + r)
      rw [← hsplit] at this
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ hrest) this
    have hexp : m * n = m * k * N + m * (2 * (k * D) + r) := by
      rw [hsplit]; simp only [Nat.mul_add, Nat.two_mul, Nat.mul_assoc]; omega
    have hle : m * (2 * (k * D) + r) ≤ m * (2 * D + 1) * k := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm D k]; omega
    have hN : (m * k + 1) ^ ((m - 1) * N) ≤ (m * k + 1) ^ ((m - 1) * (N + 2 * D)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
    calc m ^ (m * n) = m ^ (m * k * N) * m ^ (m * (2 * (k * D) + r)) := by
          rw [hexp, Nat.pow_add]
      _ ≤ ((m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + D))) * m ^ (m * (2 * D + 1) * k) :=
          Nat.mul_le_mul hg (Nat.pow_le_pow_right hm hle)
      _ ≤ ((m * k + 1) ^ ((m - 1) * (N + 2 * D)) * e cs m n) * m ^ (m * (2 * D + 1) * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hblk)
      _ = _ := by rw [Nat.mul_comm]; exact (Nat.mul_assoc _ _ _).symm
  · have hlt : n ≤ (2 * D + 1) * k := by
      rw [← hdiv, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ k]
      have : k * q ≤ k * (2 * D) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc m ^ (m * n) ≤ m ^ (m * (2 * D + 1) * k) := by
          rw [Nat.mul_assoc]; exact Nat.pow_le_pow_right hm (Nat.mul_le_mul_left _ hlt)
      _ ≤ m ^ (m * (2 * D + 1) * k) * (m * k + 1) ^ ((m - 1) * q) * e cs m n := by
          exact Nat.le_trans (Nat.le_mul_of_pos_right _ hQ) (Nat.le_mul_of_pos_right _ hepos)

/-- **`k = ⌊√n⌋`.** For `n ≥ max(1, D)`:
`m^(mn) ≤ m^(m(2D+1)⌊√n⌋) · (mn+1)^((m-1)(⌊√n⌋+2)) · e(S, L_n)`. -/
theorem e_sqrt (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m) (n : Nat)
    (hn1 : 1 ≤ n) (hn : D ≤ n) :
    m ^ (m * n) ≤ m ^ (m * (2 * D + 1) * Nat.sqrt n) *
      (m * n + 1) ^ ((m - 1) * (Nat.sqrt n + 2)) * e cs m n := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  generalize Nat.sqrt n = s at h1 h2 ⊢
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp at h2; omega
    · exact hs
  have hsn : s ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left s hs) h1
  have hdiv : n / s ≤ s + 2 := by
    apply Nat.div_le_of_le_mul
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h2
    rw [Nat.mul_add]; omega
  refine Nat.le_trans (e_blocks hcs h D hD hh hm s n hs hn) ?_
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.pow_le_pow_left (by have := Nat.mul_le_mul_left m hsn; omega) _)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hdiv))

/-- `⌈log_b x⌉`, by search with fuel `x`. -/
def clogAux (b x : Nat) : Nat → Nat → Nat
  | 0, l => l
  | f + 1, l => if x ≤ b ^ l then l else clogAux b x f (l + 1)

def clog (b x : Nat) : Nat := clogAux b x x 0

theorem clogAux_le (b x : Nat) : ∀ f l, x ≤ b ^ (l + f) → x ≤ b ^ clogAux b x f l
  | 0, _, h => h
  | f + 1, l, h => by
    simp only [clogAux]
    split
    · assumption
    · exact clogAux_le b x f (l + 1) (by rwa [show l + 1 + f = l + (f + 1) by omega])

theorem clogAux_min (b x : Nat) : ∀ f l, (∀ j, j < l → b ^ j < x) →
    ∀ j, j < clogAux b x f l → b ^ j < x
  | 0, _, h => h
  | f + 1, l, h => by
    simp only [clogAux]
    split
    · exact h
    · rename_i hx
      exact clogAux_min b x f (l + 1) (fun j hj => by
        rcases Nat.lt_or_ge j l with hj' | hj'
        · exact h j hj'
        · rw [show j = l by omega]; omega)

/-- `clog b x` is the least `ℓ` with `x ≤ b^ℓ`, i.e. `⌈log_b x⌉`. -/
theorem clog_spec {b : Nat} (hb : 2 ≤ b) (x : Nat) :
    x ≤ b ^ clog b x ∧ ∀ j, j < clog b x → b ^ j < x :=
  ⟨clogAux_le b x x 0 (by
      rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb x)),
    clogAux_min b x x 0 (fun _ hj => absurd hj (Nat.not_lt_zero _))⟩

/-- The explicit defect: `errE m D n = m (⌊√n⌋ + 2) (2D + 1 + ⌈log_m (mn+1)⌉)`,
which is `O(√n log n)` with constant depending on `m = n_S` and `D = Δ_S`. -/
def errE (m D n : Nat) : Nat := m * (Nat.sqrt n + 2) * (2 * D + 1 + clog m (m * n + 1))

/-- **Thm. gamma (iii) with its error term, multiplicative form.** -/
theorem e_lower_errE (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 2 ≤ m) (n : Nat)
    (hn1 : 1 ≤ n) (hn : D ≤ n) :
    m ^ (m * n) ≤ m ^ errE m D n * e cs m n := by
  refine Nat.le_trans (e_sqrt hcs h D hD hh (by omega) n hn1 hn) (Nat.mul_le_mul_right _ ?_)
  have hl := (clog_spec hm (m * n + 1)).1
  unfold errE
  generalize clog m (m * n + 1) = l at hl ⊢
  generalize Nat.sqrt n = s
  have hB : (m * n + 1) ^ ((m - 1) * (s + 2)) ≤ m ^ (l * ((m - 1) * (s + 2))) := by
    exact Nat.le_trans (Nat.pow_le_pow_left hl _) (Nat.le_of_eq (Nat.pow_mul _ _ _).symm)
  refine Nat.le_trans (Nat.mul_le_mul_left _ hB) ?_
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have hA : m * (2 * D + 1) * s ≤ m * (s + 2) * (2 * D + 1) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 * D + 1) s]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hB' : l * ((m - 1) * (s + 2)) ≤ m * (s + 2) * l := by
    rw [Nat.mul_comm l]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have : m * (s + 2) * (2 * D + 1 + l) = m * (s + 2) * (2 * D + 1) + m * (s + 2) * l :=
    Nat.mul_add _ _ _
  omega

/-- **Thm. gamma (iii) with its error term:**
`n_S^{n_S n - errE} ≤ e(S, L_n) ≤ n_S^{n_S n}` for `n ≥ max(1, Δ_S)`, with
`errE m D n = m (⌊√n⌋ + 2) (2D + 1 + ⌈log_m (mn+1)⌉) = O(√n log n)`. -/
theorem gamma_error (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 2 ≤ m) (n : Nat)
    (hn1 : 1 ≤ n) (hn : D ≤ n) :
    m ^ (m * n - errE m D n) ≤ e cs m n ∧ e cs m n ≤ m ^ (m * n) := by
  refine ⟨?_, e_upper n⟩
  have hl := e_lower_errE hcs h D hD hh hm n hn1 hn
  by_cases hE : errE m D n ≤ m * n
  · have hpos : 0 < m ^ errE m D n := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← Nat.pow_add, Nat.add_sub_cancel' hE]
    exact hl
  · rw [show m * n - errE m D n = 0 by omega, Nat.pow_zero]
    exact e_pos hcs h D hD hh n hn

end errorTerm


/-! ## H. Examples (`St_2`: `m = 3`, `D = 1`; the bound is non-trivial once `errE < mn`) -/

example : e [(0, 1), (0, 2)] 3 3 = 192 ∧ 3 ^ (3 * 3 - errE 3 1 3) ≤ 192 := by native_decide
example : errE 3 1 1000 = 1089 ∧ errE 3 1 10000 = 3978 := by native_decide

end ShuffleGrowth
