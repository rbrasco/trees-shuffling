import ShuffleKOrder
import ShuffleLimits

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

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

/-! ## Part 3 (new in `ShuffleKOrder.lean`): covers, minimum, maximum, reversal, meet -/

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

instance instDecidableEqSh : DecidableEq Sh := shDecEq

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

instance instDecidableBefore (w : List Letter) (x y : Letter) : Decidable (Before w x y) :=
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

instance instDecidableMLe (w w' : List Letter) : Decidable (MLe w w') :=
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

section

/-! ## G (new in `ShuffleRemarks.lean`): the error term in Thm. gamma (iii)

The paper states `e(S, L_n) = n_S^{n_S n - O(√n log n)}`, with the constant
depending on `n_S` and `Δ_S`. In the word model (`m = n_S`, `D = Δ_S`, `cs`
the ancestor–descendant pairs and `h i = Δ_S - depth(i)`; see the header) this
is `gamma_error` below, with the explicit defect
`errE m D n = m (⌊√n⌋ + 2) (2D + 1 + ⌈log_m (mn+1)⌉)`. -/

section errorTerm
variable {cs : List (Nat × Nat)} {m : Nat}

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

end
