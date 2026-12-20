import ShuffleKOrder

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# The exchange order on k-fold shuffles of linear trees: the multinomial lattice
(Lean 4 core, no Mathlib)

Standalone. Parts 1–3 are copied literally from `ShuffleKOrder.lean` (which
copies `ShuffleKLatticeTrees.lean`); its header follows this one. Part 4 is new
and formalises Prop. korden (v) of `latex/extensiones/extensiones.tex`,
sec. kgraduado, for every list `ts` of linear trees
(`hlin : ∀ t ∈ ts, ∃ n, t = lin n`, `n_l = (tr ts l).size`):

* `isSh_iff_word`, `ofWord_injective`: the k-fold shuffles are exactly the
  words `ofWord w` with `n_l` letters `l` (`IsWord ts w`).
* `step_ofWord_iff`: an ascending exchange transposes two adjacent distinct
  letters, putting the larger one first.
* `korden_v_iso`: `toSh : Words ts → ShOf ts` is a bijection with
  `exLe (toSh w) (toSh w') ↔ WLe w w'`, inclusion of the inversion sets `WInv`
  (pairs of letter occurrences, `lab`, `lab_append`) — the multinomial lattice;
  `words_isLattice`.
* `graded_by_inv`: `inv` of Def. kstat (`invK`, defined for arbitrary trees,
  `invK_eq_winv`: the number of inversions `winv` of the word) is `0` at
  `R_min`, `Σ_{i<j} n_i n_j` (`pairSum`) at `R_max`, increases by exactly `1`
  along every cover (`cover_iff_step`, `invK_step`), so every saturated chain
  `CChain` from `R_min` to `R_max` has length `Σ_{i<j} n_i n_j`, and one exists.

No `sorry`, no `native_decide`; the examples are checked by `rfl`/`decide`.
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

/-! ## Part 4: linear trees (Prop. korden (v))

For a list `ts` of linear trees (`hlin : ∀ t ∈ ts, ∃ n, t = lin n`), a k-fold
shuffle is a word: `ofWord (i :: w)` is a copy of the root of the `i`-th current
tree with the shuffle `ofWord w` above its only input. -/

/-- The linear tree `L_n`: a chain of `n` vertices. -/
def lin : Nat → PT
  | 0 => .leaf
  | n + 1 => .node [lin n]

/-- The k-fold shuffle of linear trees spelled by a word. -/
def ofWord : List Nat → Sh
  | [] => .leaf
  | i :: w => .node i [ofWord w]

theorem size_lin : ∀ n, (lin n).size = n
  | 0 => rfl
  | n + 1 => by simp only [lin, PT.size, PT.sizeL]; rw [size_lin n]; omega

theorem sf_lin : ∀ n, (lin n).SF
  | 0 => .leaf
  | n + 1 => .node (by simp) (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; exact sf_lin n)

theorem sf_of_lin {ts : List PT} (hlin : ∀ t ∈ ts, ∃ n, t = lin n) : ∀ t ∈ ts, t.SF := by
  intro t ht
  obtain ⟨n, rfl⟩ := hlin t ht
  exact sf_lin n

/-- Every current tree is linear. -/
def LinL (ts : List PT) : Prop := ∀ l, ∃ n, tr ts l = lin n

theorem linL_of_mem {ts : List PT} (h : ∀ t ∈ ts, ∃ n, t = lin n) : LinL ts := by
  intro l
  unfold tr
  rw [List.getD_eq_getElem?_getD]
  cases hx : ts[l]? with
  | none => exact ⟨0, rfl⟩
  | some t => exact h t (List.mem_of_getElem? hx)

theorem kid_lin (n a : Nat) : ∃ m, (lin n).kid a = lin m := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    cases a with
    | zero => exact ⟨n, rfl⟩
    | succ a => exact ⟨0, by simp [lin, PT.kid, List.getD_eq_getElem?_getD]⟩

theorem linL_descend {ts : List PT} (h : LinL ts) (i a : Nat) : LinL (descend ts i a) := by
  intro l
  rw [tr_descend]
  split
  · obtain ⟨n, hn⟩ := h i
    rw [hn]; exact kid_lin n a
  · exact h l

theorem eq_leaf_of_size {ts : List PT} (h : LinL ts) {l : Nat} (hs : (tr ts l).size = 0) :
    tr ts l = .leaf := by
  obtain ⟨n, hn⟩ := h l
  rw [hn, size_lin] at hs
  rw [hn, hs]; rfl

/-- `w` has `n_l` letters `l` for every `l` (`n_l` the size of the `l`-th current tree). -/
def IsWord (ts : List PT) (w : List Nat) : Prop := ∀ l, w.count l = (tr ts l).size

theorem ne_leaf_of_mem {ts : List PT} {w : List Nat} (hw : IsWord ts w) {y : Nat} (hy : y ∈ w) :
    tr ts y ≠ .leaf := by
  intro e
  have h1 := hw y
  rw [e] at h1
  have h2 : 0 < w.count y := List.count_pos_iff.mpr hy
  simp [PT.size] at h1; omega

theorem isWord_cons {ts : List PT} (hlin : LinL ts) {i : Nat} {w : List Nat}
    (hw : IsWord ts (i :: w)) : ∃ m, tr ts i = lin (m + 1) ∧ IsWord (descend ts i 0) w := by
  obtain ⟨n, hn⟩ := hlin i
  have hi := hw i
  rw [hn, size_lin, List.count_cons_self] at hi
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨m, hn, fun l => ?_⟩
    rw [tr_descend]
    split
    · next h => subst h; rw [hn]; show w.count l = (lin m).size; rw [size_lin]; omega
    · next h =>
      have := hw l
      rw [List.count_cons_of_ne (Ne.symm h)] at this
      exact this

theorem isWord_cons_of {ts : List PT} {i m : Nat} {w : List Nat} (hm : tr ts i = lin (m + 1))
    (hw : IsWord (descend ts i 0) w) : IsWord ts (i :: w) := by
  intro l
  have := hw l
  rw [tr_descend] at this
  by_cases h : l = i
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hm] at this
    rw [List.count_cons_self, hm, size_lin]
    have e : (lin (m + 1)).kid 0 = lin m := rfl
    rw [e, size_lin] at this; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at this
    rw [List.count_cons_of_ne (Ne.symm h)]; exact this

theorem isSh_ofWord : ∀ (w : List Nat) (ts : List PT), LinL ts → IsWord ts w →
    IsSh ts (ofWord w) := by
  intro w
  induction w with
  | nil =>
    intro ts hlin hw
    exact .leaf fun l => eq_leaf_of_size hlin (by rw [← hw l]; rfl)
  | cons i w ih =>
    intro ts hlin hw
    obtain ⟨m, hm, hw'⟩ := isWord_cons hlin hw
    refine .node (ds := [lin m]) hm rfl ?_
    intro a c hc
    cases a with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ih _ (linL_descend hlin i 0) hw'
    | succ a => simp at hc

theorem word_of_isSh {ts : List PT} {R : Sh} (h : IsSh ts R) :
    LinL ts → ∃ w, IsWord ts w ∧ R = ofWord w := by
  induction h with
  | leaf hl =>
    intro _
    exact ⟨[], fun l => by rw [hl l]; rfl, rfl⟩
  | @node ts i ds cs hi hlen _ ih =>
    intro hlin
    obtain ⟨n, hn⟩ := hlin i
    rw [hn] at hi
    cases n with
    | zero => cases hi
    | succ m =>
      have hds : ds = [lin m] := by
        have : PT.node [lin m] = PT.node ds := hi
        injection this with e; exact e.symm
      subst hds
      match cs, hlen with
      | [c], _ =>
        obtain ⟨w, hw, rfl⟩ := ih 0 c rfl (linL_descend hlin i 0)
        exact ⟨i :: w, isWord_cons_of hn hw, rfl⟩

theorem ofWord_injective : ∀ w w' : List Nat, ofWord w = ofWord w' → w = w' := by
  intro w
  induction w with
  | nil => intro w' h; cases w' with
    | nil => rfl
    | cons _ _ => cases h
  | cons i w ih =>
    intro w' h
    cases w' with
    | nil => cases h
    | cons j w' =>
      simp only [ofWord, Sh.node.injEq, List.cons.injEq, and_true] at h
      rw [h.1, ih w' h.2]

section linear
variable (ts : List PT)

/-- Prop. korden (v), the underlying set: for linear trees, the k-fold shuffles
are exactly the words with `n_l` letters `l` (`ofWord` is injective). -/
theorem isSh_iff_word (hlin : ∀ t ∈ ts, ∃ n, t = lin n) (R : Sh) :
    IsSh ts R ↔ ∃ w, IsWord ts w ∧ R = ofWord w :=
  ⟨fun h => word_of_isSh h (linL_of_mem hlin),
   fun ⟨w, hw, he⟩ => he ▸ isSh_ofWord w ts (linL_of_mem hlin) hw⟩

end linear

/-! ### Exchanges on words: adjacent transpositions putting the larger letter first -/

theorem swap_of_step {R R' : Sh} (h : Step R R') : ∀ w w', R = ofWord w → R' = ofWord w' →
    ∃ u v i j, i < j ∧ w = u ++ i :: j :: v ∧ w' = u ++ j :: i :: v := by
  induction h with
  | root i j m n G hij _ =>
    intro w w' hw hw'
    cases w with
    | nil => cases hw
    | cons x w1 =>
      simp only [lowerSh, ofWord, Sh.node.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      have hm1 : m = 1 := by
        have := congrArg List.length hw; simpa using this
      subst hm1
      simp only [List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
      cases w1 with
      | nil => cases hw
      | cons y w2 =>
        simp only [ofWord, Sh.node.injEq] at hw
        obtain ⟨rfl, hw⟩ := hw
        have hn1 : n = 1 := by
          have := congrArg List.length hw; simpa using this
        subst hn1
        simp only [List.range_one, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at hw
        refine ⟨[], w2, i, j, hij, rfl, ofWord_injective _ _ ?_⟩
        rw [← hw']
        simp [upperSh, ofWord, hw]
  | cong i b cs c c' hc _ ih =>
    intro w w' hw hw'
    cases w with
    | nil => cases hw
    | cons x w1 =>
      simp only [ofWord, Sh.node.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      cases b with
      | succ b => simp at hc
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        cases w' with
        | nil => cases hw'
        | cons y w1' =>
          simp only [ofWord, List.set_cons_zero, Sh.node.injEq, List.cons.injEq,
            and_true] at hw'
          obtain ⟨rfl, hw'⟩ := hw'
          obtain ⟨u, v, i', j', hij, h1, h2⟩ := ih w1 w1' rfl hw'
          exact ⟨i :: u, v, i', j', hij, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem step_swap {i j : Nat} (hij : i < j) (v : List Nat) : ∀ u : List Nat,
    Step (ofWord (u ++ i :: j :: v)) (ofWord (u ++ j :: i :: v)) := by
  intro u
  induction u with
  | nil => exact Step.root i j 1 1 (fun _ _ => ofWord v) hij Nat.one_pos
  | cons x u ih => exact Step.cong x 0 [_] _ _ rfl ih

/-- Proof of Prop. korden (v): an ascending exchange between words transposes two
adjacent distinct letters, putting the larger one first. -/
theorem step_ofWord_iff {w w' : List Nat} :
    Step (ofWord w) (ofWord w') ↔
      ∃ u v i j, i < j ∧ w = u ++ i :: j :: v ∧ w' = u ++ j :: i :: v := by
  constructor
  · intro h; exact swap_of_step h w w' rfl rfl
  · rintro ⟨u, v, i, j, hij, rfl, rfl⟩; exact step_swap hij v u

/-! ### The statistic `inv` (Def. kstat) -/

/-- `Σ_{i<j} c i`. -/
def sumBelow (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sumBelow c j + c j

/-- `Σ_{i<j<K} c i · c j`. -/
def pairSum (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => pairSum c K + c K * sumBelow c K

mutual
/-- Def. kstat: `inv(R) = Σ_x inv(x)`, with `inv(x) = Σ_{l<i} n_l(e)` for a vertex
`x` copy of a vertex of `S_i` at the state `e` (`n_l(e)` = size of the `l`-th
current tree), for arbitrary trees. -/
def invK : List PT → Sh → Nat
  | _, .leaf => 0
  | ts, .node i cs => sumBelow (fun l => (tr ts l).size) i + invKL ts i 0 cs
def invKL : List PT → Nat → Nat → List Sh → Nat
  | _, _, _, [] => 0
  | ts, i, a, c :: cs => invK (descend ts i a) c + invKL ts i (a + 1) cs
end

/-- Number of inversions of a word: pairs of positions with the larger letter first. -/
def winv : List Nat → Nat
  | [] => 0
  | x :: w => w.countP (fun y => decide (y < x)) + winv w

theorem countP_lt_succ (i : Nat) : ∀ w : List Nat,
    w.countP (fun y => decide (y < i + 1)) = w.countP (fun y => decide (y < i)) + w.count i := by
  intro w
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases h1 : x < i
    · have h2 : x < i + 1 := by omega
      have h3 : (x == i) = false := by simp; omega
      simp [h1, h2, h3] <;> omega
    · by_cases h4 : x = i
      · subst h4; simp; omega
      · have h2 : ¬ x < i + 1 := by omega
        have h3 : (x == i) = false := by simp; omega
        simp [h1, h2, h3]

theorem sumBelow_count (w : List Nat) : ∀ i,
    sumBelow (fun l => w.count l) i = w.countP (fun y => decide (y < i)) := by
  intro i
  induction i with
  | zero => simp [sumBelow]
  | succ i ih => rw [sumBelow, ih, countP_lt_succ]

theorem sumBelow_congr {c c' : Nat → Nat} : ∀ i, (∀ l, l < i → c l = c' l) →
    sumBelow c i = sumBelow c' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [sumBelow]
    rw [ih (fun l hl => h l (by omega)), h i (by omega)]

theorem invK_ofWord : ∀ (w : List Nat) (ts : List PT), LinL ts → IsWord ts w →
    invK ts (ofWord w) = winv w := by
  intro w
  induction w with
  | nil => intro _ _ _; simp [ofWord, invK, winv]
  | cons i w ih =>
    intro ts hlin hw
    obtain ⟨m, _, hw'⟩ := isWord_cons hlin hw
    simp only [ofWord, invK, invKL, winv, Nat.add_zero]
    rw [ih _ (linL_descend hlin i 0) hw', ← sumBelow_count]
    congr 1
    apply sumBelow_congr
    intro l hl
    rw [← hw l, List.count_cons_of_ne (by omega)]

theorem countP_swap (p : Nat → Bool) (a b : Nat) (v : List Nat) : ∀ u : List Nat,
    (u ++ a :: b :: v).countP p = (u ++ b :: a :: v).countP p := by
  intro u
  simp only [List.countP_append, List.countP_cons]
  omega

theorem winv_swap {i j : Nat} (hij : i < j) (v : List Nat) : ∀ u : List Nat,
    winv (u ++ j :: i :: v) = winv (u ++ i :: j :: v) + 1 := by
  intro u
  induction u with
  | nil =>
    have h1 : ¬ j < i := by omega
    simp only [List.nil_append, winv, List.countP_cons, hij, h1, decide_true, decide_false,
      ite_true]
    simp; omega
  | cons x u ih =>
    simp only [List.cons_append, winv]
    rw [countP_swap _ i j v u, ih]; omega

section linear2
variable (ts : List PT)

/-- For linear trees `inv` (Def. kstat) is the number of inversions of the word. -/
theorem invK_eq_winv (hlin : ∀ t ∈ ts, ∃ n, t = lin n) (w : List Nat) (hw : IsWord ts w) :
    invK ts (ofWord w) = winv w :=
  invK_ofWord w ts (linL_of_mem hlin) hw

/-- Every ascending exchange between shuffles of linear trees increases `inv` by `1`. -/
theorem invK_step (hlin : ∀ t ∈ ts, ∃ n, t = lin n) {R R' : Sh} (h : IsSh ts R)
    (h' : IsSh ts R') (hs : Step R R') : invK ts R' = invK ts R + 1 := by
  obtain ⟨w, hw, rfl⟩ := word_of_isSh h (linL_of_mem hlin)
  obtain ⟨w', hw', rfl⟩ := word_of_isSh h' (linL_of_mem hlin)
  rw [invK_eq_winv ts hlin w hw, invK_eq_winv ts hlin w' hw']
  obtain ⟨u, v, i, j, hij, rfl, rfl⟩ := step_ofWord_iff.mp hs
  exact winv_swap hij v u

/-! ### Covers and saturated chains -/

/-- The last step of a chain. -/
theorem Le.tail_cases {α : Type} {step : α → α → Prop} {a c : α} (h : Le step a c) :
    a = c ∨ ∃ d, Le step a d ∧ step d c := by
  cases h with
  | refl => exact .inl rfl
  | tail h s => exact .inr ⟨_, h, s⟩

/-- `b` covers `a` in the exchange order. -/
def IsCover (a b : ShOf ts) : Prop :=
  exLe ts a b ∧ a ≠ b ∧ ∀ c, exLe ts a c → exLe ts c b → c = a ∨ c = b

/-- Saturated chains `a = c_0 ⋖ c_1 ⋖ … ⋖ c_n = b` of length `n`. -/
inductive CChain : ShOf ts → ShOf ts → Nat → Prop
  | refl (a : ShOf ts) : CChain a a 0
  | tail {a b c : ShOf ts} {n : Nat} : CChain a b n → IsCover ts b c → CChain a c (n + 1)

/-- For any stump-free trees the covers of the exchange order are exactly the
ascending exchanges (with Prop. korden (ii), `step_isCover`). -/
theorem cover_iff_step (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    IsCover ts a b ↔ Step a.1 b.1 := by
  constructor
  · rintro ⟨hab, hne, hc⟩
    rcases Le.tail_cases hab with rfl | ⟨d, h, s⟩
    · exact absurd rfl hne
    · rcases hc d h (.tail (.refl d) s) with rfl | rfl
      · exact s
      · obtain ⟨g, h1, h2⟩ := (step_inv s ts (SFL_of_mem hsf) d.2 d.2).2
        exact absurd h1 h2
  · intro hs; exact step_isCover ts hsf a b hs

theorem exists_cchain (hsf : ∀ t ∈ ts, t.SF) {a b : ShOf ts} (h : exLe ts a b) :
    ∃ n, CChain ts a b n := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail _ s ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .tail hn ((cover_iff_step ts hsf _ _).mpr s)⟩

theorem invK_cover (hlin : ∀ t ∈ ts, ∃ n, t = lin n) {a b : ShOf ts} (h : IsCover ts a b) :
    invK ts b.1 = invK ts a.1 + 1 :=
  invK_step ts hlin a.2 b.2 ((cover_iff_step ts (sf_of_lin hlin) a b).mp h)

theorem invK_cchain (hlin : ∀ t ∈ ts, ∃ n, t = lin n) {a b : ShOf ts} {n : Nat}
    (h : CChain ts a b n) : invK ts b.1 = invK ts a.1 + n := by
  induction h with
  | refl => rfl
  | tail _ hc ih => rw [invK_cover ts hlin hc, ih]; omega

end linear2

/-! ### `R_min` and `R_max` as words -/

theorem byChoice_word {sel : List PT → Option Nat} {r : Nat → Nat → Prop} (hr : ∀ l, r l l)
    (hsome : ∀ ts l, sel ts = some l → ∀ y, tr ts y ≠ .leaf → r l y) :
    ∀ f ts, LinL ts → ∀ w, IsWord ts w → byChoice sel f ts = ofWord w → w.Pairwise r := by
  intro f
  induction f with
  | zero =>
    intro ts _ w _ h
    cases w with
    | nil => exact .nil
    | cons _ _ => cases h
  | succ f ih =>
    intro ts hlin w hw h
    cases hc : sel ts with
    | none =>
      rw [byChoice_none hc] at h
      cases w with
      | nil => exact .nil
      | cons _ _ => cases h
    | some l =>
      rw [byChoice_some hc] at h
      cases w with
      | nil => cases h
      | cons x w' =>
        simp only [ofWord, Sh.node.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨m, hm, hw'⟩ := isWord_cons hlin hw
        rw [hm] at h
        simp only [lin, PT.arity, List.length_cons, List.length_nil, Nat.zero_add,
          List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih _ (linL_descend hlin l 0) w' hw' h⟩
        have hy' := ne_leaf_of_mem hw' hy
        by_cases e : y = l
        · subst e; exact hr y
        · rw [tr_descend_ne e] at hy'
          exact hsome ts l hc y hy'

theorem winv_inc : ∀ w : List Nat, w.Pairwise (· ≤ ·) → winv w = 0 := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons x w ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [winv, ih h2, Nat.add_zero]
    apply List.countP_eq_zero.mpr
    intro y hy
    have := h1 y hy
    simp; omega

theorem pairSum_zero : ∀ K, pairSum (fun _ => 0) K = 0 := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih => simp [pairSum, ih]

theorem sumBelow_bump (c : Nat → Nat) (x : Nat) : ∀ j,
    sumBelow (fun l => c l + if l = x then 1 else 0) j = sumBelow c j + if x < j then 1 else 0 := by
  intro j
  induction j with
  | zero => simp [sumBelow]
  | succ j ih =>
    simp only [sumBelow, ih]
    by_cases h1 : j = x
    · subst h1; simp <;> omega
    · by_cases h2 : x < j
      · have : x < j + 1 := by omega
        simp [h1, h2, this] <;> omega
      · have : ¬ x < j + 1 := by omega
        simp [h1, h2, this]

theorem pairSum_bump (c : Nat → Nat) (x : Nat) (hc : ∀ i, x < i → c i = 0) : ∀ K,
    pairSum (fun l => c l + if l = x then 1 else 0) K =
      pairSum c K + if x < K then sumBelow c x else 0 := by
  intro K
  induction K with
  | zero => simp [pairSum]
  | succ K ih =>
    simp only [pairSum, ih, sumBelow_bump]
    by_cases h1 : K = x
    · subst h1
      simp only [ite_true, Nat.lt_irrefl, ite_false, Nat.add_zero, Nat.lt_succ_self]
      rw [Nat.succ_mul]; omega
    · by_cases h2 : x < K
      · have h3 : x < K + 1 := by omega
        simp only [h1, h2, h3, ite_true, ite_false, hc K h2, Nat.add_zero, Nat.zero_mul]
      · have h3 : ¬ x < K + 1 := by omega
        simp only [h1, h2, h3, ite_false, Nat.add_zero]

theorem winv_dec (K : Nat) : ∀ w : List Nat, w.Pairwise (fun a b => b ≤ a) → (∀ y ∈ w, y < K) →
    winv w = pairSum (fun l => w.count l) K := by
  intro w
  induction w with
  | nil => intro _ _; simp only [winv, List.count_nil]; exact (pairSum_zero K).symm
  | cons x w ih =>
    intro h hK
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have hc : (fun l => (x :: w).count l) = fun l => w.count l + if l = x then 1 else 0 := by
      funext l
      rw [List.count_cons]
      by_cases e : l = x
      · subst e; simp
      · have : (x == l) = false := by simp; omega
        simp [e, this]
    rw [hc, pairSum_bump _ x (fun i hi => List.count_eq_zero.mpr fun hm => by
      have := h1 i hm; omega), ite_eq_left_of_eq_true _ _ (eq_true (hK x (List.mem_cons_self ..))), sumBelow_count,
      ← ih h2 (fun y hy => hK y (List.mem_cons_of_mem _ hy))]
    simp only [winv]; omega

section linear3
variable (ts : List PT)

theorem rmin_word (hlin : ∀ t ∈ ts, ∃ n, t = lin n) :
    ∃ w, IsWord ts w ∧ rmin ts = ofWord w ∧ w.Pairwise (· ≤ ·) := by
  obtain ⟨w, hw, he⟩ := word_of_isSh (rmin_isSh ts) (linL_of_mem hlin)
  refine ⟨w, hw, he, byChoice_word (r := (· ≤ ·)) Nat.le_refl ?_ _ ts (linL_of_mem hlin) w hw he⟩
  intro ts l hs y hy
  apply Nat.le_of_not_lt
  intro hlt
  exact hy ((firstNT_some hs).2 y hlt)

theorem rmax_word (hlin : ∀ t ∈ ts, ∃ n, t = lin n) :
    ∃ w, IsWord ts w ∧ rmax ts = ofWord w ∧ w.Pairwise (fun a b => b ≤ a) := by
  obtain ⟨w, hw, he⟩ := word_of_isSh (rmax_isSh ts) (linL_of_mem hlin)
  refine ⟨w, hw, he, byChoice_word (r := fun a b => b ≤ a) Nat.le_refl ?_ _ ts
    (linL_of_mem hlin) w hw he⟩
  intro ts l hs y hy
  apply Nat.le_of_not_lt
  intro hlt
  exact hy ((lastNT_some hs).2 y hlt)

theorem invK_rmin (hlin : ∀ t ∈ ts, ∃ n, t = lin n) : invK ts (rmin ts) = 0 := by
  obtain ⟨w, hw, he, hp⟩ := rmin_word ts hlin
  rw [he, invK_eq_winv ts hlin w hw, winv_inc w hp]

/-- `inv(R_max) = Σ_{i<j} n_i n_j`. -/
theorem invK_rmax (hlin : ∀ t ∈ ts, ∃ n, t = lin n) :
    invK ts (rmax ts) = pairSum (fun l => (tr ts l).size) ts.length := by
  obtain ⟨w, hw, he, hp⟩ := rmax_word ts hlin
  rw [he, invK_eq_winv ts hlin w hw,
    winv_dec ts.length w hp (fun y hy => lt_length_of_tr (ne_leaf_of_mem hw hy))]
  have : (fun l => w.count l) = fun l => (tr ts l).size := funext hw
  rw [this]

/-- Prop. korden (v), "graded by `inv`": for linear trees, `inv` (Def. kstat) is
`0` at `R_min` and increases by exactly `1` along every cover; hence every
saturated (= maximal) chain from `R_min` to `R_max` has length
`inv(R_max) = Σ_{i<j} n_i n_j`, and such chains exist. -/
theorem graded_by_inv (hlin : ∀ t ∈ ts, ∃ n, t = lin n) :
    invK ts (rmin ts) = 0 ∧
    invK ts (rmax ts) = pairSum (fun l => (tr ts l).size) ts.length ∧
    (∀ a b : ShOf ts, IsCover ts a b → invK ts b.1 = invK ts a.1 + 1) ∧
    (∃ n, CChain ts ⟨rmin ts, rmin_isSh ts⟩ ⟨rmax ts, rmax_isSh ts⟩ n) ∧
    ∀ n, CChain ts ⟨rmin ts, rmin_isSh ts⟩ ⟨rmax ts, rmax_isSh ts⟩ n →
      n = pairSum (fun l => (tr ts l).size) ts.length := by
  refine ⟨invK_rmin ts hlin, invK_rmax ts hlin, fun a b h => invK_cover ts hlin h,
    exists_cchain ts (sf_of_lin hlin) (rmin_le ts (sf_of_lin hlin) _), fun n h => ?_⟩
  have := invK_cchain ts hlin h
  simp only [invK_rmin ts hlin, invK_rmax ts hlin] at this
  omega

end linear3

/-! ### The order: inclusion of inversion sets of words (multinomial lattice) -/

/-- The word with each letter tagged by its occurrence: the `p`-th occurrence
(from `0`) of `l` is the letter `(l, 0^p)`, i.e. the vertex of height `p` of
`L_{n_l}` (`lab_append`). -/
def lab : List Nat → List Letter
  | [] => []
  | i :: w => (i, []) :: (lab w).map (liftL i 0)

/-- Inversion set of a word (Bennett–Birkhoff): `(u, u')` with `u` an occurrence of
a letter smaller than that of `u'`, and `u'` before `u`. -/
def WInv (w : List Nat) (u u' : Letter) : Prop := u.1 < u'.1 ∧ Before (lab w) u' u

theorem lab_fst : ∀ w : List Nat, (lab w).map Prod.fst = w := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [lab, List.map_cons, List.map_map]
    have e : List.map (Prod.fst ∘ liftL i 0) (lab w) = List.map Prod.fst (lab w) :=
      List.map_congr_left (fun u _ => liftL_fst i 0 u)
    rw [e, ih]

theorem lab_append (x : Nat) : ∀ w : List Nat,
    lab (w ++ [x]) = lab w ++ [(x, List.replicate (w.count x) 0)] := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.cons_append, lab, ih, List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [List.count_cons]
    by_cases e : x = i
    · subst e; simp [liftL, List.replicate_succ]
    · have : (i == x) = false := by simp; omega
      simp [liftL, e, this]

theorem word_ofWord : ∀ (w : List Nat) (ts : List PT), LinL ts → IsWord ts w →
    ∀ lam, IsBranch ts lam → word (ofWord w) lam = lab w := by
  intro w
  induction w with
  | nil => intro _ _ _ _ _; simp [ofWord, word, lab]
  | cons i w ih =>
    intro ts hlin hw lam hb
    obtain ⟨m, hm, hw'⟩ := isWord_cons hlin hw
    obtain ⟨b, p, hp, hbl, hbr⟩ := branch_descend (dl := [lin m]) hb hm
    have hb0 : b = 0 := by simp at hbl; omega
    subst hb0
    have hc : [ofWord w][0]? = some (ofWord w) := rfl
    show word (.node i [ofWord w]) lam = _
    rw [word_node hp hc, ih _ (linL_descend hlin i 0) hw' _ hbr]
    rfl

theorem invW_ofWord {ts : List PT} (hlin : LinL ts) {w : List Nat} (hw : IsWord ts w) (g : Tri) :
    InvW ts (ofWord w) g ↔ IsBranch ts g.1 ∧ WInv w g.2.1 g.2.2 := by
  constructor
  · rintro ⟨hb, hlt, hbef⟩
    rw [word_ofWord w ts hlin hw g.1 hb] at hbef
    exact ⟨hb, hlt, hbef⟩
  · rintro ⟨hb, hlt, hbef⟩
    refine ⟨hb, hlt, ?_⟩
    rw [word_ofWord w ts hlin hw g.1 hb]; exact hbef

section linear4
variable (ts : List PT)

/-- The words with `n_l` letters `l`. -/
abbrev Words : Type := {w : List Nat // IsWord ts w}

/-- The order on words: inclusion of inversion sets. -/
def WLe (w w' : List Nat) : Prop := ∀ u u', WInv w u u' → WInv w' u u'

/-- The identification of words with shuffles of linear trees. -/
def toSh (hlin : ∀ t ∈ ts, ∃ n, t = lin n) (w : Words ts) : ShOf ts :=
  ⟨ofWord w.1, isSh_ofWord w.1 ts (linL_of_mem hlin) w.2⟩

theorem exLe_toSh_iff (hlin : ∀ t ∈ ts, ∃ n, t = lin n) (w w' : Words ts) :
    exLe ts (toSh ts hlin w) (toSh ts hlin w') ↔ WLe w.1 w'.1 := by
  have hl := linL_of_mem hlin
  rw [exLe_iff_invW_subset ts (sf_of_lin hlin)]
  obtain ⟨lam, hlam⟩ := exists_branch (SFL_of_mem (sf_of_lin hlin))
  constructor
  · intro h u u' hu
    have := h (lam, u, u') ((invW_ofWord hl w.2 _).mpr ⟨hlam, hu⟩)
    exact ((invW_ofWord hl w'.2 _).mp this).2
  · intro h g hg
    obtain ⟨hb, hu⟩ := (invW_ofWord hl w.2 g).mp hg
    exact (invW_ofWord hl w'.2 g).mpr ⟨hb, h _ _ hu⟩

/-- Prop. korden (v): for linear trees, `toSh` is an isomorphism from the words
with `n_l` letters `l`, ordered by inclusion of inversion sets (the multinomial
lattice of Bennett–Birkhoff), onto the exchange order of `Sh(S_1, …, S_k)`. -/
theorem korden_v_iso (hlin : ∀ t ∈ ts, ∃ n, t = lin n) :
    (∀ w w' : Words ts, toSh ts hlin w = toSh ts hlin w' → w = w') ∧
    (∀ R : ShOf ts, ∃ w : Words ts, toSh ts hlin w = R) ∧
    (∀ w w' : Words ts, exLe ts (toSh ts hlin w) (toSh ts hlin w') ↔ WLe w.1 w'.1) := by
  refine ⟨fun w w' h => ?_, fun R => ?_, exLe_toSh_iff ts hlin⟩
  · exact Subtype.ext (ofWord_injective _ _ (congrArg Subtype.val h))
  · obtain ⟨w, hw, he⟩ := word_of_isSh R.2 (linL_of_mem hlin)
    exact ⟨⟨w, hw⟩, Subtype.ext he.symm⟩

/-- The words with `n_l` letters `l`, ordered by inclusion of inversion sets, form
a lattice (transported from `exchange_isLattice`). -/
theorem words_isLattice (hlin : ∀ t ∈ ts, ∃ n, t = lin n) (w w' : Words ts) :
    (∃ j : Words ts, WLe w.1 j.1 ∧ WLe w'.1 j.1 ∧
      ∀ u : Words ts, WLe w.1 u.1 → WLe w'.1 u.1 → WLe j.1 u.1) ∧
    (∃ m : Words ts, WLe m.1 w.1 ∧ WLe m.1 w'.1 ∧
      ∀ x : Words ts, WLe x.1 w.1 → WLe x.1 w'.1 → WLe x.1 m.1) := by
  obtain ⟨_, hsurj, hiff⟩ := korden_v_iso ts hlin
  obtain ⟨⟨j, hj1, hj2, hj3⟩, ⟨m, hm1, hm2, hm3⟩⟩ :=
    exchange_isLattice ts (sf_of_lin hlin) (toSh ts hlin w) (toSh ts hlin w')
  obtain ⟨wj, rfl⟩ := hsurj j
  obtain ⟨wm, rfl⟩ := hsurj m
  refine ⟨⟨wj, (hiff _ _).mp hj1, (hiff _ _).mp hj2, fun u h1 h2 => ?_⟩,
    ⟨wm, (hiff _ _).mp hm1, (hiff _ _).mp hm2, fun x h1 h2 => ?_⟩⟩
  · exact (hiff _ _).mp (hj3 _ ((hiff _ _).mpr h1) ((hiff _ _).mpr h2))
  · exact (hiff _ _).mp (hm3 _ ((hiff _ _).mpr h1) ((hiff _ _).mpr h2))

end linear4

/-! ### Examples: `(L_2, L_1)` and `(L_1, L_2, L_1)` -/

example : rmin [lin 2, lin 1] = ofWord [0, 0, 1] := rfl

example : rmax [lin 2, lin 1] = ofWord [1, 0, 0] := rfl

example : invK [lin 1, lin 2, lin 1] (rmax [lin 1, lin 2, lin 1]) = 5 := by decide

example : pairSum (fun l => (tr [lin 1, lin 2, lin 1] l).size) 3 = 5 := by decide

example : winv [2, 1, 0, 1] = 4 := rfl

example : lab [1, 0, 1] = [(1, []), (0, []), (1, [0])] := rfl

end KLattice
