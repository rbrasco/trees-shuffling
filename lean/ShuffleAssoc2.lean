import ShuffleAssoc

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Triple shuffles: isolation of the coincidences `|L| = |R|` (Lean 4 core, no Mathlib)

Standalone continuation of `ShuffleAssoc.lean`, whose definitions and lemmas
are copied literally below (namespace `Tree.PTree`). New results (after the
copied part), with `Lcount S T U = |L(S,T,U)| = Σ_{R'∈Sh(S,T)} sh(R',U)` and
`Rcount S T U = |R(S,T,U)| = Σ_{R'∈Sh(T,U)} sh(S,R')`:

* `lam2_mono_cons`, `Lcount_mono_cons`, `Lam_mono_cons`  adding an input to the
  root of the first tree does not decrease the counts;
* `Lcount_lt_cons_leaf`  for `T, U ≠ η`, adding a leaf to the root of `S`
  strictly increases `|L(S,T,U)|`;
* `assoc_addLeaves_unique`  for `T, U ≠ η` and fixed inputs `ss`, at most one
  number `j` of extra root leaves gives `|L| = |R|`;
* `assoc_C_right_unique`  for `S, T ≠ η` at most one corolla `U = C_p` gives
  `|L| = |R|`; `assoc_C_left_unique`  for `T, U ≠ η` at most one `S = C_m`;
* `CTC_assoc_iff`  `|L(C_m,T,C_p)| = |R(C_m,T,C_p)| ↔ m = p` for every `T ≠ η`;
* `assoc_family`, `assoc_family_value`, `Sk_ne_C2`  the infinite family
  `(C_2[L_k,η], C_2, C_2)` of non-trivial coincidences, with common value
  `2·Σ_{i=1}^{k+2} i² = (k+2)(k+3)(2k+5)/3` (`Sk k = C_2[L_k,η]`, `Lk k` the
  linear tree with `k` vertices).

Not formalised: anything about sizes or shapes of the triple shuffles (the
paper proof that the size distributions differ in the family counts the
triple shuffles of minimum size), nor the searches (`scripts/shuffle_assoc2.py`).
The `example`s use `native_decide`; no theorem does.
-/

namespace Tree

/-! ## Exponential bounds -/

namespace PTree

/-! ## Sanity checks (kernel-free evaluation, only in examples) -/

example : Lcount L1 L1 St2 = 28 ∧ Rcount L1 L1 St2 = 46 ∧ shk [L1, L1, St2] = 46 := by native_decide

example : Lcount St2 L1 C2 = 46 ∧ Rcount St2 L1 C2 = 64 ∧ shk [St2, L1, C2] = 94 := by native_decide

example : Lcount (node [L1]) C2 C2 = 20 ∧ Rcount (node [L1]) C2 C2 = 28 := by native_decide

-- an "accidental" coincidence with S ≇ U: counts agree, shapes do not (see the paper)
example : Lcount (node [L1, leaf]) C2 C2 = 28 ∧ Rcount (node [L1, leaf]) C2 C2 = 28 := by native_decide

/-! ## A self-contained recursion for the left count

`lam2 S T as bs = Σ_{R' ∈ Sh(S,T)} ∏_{A ∈ as} sh°(R',A) · ∏_{B ∈ bs} sh(R',B)`, where
`sh°(R',A)` counts the shuffles of `R'` and `A` whose root is the root of `R'`
(`shRoot`). It is computed without enumerating `Sh(S,T)`:
* a leaf in `bs` is dropped,
* a tree `B = node us` in `bs` either waits for the root of `R'` (moves to `as`)
  or has its root crossed first (is replaced by its inputs `us`),
* when `bs = []` the root of `R'` is crossed: the root of `S` or of `T`, and the
  trees of `as` become free again above each of its inputs.
`|L(S,T,U)| = lam2 S T [] [U]` (`Lcount_eq_lam2`). -/

example : lam2 (node [L1]) (node [L1]) [] [node [L1, L1]] = Lcount (node [L1]) (node [L1]) (node [L1, L1]) := by
  native_decide

/-! ## ShuffleAssoc2: monotonicity, isolation of coincidences, an infinite family

Everything below is new (the definitions above are copied literally from
`ShuffleAssoc.lean`). -/

theorem one_le_sumList {α : Type} (f : α → Nat) :
    ∀ l : List α, l ≠ [] → (∀ x ∈ l, 1 ≤ f x) → 1 ≤ sumList (l.map f)
  | [], h, _ => absurd rfl h
  | x :: l, _, h => by
    simp only [List.map_cons, sumList]
    have := h x (List.mem_cons_self ..)
    omega

theorem shuffles_ne_nil (S T : PTree) : shuffles S T ≠ [] := by
  intro h
  have h1 := length_shuffles S T
  have h2 := sh_pos S T
  rw [h, List.length_nil] at h1
  omega

/-- `Λ(S,T;∅;ℬ) ≥ 1`. -/
theorem lam2_nil_pos (S T : PTree) (bs : List PTree) : 1 ≤ lam2 S T [] bs := by
  rw [lam2_eq, lamSum_nil]
  exact one_le_sumList _ _ (shuffles_ne_nil S T)
    fun R _ => prodList_pos (sh R) bs fun b _ => sh_pos R b

theorem Lcount_pos (S T U : PTree) : 1 ≤ Lcount S T U := by
  rw [Lcount_eq_lam2]; exact lam2_nil_pos S T [U]

/-- **Monotonicity.** Adding an input `x` to the root of the first tree does not
decrease `lam2` (hence neither `Lcount` nor `Lam`). -/
theorem lam2_mono_cons (x : PTree) (ss : List PTree) :
    ∀ (T : PTree) (as bs : List PTree), lam2 (node ss) T as bs ≤ lam2 (node (x :: ss)) T as bs
  | T, as, leaf :: bs => by
    rw [lam2.eq_1, lam2.eq_1]; exact lam2_mono_cons x ss T as bs
  | T, as, node us :: bs => by
    rw [lam2.eq_2, lam2.eq_2]
    have h1 := lam2_mono_cons x ss T (node us :: as) bs
    have h2 := lam2_mono_cons x ss T as (us ++ bs)
    omega
  | leaf, as, [] => by
    rw [lam2.eq_6, lam2.eq_6, List.map_cons, prodList]
    exact Nat.le_mul_of_pos_left _ (lam2_nil_pos x leaf as)
  | node ts, as, [] => by
    rw [lam2.eq_7, lam2.eq_7, List.map_cons, prodList]
    have h1 : prodList (ss.map fun s => lam2 s (node ts) [] as) ≤
        lam2 x (node ts) [] as * prodList (ss.map fun s => lam2 s (node ts) [] as) :=
      Nat.le_mul_of_pos_left _ (lam2_nil_pos x (node ts) as)
    have h2 : prodList (ts.map fun t => lam2 (node ss) t [] as) ≤
        prodList (ts.map fun t => lam2 (node (x :: ss)) t [] as) :=
      prodList_le_prodList _ _ ts fun t _ => lam2_mono_cons x ss t [] as
    omega
termination_by T _ bs => (T.size, sumList (bs.map size), bs.length)
decreasing_by
  all_goals simp_wf
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [Prod.lex_def, sumList_append, sumList, size, true_and] at *
  all_goals omega

theorem Lcount_mono_cons (x : PTree) (ss : List PTree) (T U : PTree) :
    Lcount (node ss) T U ≤ Lcount (node (x :: ss)) T U := by
  rw [Lcount_eq_lam2, Lcount_eq_lam2]; exact lam2_mono_cons x ss T [] [U]

theorem Lam_mono_cons (x : PTree) (ss : List PTree) (T : PTree) (us : List PTree) :
    Lam (node ss) T us ≤ Lam (node (x :: ss)) T us := by
  rw [Lam_eq_lam2, Lam_eq_lam2]; exact lam2_mono_cons x ss T [] us

/-- **Strict growth.** If `T, U ≠ η`, adding a leaf to the root of `S` strictly
increases the left count (the first term of `Lcount_rec` gains the factor
`sh(T,U) ≥ 2`). -/
theorem Lcount_lt_cons_leaf (ss ts us : List PTree) :
    Lcount (node ss) (node ts) (node us) < Lcount (node (leaf :: ss)) (node ts) (node us) := by
  rw [Lcount_rec, Lcount_rec, List.map_cons, prodList, Lcount_leaf_left]
  have h2 := two_le_sh ts us
  have hP : 0 < prodList (ss.map fun s => Lcount s (node ts) (node us)) :=
    prodList_pos _ ss fun s _ => Lcount_pos s (node ts) (node us)
  have h3 : 2 * prodList (ss.map fun s => Lcount s (node ts) (node us)) ≤
      sh (node ts) (node us) * prodList (ss.map fun s => Lcount s (node ts) (node us)) :=
    Nat.mul_le_mul_right _ h2
  have h4 : prodList (ts.map fun t => Lcount (node ss) t (node us)) ≤
      prodList (ts.map fun t => Lcount (node (leaf :: ss)) t (node us)) :=
    prodList_le_prodList _ _ ts fun t _ => Lcount_mono_cons leaf ss t (node us)
  have h5 := Lam_mono_cons leaf ss (node ts) us
  omega

/-- `S` with `j` extra leaves at the root. -/
def addLeaves (j : Nat) (ss : List PTree) : PTree := node (List.replicate j leaf ++ ss)

theorem C_eq_addLeaves (m : Nat) : C m = addLeaves m [] := by
  simp only [C, addLeaves, List.append_nil]

theorem Lcount_addLeaves_lt_succ (j : Nat) (ss ts us : List PTree) :
    Lcount (addLeaves j ss) (node ts) (node us) <
      Lcount (addLeaves (j + 1) ss) (node ts) (node us) := by
  unfold addLeaves; rw [List.replicate_succ, List.cons_append]
  exact Lcount_lt_cons_leaf _ ts us

theorem Lcount_addLeaves_lt (ss ts us : List PTree) : ∀ j d : Nat,
    Lcount (addLeaves j ss) (node ts) (node us) <
      Lcount (addLeaves (j + d + 1) ss) (node ts) (node us)
  | j, 0 => Lcount_addLeaves_lt_succ j ss ts us
  | j, d + 1 => Nat.lt_trans (Lcount_addLeaves_lt ss ts us j d)
      (by have := Lcount_addLeaves_lt_succ (j + d + 1) ss ts us
          rwa [show j + (d + 1) + 1 = j + d + 1 + 1 by omega])

/-- **`j ↦ |L(addLeaves j ss, T, U)|` is injective** for `T, U ≠ η`. -/
theorem Lcount_addLeaves_inj (ss ts us : List PTree) {j j' : Nat}
    (h : Lcount (addLeaves j ss) (node ts) (node us) =
      Lcount (addLeaves j' ss) (node ts) (node us)) : j = j' := by
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := Lcount_addLeaves_lt ss ts us j (j' - j - 1)
    rw [show j + (j' - j - 1) + 1 = j' by omega] at this; omega
  · exact hj
  · have := Lcount_addLeaves_lt ss ts us j' (j - j' - 1)
    rw [show j' + (j - j' - 1) + 1 = j by omega] at this; omega

theorem Lcount_C_inj (ts us : List PTree) {m m' : Nat}
    (h : Lcount (C m) (node ts) (node us) = Lcount (C m') (node ts) (node us)) : m = m' := by
  rw [C_eq_addLeaves, C_eq_addLeaves] at h; exact Lcount_addLeaves_inj [] ts us h

theorem prune_addLeaves (j : Nat) (ss : List PTree) :
    prune (addLeaves j ss) = prune (node ss) := by
  unfold addLeaves; rw [prune.eq_2, prune.eq_2]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, List.filterMap_cons_none (by rw [prune.eq_1])]
    exact ih

/-- **Isolation in the root arity of `S`.** For `T, U ≠ η` and a fixed list
`ss` of inputs, at most one `j` makes the two bracketings of
`(addLeaves j ss, T, U)` have the same count: `|R|` does not depend on `j`
(it only sees `V(S)`), `|L|` is strictly increasing in `j`. -/
theorem assoc_addLeaves_unique (ss ts us : List PTree) {j j' : Nat}
    (hj : Lcount (addLeaves j ss) (node ts) (node us) = Rcount (addLeaves j ss) (node ts) (node us))
    (hj' : Lcount (addLeaves j' ss) (node ts) (node us) =
      Rcount (addLeaves j' ss) (node ts) (node us)) : j = j' := by
  apply Lcount_addLeaves_inj ss ts us
  rw [hj, hj', Rcount_prune _ (node ss) _ _ (prune_addLeaves j ss),
    Rcount_prune _ (node ss) _ _ (prune_addLeaves j' ss)]

/-- **Isolation in the corolla `U = C_p`.** For `S, T ≠ η` at most one `p`
satisfies `|L(S,T,C_p)| = |R(S,T,C_p)|`: the left count does not depend on `p`
(`Lcount_C_right`) and the right one is strictly increasing in `p`. -/
theorem assoc_C_right_unique (ss ts : List PTree) {p q : Nat}
    (hp : Lcount (node ss) (node ts) (C p) = Rcount (node ss) (node ts) (C p))
    (hq : Lcount (node ss) (node ts) (C q) = Rcount (node ss) (node ts) (C q)) : p = q := by
  rw [Rcount_eq_Lcount_rev] at hp hq
  apply Lcount_C_inj ts ss
  rw [← hp, ← hq, Lcount_C_right, Lcount_C_right]

/-- The same for a corolla `S = C_m` on the left. -/
theorem assoc_C_left_unique (ts us : List PTree) {m m' : Nat}
    (hm : Lcount (C m) (node ts) (node us) = Rcount (C m) (node ts) (node us))
    (hm' : Lcount (C m') (node ts) (node us) = Rcount (C m') (node ts) (node us)) : m = m' := by
  simp only [C_eq_addLeaves] at hm hm'
  exact assoc_addLeaves_unique [] ts us hm hm'

/-- **Two corollas outside, any `T ≠ η` in the middle:** the two bracketings of
`(C_m, T, C_p)` have the same count iff `m = p`. Generalises
`C_Lcount_eq_Rcount_iff` (the case `T = C_n`). -/
theorem CTC_assoc_iff (m p : Nat) (ts : List PTree) :
    Lcount (C m) (node ts) (C p) = Rcount (C m) (node ts) (C p) ↔ m = p := by
  constructor
  · intro h
    rw [Rcount_eq_Lcount_rev, Lcount_C_right, Lcount_C_right,
      ← Lcount_C_right (C m) (node ts) 1, ← Lcount_C_right (C p) (node ts) 1] at h
    exact Lcount_C_inj ts [leaf] h
  · rintro rfl; exact Lcount_eq_Rcount_self _ _

/-! ### An infinite family of non-trivial coincidences

`S_k = C_2[L_k, η]`, `T = U = C_2`: `|L| = |R|` for every `k`
(`= 2·Σ_{i ≤ k+2} i²`), although `S_k ≇ U` and `S_k` is not linear for `k ≥ 1`.
Here `Lk k` is the linear tree with `k` vertices (`Lk 0 = η`). -/

def Lk : Nat → PTree
  | 0 => leaf
  | k + 1 => node [Lk k]

def Sk (k : Nat) : PTree := node [Lk k, leaf]

theorem Lk_succ (k : Nat) : Lk (k + 1) = node [Lk k] := rfl

theorem Lk_zero : Lk 0 = leaf := rfl

/-- `C_2[C_2, C_2]`, the shape of both shuffles of `C_2` and `C_2`. -/
def B2 : PTree := node [C 2, C 2]

theorem C2_eq : C 2 = node [leaf, leaf] := rfl

theorem C1_eq : C 1 = node [leaf] := rfl

theorem sh_C2_Lk : ∀ k : Nat, sh (C 2) (Lk k) = k + 1
  | 0 => by rw [Lk_zero, C2_eq, sh.eq_2]
  | k + 1 => by
    rw [Lk_succ, C2_eq, sh.eq_3]
    simp only [List.map_cons, List.map_nil, prodList, sh.eq_1]
    rw [← C2_eq, sh_C2_Lk k]; omega

theorem sh_Lk_C1 : ∀ k : Nat, sh (Lk k) (C 1) = k + 1
  | 0 => by rw [Lk_zero, sh.eq_1]
  | k + 1 => by
    rw [Lk_succ, C1_eq, sh.eq_3]
    simp only [List.map_cons, List.map_nil, prodList, sh_leaf_right]
    rw [← C1_eq, sh_Lk_C1 k]; omega

theorem sh_Lk_C2 (k : Nat) : sh (Lk k) (C 2) = k + 1 := by rw [sh_comm, sh_C2_Lk]

theorem sh_Sk_C1 (k : Nat) : sh (Sk k) (C 1) = k + 2 := by
  rw [Sk, C1_eq, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, sh.eq_1, sh_leaf_right]
  rw [← C1_eq, sh_Lk_C1]; omega

theorem sh_Sk_C2 (k : Nat) : sh (Sk k) (C 2) = k + 2 := by
  rw [Sk, C2_eq, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, sh.eq_1, sh_leaf_right]
  rw [← C2_eq, sh_Lk_C2]; omega

theorem sh_C2_Sk (k : Nat) : sh (C 2) (Sk k) = k + 2 := by rw [sh_comm, sh_Sk_C2]

theorem sh_B2_Lk_succ (k : Nat) :
    sh B2 (Lk (k + 1)) = (k + 2) * (k + 2) + sh B2 (Lk k) := by
  rw [B2, Lk_succ, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [← Lk_succ, sh_C2_Lk]

theorem sh_B2_Sk (k : Nat) : sh B2 (Sk k) = (k + 2) * (k + 2) + sh B2 (Lk k) := by
  rw [B2, Sk, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, sh_leaf_right]
  rw [← Sk, sh_C2_Sk, ← B2]

theorem shk_Lk_C2_C1_zero : shk [Lk 0, C 2, C 1] = 2 := by
  rw [Lk_zero, shk_leaf_first, sh_C_C]

theorem shk_Lk_C2_C1_succ (k : Nat) :
    shk [Lk (k + 1), C 2, C 1] = shk [Lk k, C 2, C 1] + (k + 2) * (k + 2) + (k + 2) := by
  rw [Lk_succ, C2_eq, C1_eq, shk_rec3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [shk_leaf_mid, shk_leaf_last, ← Lk_succ, ← C1_eq, ← C2_eq, sh_Lk_C1, sh_Lk_C2]

theorem shk_Sk_C2_C1 (k : Nat) :
    shk [Sk k, C 2, C 1] = 2 * shk [Lk k, C 2, C 1] + (k + 2) * (k + 2) + (k + 2) := by
  rw [Sk, C2_eq, C1_eq, shk_rec3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [shk_leaf_first, shk_leaf_mid, shk_leaf_last, ← Sk, ← C1_eq, ← C2_eq, sh_C_C, sh_Sk_C1,
    sh_Sk_C2]
  omega

theorem family_key : ∀ k : Nat,
    2 * sh B2 (Lk k) + (k + 2) * (k + 2) = 2 * shk [Lk k, C 2, C 1] + (k + 2)
  | 0 => by
    rw [shk_Lk_C2_C1_zero, Lk_zero, sh_leaf_right]
  | k + 1 => by
    have ih := family_key k
    rw [sh_B2_Lk_succ, shk_Lk_C2_C1_succ]
    have e : (k + 1 + 2) * (k + 1 + 2) = (k + 2) * (k + 2) + 2 * (k + 2) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega

theorem Rcount_Sk (k : Nat) : Rcount (Sk k) (C 2) (C 2) = 2 * sh B2 (Sk k) := by
  rw [Rcount_eq_Lcount_rev]
  unfold Lcount
  rw [shuffles_C_C]
  simp only [List.map_cons, List.map_nil, sumList]
  show sh B2 (Sk k) + (sh B2 (Sk k) + 0) = 2 * sh B2 (Sk k)
  omega

/-- **The infinite family:** `|L(S_k, C_2, C_2)| = |R(S_k, C_2, C_2)|` for all `k`. -/
theorem assoc_family (k : Nat) : Lcount (Sk k) (C 2) (C 2) = Rcount (Sk k) (C 2) (C 2) := by
  rw [Rcount_Sk, Lcount_C_right, shk_Sk_C2_C1, sh_B2_Sk]
  have := family_key k
  omega

/-- `Σ_{i=1}^n i²`. -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

theorem sh_B2_Lk : ∀ k : Nat, sh B2 (Lk k) = sumSq (k + 1)
  | 0 => by rw [Lk_zero, sh_leaf_right]; rfl
  | k + 1 => by rw [sh_B2_Lk_succ, sh_B2_Lk k, sumSq.eq_2 (k + 1), show k + 1 + 1 = k + 2 by omega]; omega

/-- The common value is `2·Σ_{i=1}^{k+2} i²` (`= (k+2)(k+3)(2k+5)/3`). -/
theorem assoc_family_value (k : Nat) : Rcount (Sk k) (C 2) (C 2) = 2 * sumSq (k + 2) := by
  rw [Rcount_Sk, sh_B2_Sk, sh_B2_Lk, sumSq.eq_2 (k + 1), show k + 1 + 1 = k + 2 by omega]; omega

/-- `S_k` is neither `U = C_2` nor linear for `k ≥ 1` (so the coincidence is not
one of the trivial ones). -/
theorem Sk_ne_C2 (k : Nat) (hk : 1 ≤ k) : Sk k ≠ C 2 ∧ ¬ IsLin (Sk k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  constructor
  · intro h; rw [Sk, C2_eq, Lk_succ] at h; cases h
  · intro h; rw [Sk, IsLin] at h; simp at h

example : Lcount (Sk 1) (C 2) (C 2) = 28 ∧ Lcount (Sk 5) (C 2) (C 2) = 280 := by native_decide

example : Lcount (node [leaf, leaf]) (node [leaf]) (node [node [node [node [leaf, leaf], leaf]], leaf])
    = 70 ∧ Rcount (node [leaf, leaf]) (node [leaf]) (node [node [node [node [leaf, leaf], leaf]], leaf])
    = 70 := by native_decide

end PTree
end Tree
