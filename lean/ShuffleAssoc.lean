import Shuffle.Assoc

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Triple shuffles and the two bracketings of the tensor product
(Lean 4 core, no Mathlib)

For trees with leaves `S, T, U` (`PTree`) let
* `shk [S, T, U]`   = number of triple shuffles (copied from `ShuffleTheorems.lean`),
* `Lcount S T U`    = `Σ_{R' ∈ Sh(S,T)} sh(R', U)`  (left bracketing),
* `Rcount S T U`    = `Σ_{R' ∈ Sh(T,U)} sh(S, R')`  (right bracketing),
where `shuffles S T` enumerates the binary shuffles (`length_shuffles`).

**What is NOT formalised.** The identification of the maximal non-degenerate
dendrices of `(Ω[S] ⊗ Ω[T]) ⊗ Ω[U]` (resp. `Ω[S] ⊗ (Ω[T] ⊗ Ω[U])`) with the
iterated shuffles, and of those with the triple shuffles that are consistent
on `(S,T)` (resp. `(T,U)`) for open trees, is proved on paper only
(in the accompanying LaTeX section, and checked by enumeration in
`scripts/shuffle_assoc.py`). This file is
pure combinatorics: it proves statements about the numbers above.

Proved here:
* `Lcount_rec`, `shk_rec3`   the two three-term recursions (they differ only in
                             the last term: `Σ_{R'} ∏_j` versus `∏_j Σ_{R'}`),
* `Lcount_eq_lam2`           a self-contained recursion for `|L|`,
* `Lcount_le_shk`            `|L| ≤ |all|` when `U` is open,
* `Lcount_eq_shk_iff`        for `S, T ≠ η` and `U` open: `|L| = |all| ↔ U` linear,
* `Rcount_eq_Lcount_rev`, `shk_rev`  `|R(S,T,U)| = |L(U,T,S)|`, and the mirrored
                             statements `Rcount_le_shk`, `Rcount_eq_shk_iff`,
* `assoc_of_leaf`, `assoc_of_lin`, `Lcount_eq_Rcount_self`,
* `Lcount_prune`             `|L|` sees `U` only through its vertex poset,
* `shk_C`, `Lcount_C`, `Rcount_C`  for corollas: `2^m+2^n+2^p`, `2+2^m+2^n`, `2+2^n+2^p`,
* `C_Lcount_eq_shk_iff`      `(C_m ⊗ C_n) ⊗ C_p` has all triple shuffles iff `p = 1`,
* `C_Lcount_eq_Rcount_iff`   the two bracketings of three corollas agree iff `m = p`,
* `minimal_noassoc`, `noassoc_L1_L1_C2`  minimality of `(L_1, L_1, C_2)`,
* `stump_breaks_le`          with a stump the inequality `|L| ≤ |all|` fails.
-/

namespace Tree

/-! ## Exponential bounds -/

namespace PTree

/-! ## Three corollas -/

/-- **All triple shuffles of three corollas: `2^m + 2^n + 2^p`.** -/
theorem shk_C (m n p : Nat) : shk [C m, C n, C p] = 2 ^ m + 2 ^ n + 2 ^ p := by
  unfold C
  rw [shk_rec3, prodList_map_replicate, prodList_map_replicate, prodList_map_replicate,
    shk_leaf_first, shk_leaf_mid, shk_leaf_last]
  have h := sh_C_C
  unfold C at h
  rw [h, h, h]

/-- **Left bracketing of three corollas: `2 + 2^m + 2^n`, independent of `p`.** -/
theorem Lcount_C (m n p : Nat) : Lcount (C m) (C n) (C p) = 2 ^ m + 2 ^ n + 2 := by
  unfold Lcount
  rw [shuffles_C_C]
  simp only [List.map_cons, List.map_nil, sumList, sh_CC_C]
  omega

/-- **Right bracketing of three corollas: `2 + 2^n + 2^p`, independent of `m`.** -/
theorem Rcount_C (m n p : Nat) : Rcount (C m) (C n) (C p) = 2 + 2 ^ n + 2 ^ p := by
  rw [Rcount_eq_Lcount_rev, Lcount_C]; omega

/-- **Referee's claim (true):** `(C_m ⊗ C_n) ⊗ C_p` has all triple shuffles iff `p = 1`. -/
theorem C_Lcount_eq_shk_iff (m n p : Nat) :
    Lcount (C m) (C n) (C p) = shk [C m, C n, C p] ↔ p = 1 := by
  rw [Lcount_C, shk_C]
  have := Nat.pow_right_inj (a := 2) (m := p) (n := 1) (by omega)
  simp only [Nat.pow_one] at this
  omega

theorem C_Rcount_eq_shk_iff (m n p : Nat) :
    Rcount (C m) (C n) (C p) = shk [C m, C n, C p] ↔ m = 1 := by
  rw [Rcount_C, shk_C]
  have := Nat.pow_right_inj (a := 2) (m := m) (n := 1) (by omega)
  simp only [Nat.pow_one] at this
  omega

/-- **The two bracketings of three corollas have the same count iff `m = p`.** -/
theorem C_Lcount_eq_Rcount_iff (m n p : Nat) :
    Lcount (C m) (C n) (C p) = Rcount (C m) (C n) (C p) ↔ m = p := by
  rw [Lcount_C, Rcount_C]
  have := Nat.pow_right_inj (a := 2) (m := m) (n := p) (by omega)
  omega

/-- The smallest non-associative example: `(L_1, L_1, C_2)` gives `6 ≠ 8`. -/
theorem noassoc_L1_L1_C2 :
    Lcount (C 1) (C 1) (C 2) = 6 ∧ Rcount (C 1) (C 1) (C 2) = 8 ∧ shk [C 1, C 1, C 2] = 8 := by
  rw [Lcount_C, Rcount_C, shk_C]; decide

/-- With any open `S, T`, the left count with a corolla does not depend on its
number of leaves and equals the count of all triple shuffles with `L_1 = C 1`. -/
theorem Lcount_C_right (S T : PTree) (p : Nat) : Lcount S T (C p) = shk [S, T, C 1] := by
  have hp : ∀ q : Nat, prune (C q) = some (Tree.node []) := by
    intro q; unfold C; rw [prune.eq_2]
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [List.replicate_succ, List.filterMap_cons_none (by rw [prune.eq_1])]; exact ih
  rw [Lcount_prune S T (C p) (C 1) (by rw [hp, hp])]
  apply Lcount_eq_shk_of_lin
  show IsLin (node [leaf])
  rw [IsLin.eq_3, IsLin.eq_1]; trivial

/-! ## Minimality of the corolla examples -/

theorem eq_zero_of_sumList_eq_zero {α : Type} (f : α → Nat) (l : List α)
    (h : sumList (l.map f) = 0) : ∀ x ∈ l, f x = 0 := fun x hx => by
  have := le_sumList_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩) (l := l.map f)
  omega

/-- A tree with exactly one vertex is a corolla. -/
theorem eq_C_of_size_one (T : PTree) (h : T.size = 1) : ∃ m, T = C m := by
  cases T with
  | leaf => simp [size] at h
  | node cs =>
    simp only [size] at h
    have h0 := eq_zero_of_sumList_eq_zero size cs (by omega)
    refine ⟨cs.length, ?_⟩
    unfold C
    congr 1
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun c hc => ?_⟩
    have := h0 c hc
    cases c with
    | leaf => rfl
    | node ds => simp [size] at this

theorem size_pos_of_node (cs : List PTree) : 1 ≤ (node cs).size := by simp [size]

/-- **Minimality.** If the two bracketings have different counts, the triple
has at least three vertices, and with exactly three it is a triple of corollas
`(C_m, C_n, C_p)` with `m ≠ p`; the smallest is `(L_1, L_1, C_2)` up to reversal. -/
theorem minimal_noassoc (S T U : PTree) (h : Lcount S T U ≠ Rcount S T U) :
    3 ≤ S.size + T.size + U.size ∧
    (S.size + T.size + U.size = 3 → ∃ m n p, S = C m ∧ T = C n ∧ U = C p ∧ m ≠ p) := by
  have hS : S ≠ leaf := fun e => h (by
    have := assoc_of_leaf S T U (Or.inl e); omega)
  have hT : T ≠ leaf := fun e => h (by
    have := assoc_of_leaf S T U (Or.inr (Or.inl e)); omega)
  have hU : U ≠ leaf := fun e => h (by
    have := assoc_of_leaf S T U (Or.inr (Or.inr e)); omega)
  have pos : ∀ X : PTree, X ≠ leaf → 1 ≤ X.size := fun X hX => by
    cases X with
    | leaf => exact absurd rfl hX
    | node cs => exact size_pos_of_node cs
  have a := pos S hS; have b := pos T hT; have c := pos U hU
  refine ⟨by omega, fun h3 => ?_⟩
  obtain ⟨m, eS⟩ := eq_C_of_size_one S (by omega)
  obtain ⟨n, eT⟩ := eq_C_of_size_one T (by omega)
  obtain ⟨p, eU⟩ := eq_C_of_size_one U (by omega)
  refine ⟨m, n, p, eS, eT, eU, fun hmp => h ?_⟩
  rw [eS, eT, eU, hmp]
  exact Lcount_eq_Rcount_self _ _

/-! ## The stump: why openness is needed -/

/-- With the stump `U = C_0` the inequality `|L| ≤ |all|` fails: the map from
iterated shuffles to triple shuffles is not injective. -/
theorem stump_breaks_le : shk [C 1, C 1, C 0] < Lcount (C 1) (C 1) (C 0) := by
  rw [shk_C, Lcount_C]; decide

/-! ## Sanity checks (kernel-free evaluation, only in examples) -/

def St2 : PTree := node [L1, L1]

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

def shRoot : PTree → PTree → Nat
  | leaf, _ => 0
  | node rs, A => prodList (rs.map fun r => sh r A)

def lam2 : PTree → PTree → List PTree → List PTree → Nat
  | S, T, as, leaf :: bs => lam2 S T as bs
  | S, T, as, node us :: bs => lam2 S T (node us :: as) bs + lam2 S T as (us ++ bs)
  | leaf, leaf, [], [] => 1
  | leaf, leaf, _ :: _, [] => 0
  | leaf, node ts, as, [] => prodList (ts.map fun t => lam2 leaf t [] as)
  | node ss, leaf, as, [] => prodList (ss.map fun s => lam2 s leaf [] as)
  | node ss, node ts, as, [] =>
    prodList (ss.map fun s => lam2 s (node ts) [] as) + prodList (ts.map fun t => lam2 (node ss) t [] as)
termination_by S T _ bs => (S.size + T.size, sumList (bs.map size), bs.length)
decreasing_by
  all_goals simp_wf
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [Prod.lex_def, sumList_append, sumList, size, true_and] at *
  all_goals omega

theorem prodList_map_mul {α : Type} (f g : α → Nat) : ∀ l : List α,
    prodList (l.map fun x => f x * g x) = prodList (l.map f) * prodList (l.map g)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, prodList, prodList_map_mul f g l, Nat.mul_assoc, Nat.mul_left_comm]

theorem prodList_append (a b : List Nat) : prodList (a ++ b) = prodList a * prodList b := by
  induction a with
  | nil => simp [prodList]
  | cons x xs ih => simp [prodList, ih, Nat.mul_assoc]

theorem prodList_swap {α β : Type} (F : α → β → Nat) (rs : List β) : ∀ as : List α,
    prodList (as.map fun a => prodList (rs.map fun r => F a r)) =
      prodList (rs.map fun r => prodList (as.map fun a => F a r))
  | [] => by simp only [List.map_nil, prodList]; exact (prodList_map_one rs).symm
  | a :: as => by
    simp only [List.map_cons, prodList]
    rw [prodList_swap F rs as, ← prodList_map_mul]

theorem sh_node_split (R : PTree) (us : List PTree) :
    sh R (node us) = shRoot R (node us) + prodList (us.map fun u => sh R u) := by
  cases R with
  | leaf =>
    rw [sh.eq_1, shRoot.eq_1, List.map_congr_left fun u _ => sh.eq_1 u, prodList_map_one]
  | node rs => rw [sh.eq_3, shRoot.eq_2]

/-- The value `lam2` is meant to compute. -/
def lamSum (S T : PTree) (as bs : List PTree) : Nat :=
  sumList ((shuffles S T).map fun R => prodList (as.map (shRoot R)) * prodList (bs.map (sh R)))

theorem lamSum_nil (S T : PTree) (bs : List PTree) :
    lamSum S T [] bs = sumList ((shuffles S T).map fun R => prodList (bs.map (sh R))) := by
  simp only [lamSum, List.map_nil, prodList, Nat.one_mul]

theorem shuffles_leaf_right : ∀ S : PTree, shuffles S leaf = [S]
  | leaf => by rw [shuffles.eq_1]
  | node _ => by rw [shuffles.eq_2]

theorem shRoot_node_sum (ss : List PTree) (f : PTree → List PTree) (as : List PTree) :
    sumList (((listProd (ss.map f)).map node).map fun R =>
        prodList (as.map (shRoot R)) * prodList ([].map (sh R))) =
      prodList (ss.map fun s => sumList ((f s).map fun r => prodList (as.map (sh r)))) := by
  have hR : ∀ rs : List PTree, as.map (shRoot (node rs)) =
      as.map fun a => prodList (rs.map fun r => sh r a) := fun _ => rfl
  rw [List.map_map]
  simp only [Function.comp_def, List.map_nil, prodList, Nat.mul_one, hR]
  rw [List.map_congr_left fun rs _ => prodList_swap (fun a r => sh r a) rs as,
    sum_listProd (fun r => prodList (as.map fun a => sh r a)), List.map_map]
  rfl

theorem lam2_eq : ∀ (S T : PTree) (as bs : List PTree), lam2 S T as bs = lamSum S T as bs
  | S, T, as, leaf :: bs => by
    rw [lam2.eq_1, lam2_eq S T as bs]
    unfold lamSum
    congr 1; apply List.map_congr_left; intro R _
    rw [List.map_cons, prodList, sh_leaf_right, Nat.one_mul]
  | S, T, as, node us :: bs => by
    rw [lam2.eq_2, lam2_eq S T (node us :: as) bs, lam2_eq S T as (us ++ bs)]
    unfold lamSum
    rw [← sumList_map_add]
    congr 1; apply List.map_congr_left; intro R _
    simp only [List.map_cons, List.map_append, prodList, prodList_append, sh_node_split R us,
      Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  | leaf, leaf, [], [] => by
    rw [lam2.eq_3]; simp [lamSum, shuffles.eq_1, prodList, sumList]
  | leaf, leaf, a :: as, [] => by
    rw [lam2.eq_4]; simp [lamSum, shuffles.eq_1, shRoot.eq_1, prodList, sumList]
  | leaf, node ts, as, [] => by
    rw [lam2.eq_5]
    simp only [lamSum, shuffles.eq_1, List.map_cons, List.map_nil, prodList, sumList, Nat.mul_one,
      Nat.add_zero]
    show _ = prodList (as.map fun a => prodList (ts.map fun r => sh r a))
    rw [prodList_swap (fun a r => sh r a) ts as]
    congr 1; apply List.map_congr_left; intro t ht
    rw [lam2_eq leaf t [] as, lamSum_nil, shuffles.eq_1]
    simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
  | node ss, leaf, as, [] => by
    rw [lam2.eq_6]
    simp only [lamSum, shuffles.eq_2, List.map_cons, List.map_nil, prodList, sumList, Nat.mul_one,
      Nat.add_zero]
    show _ = prodList (as.map fun a => prodList (ss.map fun r => sh r a))
    rw [prodList_swap (fun a r => sh r a) ss as]
    congr 1; apply List.map_congr_left; intro s hs
    rw [lam2_eq s leaf [] as, lamSum_nil, shuffles_leaf_right]
    simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
  | node ss, node ts, as, [] => by
    rw [lam2.eq_7]
    have e : lamSum (node ss) (node ts) as [] =
        sumList ((((listProd (ss.map fun s => shuffles s (node ts))).map node) ++
          ((listProd (ts.map fun t => shuffles (node ss) t)).map node)).map fun R =>
            prodList (as.map (shRoot R)) * prodList ([].map (sh R))) := by
      rw [lamSum, ← shuffles.eq_3]
    rw [e, List.map_append, sumList_append, shRoot_node_sum, shRoot_node_sum,
      List.map_congr_left fun s _ => (lam2_eq s (node ts) [] as).trans (lamSum_nil _ _ _),
      List.map_congr_left fun t _ => (lam2_eq (node ss) t [] as).trans (lamSum_nil _ _ _)]
termination_by S T _ bs => (S.size + T.size, sumList (bs.map size), bs.length)
decreasing_by
  all_goals simp_wf
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [Prod.lex_def, sumList_append, sumList, size, true_and] at *
  all_goals omega

/-- **A recursion for `|L|` analogous to `shk`**: `|L(S,T,U)| = lam2 S T [] [U]`. -/
theorem Lcount_eq_lam2 (S T U : PTree) : Lcount S T U = lam2 S T [] [U] := by
  rw [lam2_eq, lamSum_nil]
  simp only [Lcount, List.map_cons, List.map_nil, prodList, Nat.mul_one]

/-- The same for the right count: `|R(S,T,U)| = lam2 U T [] [S]`. -/
theorem Rcount_eq_lam2 (S T U : PTree) : Rcount S T U = lam2 U T [] [S] := by
  rw [Rcount_eq_Lcount_rev, Lcount_eq_lam2]

theorem Lam_eq_lam2 (S T : PTree) (us : List PTree) : Lam S T us = lam2 S T [] us := by
  rw [lam2_eq, lamSum_nil]; rfl

example : lam2 (node [L1]) (node [L1]) [] [node [L1, L1]] = Lcount (node [L1]) (node [L1]) (node [L1, L1]) := by
  native_decide

end PTree
end Tree
