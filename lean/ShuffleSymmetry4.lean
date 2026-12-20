import ShuffleSymmetry3

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Palindromic rank polynomials IV: brooms with a long stem (Lean 4 core, no Mathlib)

Self-contained. Everything up to `coeff_rankPolyT` (plus `leaves_chain`, `eqBelow_symm`,
`trunc_chain_ge` and `not_pal_of_coeff`) is copied verbatim from `ShuffleSymmetry3.lean`
(trees as vertex posets, `rankPoly S T` the coefficient list of `F_{S,T}(q)` given by the
`q`-recursion, the reversal law, `palindromic_iff_comm`, congruences modulo `q^n`
(`EqBelow`), the truncation lemmas `eqBelow_trunc` and `coeff_trunc_next`, `eqBelow_single`,
`eqBelow_root`, `eqBelow_stem`, and the evaluators `rankPolyF`, `rankPolyT`).

New here (draft `latex/extensiones/borradores/brooms.tex`), for the brooms
`broom k m = C₁^k[St_m]` and, more generally, for `stem k X` with `X` a tree whose root has
at least two children:

* **stabilisation of the stem** (`coeff_stem_left_stable`, `coeff_stem_right_stable`,
  `not_palindromic_stem_of_coeff`): the coefficients `c_j`, `j ≤ k + 1`, of
  `F_{stem k X, U}` and of `F_{U, stem k X}` do not change when the stem is lengthened, so a
  first asymmetric coefficient `c_j` with `j ≤ k + 1` stays asymmetric for every longer stem;
* **the low coefficients of a palindromic pair** (`palindromic_stem_low`,
  `palindromic_stem_next`): if `F_{stem k X, U}` is palindromic, then
  `c_j(stem k X, U) = c_j(U, L_{j})` for `j ≤ k + 1` (these are the coefficients `h_j(U)` of the
  hook series of `U`) and `c_{k+2}(stem k X, U) = c_{k+2}(U, L_{k+2}) + w_U (r - 1)`, where
  `r` is the number of children of the root of `X`;
* **uniqueness of the stem** (`palindromic_stem_unique`): for a fixed `U`, `F_{stem k X, U}`
  is palindromic for at most one `k`;
* the arithmetic of the "large regime" of the draft: the ideal counts of the six bottom
  parts (`ideals_B1`, …, `ideals_B6`, kernel computations of `F_{C,B} = I_B`) and the three
  quadratic identities that have no solutions (`trunk2_impossible`, `trunk5_impossible`,
  `trunk6_impossible`);
* two near misses, closed for every stem (`not_palindromic_E1`, `not_palindromic_E2`):
  `E1 = C₂[L₆, C₁[C₂[L₄, C₂[L₄, L₄]]]]` (`m = 4`) against `C₁^k[St₄]`, whose asymmetric (numerically the first such)
  coefficient is `c₇ = c_{k+4}` for `k = 3`, and
  `E2 = C₂[C₁⁴[C₃[L₃, L₃, L₃]], C₁³[C₂[L₃, C₂[L₃, L₃]]]]` (`m = 6`) against `C₁^k[St₆]`, with
  asymmetric (numerically the first such) coefficient `c₈ = c_{k+3}` for `k = 5`.

The general theorem of the draft (brooms with `k ≥ 3` against every tree) is proved on paper;
its small-`m` part is a finite search done by `scripts/shuffle_symmetry4.py`, not in Lean.

No `sorry`, only Lean's standard axioms; `native_decide` appears only in the `example`s
at the end.
-/

namespace Tree

/-! ## Stabilisation of the stem -/

/-- Lengthening the stem of the first tree does not change `c_j`, `j ≤ k + 1`. -/
theorem coeff_stem_left_stable (X U : Tree) {k k' j : Nat} (hk : k ≤ k') (hj : j ≤ k + 1) :
    coeff (rankPoly (stem k' X) U) j = coeff (rankPoly (stem k X) U) j :=
  eqBelow_stem X U k k' hk j (by have := size_pos X; omega)

/-- Lengthening the stem of the second tree does not change `c_j`, `j ≤ k + 1`: these
coefficients only see `trunc k (stem k' X) = chain k`. -/
theorem coeff_stem_right_stable (X U : Tree) {k k' j : Nat} (hk : k ≤ k') (hj : j ≤ k + 1) :
    coeff (rankPoly U (stem k' X)) j = coeff (rankPoly U (stem k X)) j := by
  have h1 := eqBelow_trunc k U (stem k' X) j (by omega)
  have h2 := eqBelow_trunc k U (stem k X) j (by omega)
  rw [trunc_stem X k k' hk] at h1
  rw [trunc_stem X k k (Nat.le_refl k)] at h2
  rw [h1, h2]

/-- **Stabilisation.** If the first tree is `stem k X` and `c_j` is asymmetric for some
`j ≤ k + 1`, then `F_{stem k' X, U}` is not palindromic for any `k' ≥ k`. -/
theorem not_palindromic_stem_of_coeff (X U : Tree) {k j : Nat} (hj : j ≤ k + 1)
    (h : coeff (rankPoly (stem k X) U) j ≠ coeff (rankPoly U (stem k X)) j) :
    ∀ k', k ≤ k' → ¬ Palindromic (rankPoly (stem k' X) U) := fun k' hk =>
  not_pal_of_coeff j (by
    rw [coeff_stem_left_stable X U hk hj, coeff_stem_right_stable X U hk hj]
    exact h)

/-! ## The low coefficients of a palindromic pair `(stem k X, U)`

`c_j(U, L_{j})` (the coefficient `h_j(U)` of the hook series of `U`) is written
`coeff (rankPoly U (chain j)) j`, since `chain j` has `j + 1` vertices. -/

theorem level_chain_succ (k : Nat) : level (k + 1) (chain (k + 1)) = 1 := by
  rw [chain_eq_stem]; exact level_stem_le _ (k + 1) (k + 1) (Nat.le_refl _)

/-- `c_j(U, L_{k+1}) = c_j(U, L_{j})` for `j ≤ k + 1`. -/
theorem coeff_chain_stable (U : Tree) {k j : Nat} (hj : j ≤ k + 1) :
    coeff (rankPoly U (chain k)) j = coeff (rankPoly U (chain j)) j := by
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · rw [show j = 0 by omega, coeff_rankPoly_zero, coeff_rankPoly_zero]
  · -- both equal `c_j(U, chain (j - 1))`
    have e1 := eqBelow_trunc (j - 1) U (chain k) j (by omega)
    have e2 := eqBelow_trunc (j - 1) U (chain j) j (by omega)
    rw [trunc_chain_ge (j - 1) k (by omega)] at e1
    rw [trunc_chain_ge (j - 1) j (by omega)] at e2
    rw [e1, e2]

/-- If `F_{stem k X, U}` is palindromic, `c_j(stem k X, U) = h_j(U)` for `j ≤ k + 1`. -/
theorem palindromic_stem_low (X U : Tree) {k : Nat}
    (h : Palindromic (rankPoly (stem k X) U)) :
    ∀ j, j ≤ k + 1 → coeff (rankPoly (stem k X) U) j = coeff (rankPoly U (chain j)) j := by
  intro j hj
  rw [(palindromic_iff_comm _ _).mp h]
  have e := eqBelow_trunc k U (stem k X) j (by omega)
  rw [trunc_stem X k k (Nat.le_refl k)] at e
  rw [e, coeff_chain_stable U hj]

/-- If `F_{stem k X, U}` is palindromic and the root of `X` has `r` children, then
`c_{k+2}(stem k X, U) = h_{k+2}(U) + w_U (r - 1)` (written without subtraction). -/
theorem palindromic_stem_next (xs : List Tree) (U : Tree) {k : Nat}
    (h : Palindromic (rankPoly (stem k (node xs)) U)) :
    coeff (rankPoly (stem k (node xs)) U) (k + 2) + leaves U =
      coeff (rankPoly U (chain (k + 2))) (k + 2) + leaves U * xs.length := by
  rw [(palindromic_iff_comm _ _).mp h, coeff_trunc_next k U (stem k (node xs)),
    trunc_stem _ k k (Nat.le_refl k), level_stem_succ, level_one]
  have e1 := coeff_trunc_next k U (chain (k + 1))
  rw [trunc_chain_ge k (k + 1) (by omega), level_chain_succ, Nat.mul_one] at e1
  have e2 := coeff_chain_stable U (k := k + 1) (j := k + 2) (by omega)
  omega

/-- **Uniqueness of the stem.** If the root of `X` has at least two children, then for a
fixed tree `U` the polynomial `F_{stem k X, U}` is palindromic for at most one `k`. -/
theorem palindromic_stem_unique (xs : List Tree) (hxs : 2 ≤ xs.length) (U : Tree)
    {k k' : Nat} (hk : k < k') (h : Palindromic (rankPoly (stem k (node xs)) U))
    (h' : Palindromic (rankPoly (stem k' (node xs)) U)) : False := by
  have a1 := palindromic_stem_next xs U h
  have a2 := palindromic_stem_low (node xs) U h' (k + 2) (by omega)
  have hX : 2 ≤ (node xs).size := by
    have : 1 ≤ sumList (xs.map size) := by
      cases xs with
      | nil => simp at hxs
      | cons x xs' => have := size_pos x; simp only [List.map, sumList]; omega
    simp only [size]; omega
  have a3 := eqBelow_stem (node xs) U k k' (Nat.le_of_lt hk) (k + 2) (by omega)
  rw [a3] at a2
  have hw := leaves_pos U
  have hm : leaves U * 2 ≤ leaves U * xs.length := Nat.mul_le_mul_left _ hxs
  omega

/-! ## Brooms -/

/-- The broom `C₁^k[St_m]`. -/
def broom (k m : Nat) : Tree := stem k (star m)

theorem sumList_size_replicate : ∀ m : Nat,
    sumList ((List.replicate m (node [])).map size) = m
  | 0 => rfl
  | m + 1 => by
    show (node []).size + sumList ((List.replicate m (node [])).map size) = m + 1
    rw [sumList_size_replicate m, size_nil]; omega

theorem size_star (m : Nat) : (star m).size = m + 1 := by
  unfold star
  simp only [size]
  rw [sumList_size_replicate]; omega

theorem size_broom (k m : Nat) : (broom k m).size = k + m + 1 := by
  rw [broom, size_stem, size_star]; omega

/-- For brooms, `palindromic_stem_unique` reads: for a fixed `U` and `m ≥ 2`,
`F_{C₁^k[St_m], U}` is palindromic for at most one `k`. -/
theorem broom_palindromic_unique (m : Nat) (hm : 2 ≤ m) (U : Tree) {k k' : Nat}
    (hk : k < k') (h : Palindromic (rankPoly (broom k m) U))
    (h' : Palindromic (rankPoly (broom k' m) U)) : False :=
  palindromic_stem_unique (List.replicate m (node [])) (by rw [List.length_replicate]; exact hm)
    U hk h h'

/-! ## The arithmetic of the large regime

The six possible bottom parts `B = T_{(κ-1)}` of the draft (Lemma `lema:fondo`), as
trees: `I_B = F_{C,B}` is `rankPoly (node []) B`. The kernel computes its coefficients
through `rankPolyT`. -/

def B1 : Tree := node [chain 2, chain 2]

def B2 : Tree := node [chain 2, node [node [node [], node []]]]

def B3 : Tree := node [chain 2, stem 2 (node [node [], node []])]

def B4 : Tree := node [chain 3, chain 3]

def B5 : Tree := node [chain 2, stem 2 (node [chain 1, chain 1])]

def B6 : Tree := node [chain 4, stem 3 (node [node [], node []])]

/-- Ideal counts of `B1 = C₂[L₃, L₃]` (`κ = 5`, `ℓ = 3`): `I₅ = 3`, `I₆ = 2`. -/
theorem ideals_B1 : (List.range 7).map (fun j => coeff (rankPolyT 7 30 (node []) B1) j) =
    [1, 1, 2, 3, 4, 3, 2] := by decide +kernel

/-- `B2 = C₂[L₃, C₁[C₂[C, C]]]` (`κ = 5`, `ℓ ≥ 4`): `I₅ = 5`, `I₆ = 4`. -/
theorem ideals_B2 : (List.range 7).map (fun j => coeff (rankPolyT 7 30 (node []) B2) j) =
    [1, 1, 2, 3, 5, 5, 4] := by decide +kernel

/-- `B3 = C₂[L₃, C₁²[C₂[C, C]]]` (`κ = 6`, `ℓ = 3`): `I₆ = 5`, `I₇ = 4`. -/
theorem ideals_B3 : (List.range 8).map (fun j => coeff (rankPolyT 8 30 (node []) B3) j) =
    [1, 1, 2, 3, 4, 5, 5, 4] := by decide +kernel

/-- `B4 = C₂[L₄, L₄]` (`κ = 6`, `ℓ = 3`): `I₆ = 4`, `I₇ = 3`. -/
theorem ideals_B4 : (List.range 8).map (fun j => coeff (rankPolyT 8 30 (node []) B4) j) =
    [1, 1, 2, 3, 4, 5, 4, 3] := by decide +kernel

/-- `B5 = C₂[L₃, C₁²[C₂[L₂, L₂]]]` (`κ = 7`, `ℓ = 3`): `I₇ = 8`, `I₈ = 8`. -/
theorem ideals_B5 : (List.range 9).map (fun j => coeff (rankPolyT 9 30 (node []) B5) j) =
    [1, 1, 2, 3, 4, 5, 7, 8, 8] := by decide +kernel

/-- `B6 = C₂[L₅, C₁³[C₂[C, C]]]` (`κ = 7`, `ℓ = 3`): `I₇ = 7`, `I₈ = 6`. -/
theorem ideals_B6 : (List.range 9).map (fun j => coeff (rankPolyT 9 30 (node []) B6) j) =
    [1, 1, 2, 3, 4, 5, 7, 7, 6] := by decide +kernel

/-- The identity of the bottom part `B2` has no solution:
`a(b+c-1) + (b-2)(c-2) = 1 - z - e` with `a, b, c ≥ 1`, written without subtraction. -/
theorem trunk2_impossible (a b c z e : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a * b + a * c + b * c + 3 + z + e ≠ a + 2 * b + 2 * c := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = w + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The identity of `B5`: `(b-1)(c-1) + z + e = 0` together with
`b = 1 ∨ c = 1 → z ≥ 1` has no solution (`b, c ≥ 1`). -/
theorem trunk5_impossible (b c z e : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hz : b = 1 ∨ c = 1 → 1 ≤ z) : b * c + z + e ≠ b + c - 1 := by
  have h6 : (b - 1) * (c - 1) + b + c = b * c + 1 := by
    have e1 : b = (b - 1) + 1 := by omega
    have e2 : c = (c - 1) + 1 := by omega
    generalize b - 1 = x at e1 ⊢
    generalize c - 1 = y at e2 ⊢
    subst e1; subst e2; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  intro h
  have hp : (b - 1) * (c - 1) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hp with h1 | h1
  · have := hz (Or.inl (by omega)); omega
  · have := hz (Or.inr (by omega)); omega

/-- The identity of `B6`: `a(b+c-1) + (b-2)(c-2) = 2 - e` with `a ≥ 2`, `b, c ≥ 1`. -/
theorem trunk6_impossible (a b c e : Nat) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a * b + a * c + b * c + 2 + e ≠ a + 2 * b + 2 * c := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 2 := ⟨a - 2, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = w + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-! ## Two near misses, closed for every stem -/

/-- `E1 = C₂[L₆, C₁[C₂[L₄, C₂[L₄, L₄]]]]`: 22 vertices, 4 maximal vertices, an exceptional
tree of `prop:escobas` that is not a spider. -/
def E1 : Tree := node [chain 5, node [node [chain 3, node [chain 3, chain 3]]]]

/-- `E2 = C₂[C₁⁴[C₃[L₃, L₃, L₃]], C₁³[C₂[L₃, C₂[L₃, L₃]]]]`: 29 vertices, 6 maximal
vertices. -/
def E2 : Tree :=
  node [stem 4 (node [chain 2, chain 2, chain 2]), stem 3 (node [chain 2, node [chain 2, chain 2]])]

theorem size_E1 : E1.size = 22 := by simp [E1, size, sumList, size_chain]

theorem size_E2 : E2.size = 29 := by simp [E2, size, sumList, size_chain, size_stem]

/-- For `k = 3` the asymmetric (numerically the first such) coefficient of `(C₁³[St₄], E1)` is `c₇ = c_{k+4}`
(`1465` against `1442`); `c₀, …, c₆` coincide. -/
theorem cert_E1_k3 : coeff (rankPolyT 8 40 (broom 3 4) E1) 7 = 1465 ∧
    coeff (rankPolyT 8 40 E1 (broom 3 4)) 7 = 1442 := by decide +kernel

/-- For `k = 4`, `c₅` already differs (`261` against `249`). -/
theorem cert_E1_k4 : coeff (rankPolyT 6 40 (broom 4 4) E1) 5 = 261 ∧
    coeff (rankPolyT 6 40 E1 (broom 4 4)) 5 = 249 := by decide +kernel

theorem not_palindromic_E1 : ∀ k : Nat, 3 ≤ k → ¬ Palindromic (rankPoly (broom k 4) E1) := by
  intro k hk
  rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | h4
  · have s : (broom 3 4).size + E1.size ≤ 40 := by rw [size_broom, size_E1]; omega
    apply not_pal_of_coeff 7
    rw [coeff_rankPolyT (K := 8) (by omega) s,
      coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s),
      cert_E1_k3.1, cert_E1_k3.2]
    decide
  · have s : (broom 4 4).size + E1.size ≤ 40 := by rw [size_broom, size_E1]; omega
    refine not_palindromic_stem_of_coeff (star 4) E1 (k := 4) (j := 5) (by omega) ?_ k h4
    show coeff (rankPoly (broom 4 4) E1) 5 ≠ coeff (rankPoly E1 (broom 4 4)) 5
    rw [coeff_rankPolyT (K := 6) (by omega) s,
      coeff_rankPolyT (K := 6) (by omega) (by rw [Nat.add_comm]; exact s),
      cert_E1_k4.1, cert_E1_k4.2]
    decide

/-- `(C₁^k[St₆], E2)`: the asymmetric (numerically the first such) coefficient is `c₅` (`k = 3`), `c₆` (`k = 4`),
`c₈ = c_{k+3}` (`k = 5`, `13111` against `13128`) and `c₇` (`k ≥ 6`). -/
theorem cert_E2 :
    (coeff (rankPolyT 6 50 (broom 3 6) E2) 5, coeff (rankPolyT 6 50 E2 (broom 3 6)) 5) =
      (876, 906) ∧
    (coeff (rankPolyT 7 50 (broom 4 6) E2) 6, coeff (rankPolyT 7 50 E2 (broom 4 6)) 6) =
      (2288, 2318) ∧
    (coeff (rankPolyT 9 50 (broom 5 6) E2) 8, coeff (rankPolyT 9 50 E2 (broom 5 6)) 8) =
      (13111, 13128) ∧
    (coeff (rankPolyT 8 50 (broom 6 6) E2) 7, coeff (rankPolyT 8 50 E2 (broom 6 6)) 7) =
      (5611, 5581) := by decide +kernel

theorem not_palindromic_E2 : ∀ k : Nat, 3 ≤ k → ¬ Palindromic (rankPoly (broom k 6) E2) := by
  intro k hk
  have s : ∀ k, k ≤ 6 → (broom k 6).size + E2.size ≤ 50 := fun k hk => by
    rw [size_broom, size_E2]; omega
  have s' : ∀ k, k ≤ 6 → E2.size + (broom k 6).size ≤ 50 := fun k hk => by
    rw [Nat.add_comm]; exact s k hk
  obtain ⟨c3, c4, c5, c6⟩ := cert_E2
  simp only [Prod.mk.injEq] at c3 c4 c5 c6
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | h6
  · apply not_pal_of_coeff 5
    rw [coeff_rankPolyT (K := 6) (by omega) (s 3 (by omega)),
      coeff_rankPolyT (K := 6) (by omega) (s' 3 (by omega)), c3.1, c3.2]
    decide
  · apply not_pal_of_coeff 6
    rw [coeff_rankPolyT (K := 7) (by omega) (s 4 (by omega)),
      coeff_rankPolyT (K := 7) (by omega) (s' 4 (by omega)), c4.1, c4.2]
    decide
  · apply not_pal_of_coeff 8
    rw [coeff_rankPolyT (K := 9) (by omega) (s 5 (by omega)),
      coeff_rankPolyT (K := 9) (by omega) (s' 5 (by omega)), c5.1, c5.2]
    decide
  · refine not_palindromic_stem_of_coeff (star 6) E2 (k := 6) (j := 7) (by omega) ?_ k h6
    show coeff (rankPoly (broom 6 6) E2) 7 ≠ coeff (rankPoly E2 (broom 6 6)) 7
    rw [coeff_rankPolyT (K := 8) (by omega) (s 6 (by omega)),
      coeff_rankPolyT (K := 8) (by omega) (s' 6 (by omega)), c6.1, c6.2]
    decide

/-! ## Examples -/

/-- For `k = 3` the coefficients `c₀, …, c₆` of `(C₁³[St₄], E1)` coincide. -/
example : (List.range 7).map (coeff (rankPoly (broom 3 4) E1)) =
    (List.range 7).map (coeff (rankPoly E1 (broom 3 4))) := by native_decide

example : ¬ Palindromic (rankPoly (broom 5 6) E2) := not_palindromic_E2 5 (by decide)

end Tree
