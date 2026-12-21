import ShuffleSymmetry5

/-!
# Palindromic rank polynomials VI: case (B) of the long-stem theorem for every top
(Lean 4 core, no Mathlib)

Imports `ShuffleSymmetry5.lean` (`rankPoly`, `rankPolyT`, `coeff_rankPolyT`, `stem`, `chain`,
`eqLegs`, `not_palindromic_stem_of_coeff`).

Companion of `wip/round18/sim6/sim6.tex` (`teo:sim6B`: if every maximal vertex of `S` has a
sibling, `S` has a long stem and `T` is in the exceptional class, `F_{S,T}` is not
palindromic). Proved here:

* the integer arithmetic that closes each level of the proof, as general statements (all `∀`):
  `sim6_delta3_pos`, `sim6_delta3_zero` (level 3), `sim6_level_sigma` (level `σ`),
  `sim6_level5`, `sim6_level6`, `sim6_level7a`, `sim6_level7b` (the case `σ = 4`);
* kernel certificates (no `native_decide`), each for all `k ≥ 6` at once through the
  stabilisation of the stem: the two routes of the case `σ = 4`
  (`not_palindromic_sim6a`: `X = C₂[St₃, St₃]`; `not_palindromic_sim6b`:
  `X = C₂[C₁[St₃], C₁[St₃]]`) and the broom `C₁^k[St₃]` (`not_palindromic_sim6broom`),
  each against a tree `T` built to pass the levels `3, …, 6`; the first asymmetric
  coefficient is `c₇` in the three cases.

The factorisation `F_{S,T} = I_T^w ∏_u Φ_u` and the level equations are proved on paper and
checked by `scripts/shuffle_symmetry6.py`, not in Lean.

No `sorry`, only Lean's standard axioms; `native_decide` appears only in the `example`s
at the end.
-/

namespace Tree

/-! ## Arithmetic -/

theorem sim6_mul_le {w c θ : Int} (hw : 0 ≤ w) (h : c ≤ θ) : w * c ≤ w * θ :=
  Int.mul_le_mul_of_nonneg_left h hw

/-- `w * θ` lies in `[w, ∞)` if `θ ≥ 1`, in `(-∞, -w]` if `θ ≤ -1`. -/
theorem sim6_mul_cases (w θ : Int) (hw : 0 ≤ w) :
    θ = 0 ∨ (1 ≤ θ ∧ w ≤ w * θ) ∨ (θ ≤ -1 ∧ w * θ ≤ -w) := by
  rcases Int.lt_trichotomy θ 0 with h | h | h
  · have := sim6_mul_le hw (show θ ≤ -1 by omega)
    right; right; refine ⟨by omega, ?_⟩
    have e : w * (-1) = -w := by rw [Int.mul_neg, Int.mul_one]
    omega
  · left; exact h
  · have := sim6_mul_le hw (show 1 ≤ θ by omega)
    right; left; refine ⟨by omega, ?_⟩
    rw [Int.mul_one] at this; exact this

/-- Level 3, `ν₃(S) ≥ 1`: `Δ₃ = w (δ₃ - 1) + ν₃(S) - ν₃(T) > 0` (as `δ₃(T) ≥ 2`, `ν₃(T) ≤ w`). -/
theorem sim6_delta3_pos (w δ a b : Int) (hw : 0 ≤ w) (hδ : 2 ≤ δ) (hb : b ≤ w) (ha : 1 ≤ a) :
    0 < w * (δ - 1) + a - b := by
  have := sim6_mul_le hw (show 1 ≤ δ - 1 by omega)
  rw [Int.mul_one] at this; omega

/-- Level 3, `ν₃(S) = 0`: `Δ₃ = 0` forces `δ₃(T) = 2` and `ν₃(T) = w`. -/
theorem sim6_delta3_zero (w δ b : Int) (hw : 1 ≤ w) (hδ : 2 ≤ δ) (hb : b ≤ w)
    (h : w * (δ - 1) - b = 0) : δ = 2 ∧ b = w := by
  rcases sim6_mul_cases w (δ - 2) (by omega) with h0 | ⟨_, h1⟩ | ⟨h1, _⟩
  · have : δ - 1 = 1 := by omega
    rw [this, Int.mul_one] at h; omega
  · have e : w * (δ - 1) = w * (δ - 2) + w := by
      rw [show δ - 1 = (δ - 2) + 1 by omega, Int.mul_add, Int.mul_one]
    omega
  · omega

/-- Level `σ` (the first non-isolated level of the crown): `w θ + s = ν_σ(T)` with
`1 ≤ s < w` and `0 ≤ ν_σ(T) ≤ w` forces `θ = 0` and `ν_σ(T) = s`. -/
theorem sim6_level_sigma (w s ν θ : Int) (hs : 1 ≤ s) (hsw : s < w) (h0 : 0 ≤ ν) (h1 : ν ≤ w)
    (h : w * θ + s = ν) : θ = 0 ∧ ν = s := by
  rcases sim6_mul_cases w θ (by omega) with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
  · subst h0; rw [Int.mul_zero] at h; omega
  · omega
  · omega

/-- `σ = 4`, level 5: `w θ₅ + 3s + a + b = ν₅(T)` with `ν₅(T) ≤ ν₄(T) = s`. -/
theorem sim6_level5 (w s a b ν θ : Int) (hs : 1 ≤ s) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ s)
    (hw : 3 * s + 4 * a ≤ w) (hν0 : 0 ≤ ν) (hν : ν ≤ s) (h : w * θ + (3 * s + a + b) = ν) :
    θ = -1 ∧ ν = 3 * s + a + b - w := by
  rcases sim6_mul_cases w (θ + 1) (by omega) with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
  · have : θ = -1 := by omega
    subst this
    have e : w * (-1) = -w := by rw [Int.mul_neg, Int.mul_one]
    omega
  all_goals
    have e : w * θ = w * (θ + 1) - w := by rw [Int.mul_add, Int.mul_one]; omega
    omega

/-- `σ = 4`, level 6: `w θ₆ + 3s + 4a + 3b + ν₆(S) = ν₆(T)` with `ν₆(T) ≤ ν₅(T)`,
`ν₅(T) = 3s + a + b - w` and `θ₆ ≥ -2` (as `δ₆ = 3 + θ₆ ≥ 1`). -/
theorem sim6_level6 (w s a b n6 ν5 ν6 θ : Int) (hs : 1 ≤ s) (ha : 0 ≤ a) (hb0 : 0 ≤ b)
    (hw : 3 * s + 4 * a ≤ w) (hn6 : 0 ≤ n6) (h5 : ν5 = 3 * s + a + b - w) (h60 : 0 ≤ ν6)
    (h65 : ν6 ≤ ν5) (hθ : -2 ≤ θ) (h : w * θ + (3 * s + 4 * a + 3 * b + n6) = ν6) :
    (θ = -1 ∧ a = 0 ∧ b = 0 ∧ n6 = 0 ∧ w = 3 * s ∧ ν5 = 0 ∧ ν6 = 0) ∨ θ = -2 := by
  rcases sim6_mul_cases w (θ + 1) (by omega) with h0 | ⟨_, h2⟩ | ⟨_, h2⟩
  · have : θ = -1 := by omega
    subst this
    have e : w * (-1) = -w := by rw [Int.mul_neg, Int.mul_one]
    left; omega
  · have e : w * θ = w * (θ + 1) - w := by rw [Int.mul_add, Int.mul_one]; omega
    omega
  · right; omega

/-- `σ = 4`, level 7, route `θ₆ = -1`: `w θ₇ - 2s + ν₇(S) = ν₇(T)` with `w = 3s`, `θ₇ = δ₇ ≥ 2`
and `2 ν₇(T) ≤ w` is impossible. -/
theorem sim6_level7a (w s θ ν n7 : Int) (hs : 1 ≤ s) (hw : w = 3 * s) (hθ : 2 ≤ θ)
    (hν : 0 ≤ ν) (hν2 : 2 * ν ≤ w) (hn : 0 ≤ n7) (h : w * θ + (-2 * s + n7) = ν) : False := by
  have := sim6_mul_le (show 0 ≤ w by omega) hθ
  have e : w * 2 = 2 * w := by rw [Int.mul_comm]
  omega

/-- `σ = 4`, level 7, route `θ₆ = -2`: with `ν₆(T) = 3s + 4a + 3b + ν₆(S) - 2w`,
`2 ν₇(T) ≤ 2 ν₆(T) + (w - s - 1)`, `W₆ ≥ 3 ν₆(S)` and `θ₇ = δ₇ - 1 ≥ 0`, the equation
`w θ₇ + (-2s + 6a + 3b + W₆ + ν₇(S)) = ν₇(T)` is impossible. -/
theorem sim6_level7b (w s a b n6 W6 n7 ν6 ν7 θ : Int) (hs : 1 ≤ s) (ha : 0 ≤ a)
    (hw : 3 * s + 4 * a ≤ w) (hn6 : 0 ≤ n6) (hW : 3 * n6 ≤ W6) (hn7 : 0 ≤ n7)
    (h6 : ν6 = 3 * s + 4 * a + 3 * b + n6 - 2 * w) (h7 : 2 * ν7 ≤ 2 * ν6 + (w - s - 1))
    (hθ : 0 ≤ θ) (h : w * θ + (-2 * s + 6 * a + 3 * b + W6 + n7) = ν7) : False := by
  have := sim6_mul_le (show 0 ≤ w by omega) hθ
  rw [Int.mul_zero] at this
  omega

/-! ## Kernel certificates: trees that pass the levels `3, …, 6` -/

/-- `C₂[St₃, St₃]` and `T = C₂[L₃, C₁³[C₂[L₄, C₄[L₃, L₃, L₃, L₄]]]]` (route `θ₆ = -1`). -/
def X6a : Tree := node [eqLegs 3 0, eqLegs 3 0]
def T6a : Tree := node [chain 2, stem 3 (node [chain 3, node [chain 2, chain 2, chain 2, chain 3]])]

/-- `C₂[C₁[St₃], C₁[St₃]]` and `T = C₂[L₃, C₁⁴[C₅[L₃, L₃, L₃, L₅, L₅]]]` (route `θ₆ = -2`). -/
def X6b : Tree := node [stem 1 (eqLegs 3 0), stem 1 (eqLegs 3 0)]
def T6b : Tree := node [chain 2, stem 4 (node [chain 2, chain 2, chain 2, chain 4, chain 4])]

/-- The broom `C₁^k[St₃]` and `T = C₂[L₃, C₁⁴[C₂[L₃, L₆]]]`. -/
def T6c : Tree := node [chain 2, stem 4 (node [chain 2, chain 5])]

theorem size_X6a : (stem 6 X6a).size = 15 := by
  simp [X6a, eqLegs, size, sumList, size_chain, size_stem]
theorem size_T6a : T6a.size = 26 := by simp [T6a, size, sumList, size_chain, size_stem]
theorem size_X6b : (stem 6 X6b).size = 17 := by
  simp [X6b, eqLegs, size, sumList, size_chain, size_stem]
theorem size_T6b : T6b.size = 28 := by simp [T6b, size, sumList, size_chain, size_stem]
theorem size_X6c : (stem 6 (eqLegs 3 0)).size = 10 := by
  simp [eqLegs, size, sumList, size_chain, size_stem]
theorem size_T6c : T6c.size = 18 := by simp [T6c, size, sumList, size_chain, size_stem]

theorem cert_sim6a : coeff (rankPolyT 8 50 (stem 6 X6a) T6a) 7 = 5802 ∧
    coeff (rankPolyT 8 50 T6a (stem 6 X6a)) 7 = 5776 := by decide +kernel

theorem cert_sim6b : coeff (rankPolyT 8 50 (stem 6 X6b) T6b) 7 = 5856 ∧
    coeff (rankPolyT 8 50 T6b (stem 6 X6b)) 7 = 5830 := by decide +kernel

theorem cert_sim6c : coeff (rankPolyT 8 30 (stem 6 (eqLegs 3 0)) T6c) 7 = 366 ∧
    coeff (rankPolyT 8 30 T6c (stem 6 (eqLegs 3 0))) 7 = 358 := by decide +kernel

/-- Route `θ₆ = -1` of the case `σ = 4`: not palindromic for every `k ≥ 6` (`Δ₇ = 26`). -/
theorem not_palindromic_sim6a : ∀ k : Nat, 6 ≤ k → ¬ Palindromic (rankPoly (stem k X6a) T6a) := by
  have s : (stem 6 X6a).size + T6a.size ≤ 50 := by rw [size_X6a, size_T6a]; omega
  refine not_palindromic_stem_of_coeff X6a T6a (k := 6) (j := 7) (by omega) ?_
  rw [coeff_rankPolyT (K := 8) (by omega) s,
    coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s),
    cert_sim6a.1, cert_sim6a.2]
  decide

/-- Route `θ₆ = -2` of the case `σ = 4`: not palindromic for every `k ≥ 6` (`Δ₇ = 26`). -/
theorem not_palindromic_sim6b : ∀ k : Nat, 6 ≤ k → ¬ Palindromic (rankPoly (stem k X6b) T6b) := by
  have s : (stem 6 X6b).size + T6b.size ≤ 50 := by rw [size_X6b, size_T6b]; omega
  refine not_palindromic_stem_of_coeff X6b T6b (k := 6) (j := 7) (by omega) ?_
  rw [coeff_rankPolyT (K := 8) (by omega) s,
    coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s),
    cert_sim6b.1, cert_sim6b.2]
  decide

/-- The broom `C₁^k[St₃]` against `C₂[L₃, C₁⁴[C₂[L₃, L₆]]]`: not palindromic for `k ≥ 6`
(`Δ₇ = 8`). -/
theorem not_palindromic_sim6broom :
    ∀ k : Nat, 6 ≤ k → ¬ Palindromic (rankPoly (stem k (eqLegs 3 0)) T6c) := by
  have s : (stem 6 (eqLegs 3 0)).size + T6c.size ≤ 30 := by rw [size_X6c, size_T6c]; omega
  refine not_palindromic_stem_of_coeff (eqLegs 3 0) T6c (k := 6) (j := 7) (by omega) ?_
  rw [coeff_rankPolyT (K := 8) (by omega) s,
    coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s),
    cert_sim6c.1, cert_sim6c.2]
  decide

/-! ## Fast cross-checks (`native_decide`, only in `example`s) -/

example : (List.range 8).map (coeff (rankPoly (stem 6 (eqLegs 3 0)) T6c)) =
    [1, 3, 9, 22, 49, 100, 195, 366] := by native_decide
example : (List.range 8).map (coeff (rankPoly T6c (stem 6 (eqLegs 3 0)))) =
    [1, 3, 9, 22, 49, 100, 195, 358] := by native_decide

end Tree
