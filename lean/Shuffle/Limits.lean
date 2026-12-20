import ShuffleGrowth

/-!
# `Shuffle.Limits`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleLimits.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleCorrelationFull.lean`
* `ShuffleCorrelationTrees.lean`
* `ShuffleLimits.lean`
-/

section

/-! ## 7. The limit `K → ∞` in the correlation theorems -/

/-- `C(K,s) s! ≤ K^s` (falling factorial). -/
theorem choose_fact_le_pow (K : Nat) : ∀ s, choose K s * fact s ≤ K ^ s
  | 0 => by simp [choose, fact]
  | s + 1 => by
    have ih := choose_fact_le_pow K s
    have h := choose_succ_mul K s
    calc choose K (s + 1) * fact (s + 1) = choose K s * fact s * (K - s) := by
          rw [fact]; grind
      _ ≤ K ^ s * K := Nat.mul_le_mul ih (Nat.sub_le K s)
      _ = K ^ (s + 1) := (Nat.pow_succ _ _).symm

/-- `(K - s)^s ≤ C(K,s) s!`. -/
theorem pow_le_choose_fact (K : Nat) : ∀ s, (K - s) ^ s ≤ choose K s * fact s
  | 0 => by simp [choose, fact]
  | s + 1 => by
    have ih := pow_le_choose_fact K s
    have h := choose_succ_mul K s
    calc (K - (s + 1)) ^ (s + 1) = (K - (s + 1)) ^ s * (K - (s + 1)) := Nat.pow_succ _ _
      _ ≤ (K - s) ^ s * (K - s) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) s) (by omega)
      _ ≤ choose K s * fact s * (K - s) := Nat.mul_le_mul_right _ ih
      _ = choose K (s + 1) * fact (s + 1) := by
          rw [fact]; grind

/-- `(L+n)^p ≤ L^p + p n (L+n)^{p-1}`. -/
theorem pow_add_le (L n : Nat) : ∀ p, (L + n) ^ p ≤ L ^ p + p * n * (L + n) ^ (p - 1)
  | 0 => by simp
  | p + 1 => by
    have ih := pow_add_le L n p
    have hp : p * n * (L + n) ^ (p - 1) * (L + n) ≤ p * n * (L + n) ^ p := by
      rcases p with _ | p
      · simp
      · rw [Nat.mul_assoc, Nat.add_sub_cancel, ← Nat.pow_succ]; exact Nat.le_refl _
    have hL : L ^ p * n ≤ n * (L + n) ^ p := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    calc (L + n) ^ (p + 1) = (L + n) ^ p * (L + n) := Nat.pow_succ _ _
      _ ≤ (L ^ p + p * n * (L + n) ^ (p - 1)) * (L + n) := Nat.mul_le_mul_right _ ih
      _ = L ^ p * L + L ^ p * n + p * n * (L + n) ^ (p - 1) * (L + n) := by grind
      _ ≤ L ^ p * L + n * (L + n) ^ p + p * n * (L + n) ^ p :=
          Nat.add_le_add (Nat.add_le_add_left hL _) hp
      _ = L ^ (p + 1) + (p + 1) * n * (L + n) ^ (p + 1 - 1) := by
          rw [Nat.pow_succ, Nat.add_sub_cancel]; grind

/-- **Comparison of leading coefficients.** If `U L^p ≤ V (L+n)^p + W (L+n)^{p-1}`
for all `L ≥ 1` (and `p ≥ 1`), then `U ≤ V`. -/
theorem lead_le {U V W n p : Nat} (hp : 1 ≤ p)
    (h : ∀ L, 1 ≤ L → U * L ^ p ≤ V * (L + n) ^ p + W * (L + n) ^ (p - 1)) : U ≤ V := by
  apply Nat.le_of_not_lt
  intro hUV
  let E := V * p * n + W
  let L := E * (n + 1) ^ (p - 1) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have h1 := h L hL
  have h2 := pow_add_le L n p
  -- `(V+1) L^p ≤ V L^p + E (L+n)^{p-1}`, so `L^p ≤ E (L+n)^{p-1}`
  have h3 : (V + 1) * L ^ p ≤ V * L ^ p + E * (L + n) ^ (p - 1) := by
    calc (V + 1) * L ^ p ≤ U * L ^ p := Nat.mul_le_mul_right _ hUV
      _ ≤ V * (L + n) ^ p + W * (L + n) ^ (p - 1) := h1
      _ ≤ V * (L ^ p + p * n * (L + n) ^ (p - 1)) + W * (L + n) ^ (p - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
      _ = V * L ^ p + E * (L + n) ^ (p - 1) := by simp only [E]; grind
  have h4 : L ^ p ≤ E * (L + n) ^ (p - 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at h3; omega
  -- `(L+n)^{p-1} ≤ ((n+1) L)^{p-1}`
  have h5 : (L + n) ^ (p - 1) ≤ (n + 1) ^ (p - 1) * L ^ (p - 1) := by
    rw [← Nat.mul_pow]; apply Nat.pow_le_pow_left
    have : n ≤ n * L := Nat.le_mul_of_pos_right _ hL
    grind
  have h6 : L ^ p = L * L ^ (p - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h7 : L * L ^ (p - 1) ≤ (E * (n + 1) ^ (p - 1)) * L ^ (p - 1) := by
    rw [← h6, Nat.mul_assoc]; exact Nat.le_trans h4 (Nat.mul_le_mul_left _ h5)
  have h8 := Nat.le_of_mul_le_mul_right h7 (Nat.pow_pos hL)
  simp only [L] at h8
  omega

/-- **The limit step of Theorem `teo:correlacion2`.** Let `p = n m`, `n, m ≥ 1`.
Suppose (`lema:polorden`, in the form of `omegaPoly_bounds`)
`Ω_{X×Q}(K) p! ≤ e(X×Q) K^p + C K^{p-1}` for `K ≥ 1` and
`e(X) (K-n)^n ≤ Ω_X(K) n!`, and (Theorem `teo:correlacion2disc`)
`Ω_X(K)^m e(Q)^n ≤ Ω_{X×Q}(K) (m!)^n` for all `K`. Then
`e(X)^m e(Q)^n (nm)! ≤ e(X×Q) (m!)^n (n!)^m`, i.e.
`e(X×Q)/(nm)! ≥ (e(X)/n!)^m (e(Q)/m!)^n`. -/
theorem limit_transfer {A B : Nat → Nat} {n m a b c d C : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hA : ∀ K, 1 ≤ K → A K * fact (n * m) ≤ a * K ^ (n * m) + C * K ^ (n * m - 1))
    (hB : ∀ K, b * (K - n) ^ n ≤ B K * fact n)
    (hdisc : ∀ K, B K ^ m * d ≤ A K * c) :
    b ^ m * d * fact (n * m) ≤ a * c * fact n ^ m := by
  have hp : 1 ≤ n * m := Nat.mul_pos hn hm
  apply lead_le (n := n) (W := C * c * fact n ^ m) hp
  intro L hL
  have hK : 1 ≤ L + n := by omega
  have hb := hB (L + n)
  rw [Nat.add_sub_cancel] at hb
  calc b ^ m * d * fact (n * m) * L ^ (n * m)
      = (b * L ^ n) ^ m * d * fact (n * m) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; grind
    _ ≤ (B (L + n) * fact n) ^ m * d * fact (n * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb m))
    _ = B (L + n) ^ m * d * (fact n ^ m * fact (n * m)) := by rw [Nat.mul_pow]; grind
    _ ≤ A (L + n) * c * (fact n ^ m * fact (n * m)) := Nat.mul_le_mul_right _ (hdisc _)
    _ = c * fact n ^ m * (A (L + n) * fact (n * m)) := by grind
    _ ≤ c * fact n ^ m * (a * (L + n) ^ (n * m) + C * (L + n) ^ (n * m - 1)) :=
        Nat.mul_le_mul_left _ (hA _ hK)
    _ = a * c * fact n ^ m * (L + n) ^ (n * m) + C * c * fact n ^ m * (L + n) ^ (n * m - 1) := by
        grind

end
