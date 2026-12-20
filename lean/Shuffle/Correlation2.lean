/-!
# `Shuffle.Correlation2`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleCorrelation2.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleCorrelation2.lean`
* `ShuffleCorrelationFull.lean`
* `ShuffleCorrelationTrees.lean`
-/

section

/-! ## Step 2: TP2 implies stochastic dominance -/

/-- `sumTo f n = ∑_{t < n} f t`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem inner_le (A B : Nat → Nat) (h : ∀ t t', t < t' → A t' * B t ≤ A t * B t') :
    ∀ s t', s ≤ t' → A t' * sumTo B s ≤ sumTo A s * B t' := by
  intro s
  induction s with
  | zero => intro t' _; simp [sumTo]
  | succ s ih =>
    intro t' hs
    have h1 := ih t' (Nat.le_of_succ_le hs)
    have h2 := h s t' hs
    simp only [sumTo, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add h1 h2

/-- Step 2 of the proof: TP2 weights give ordered distribution functions. -/
theorem cdf_dom (A B : Nat → Nat) (h : ∀ t t', t < t' → A t' * B t ≤ A t * B t') :
    ∀ s K, s ≤ K → sumTo B s * sumTo A K ≤ sumTo A s * sumTo B K := by
  intro s K hK
  induction K with
  | zero =>
    have : s = 0 := Nat.le_zero.mp hK
    subst this; simp [sumTo]
  | succ K ih =>
    rcases Nat.lt_or_eq_of_le hK with hlt | heq
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      have h2 := inner_le A B h s K (Nat.le_of_lt_succ hlt)
      simp only [sumTo, Nat.mul_add]
      have h3 : sumTo B s * A K ≤ sumTo A s * B K := by
        rw [Nat.mul_comm (sumTo B s)]; exact h2
      exact Nat.add_le_add h1 h3
    · subst heq; exact Nat.le_of_eq (Nat.mul_comm _ _)

/-! ## Step 3: the sequential quantile map is monotone

A law on `{0, …, K-1}` is given by weights `A`; a level in `(0,1]` by `r/d`.
`quant A K r d` is the least `t < K` with `r · ∑_{s<K} A ≤ d · ∑_{s≤t} A`
(and `K` if there is none). -/

def firstAux (p : Nat → Bool) : Nat → Nat → Nat
  | t, 0 => t
  | t, n + 1 => if p t then t else firstAux p (t + 1) n

theorem firstAux_le (p : Nat → Bool) : ∀ n t t0, t ≤ t0 → t0 < t + n → p t0 = true →
    firstAux p t n ≤ t0 := by
  intro n
  induction n with
  | zero => intro t t0 h1 h2 _; omega
  | succ n ih =>
    intro t t0 h1 h2 hp
    simp only [firstAux]
    split
    · exact h1
    · rename_i hpt
      rcases Nat.lt_or_eq_of_le h1 with hlt | heq
      · exact ih (t + 1) t0 hlt (by omega) hp
      · subst heq; simp [hp] at hpt

theorem le_firstAux (p : Nat → Bool) : ∀ n u, u ≤ firstAux p u n := by
  intro n
  induction n with
  | zero => intro u; simp [firstAux]
  | succ m ihm =>
    intro u; simp only [firstAux]; split
    · exact Nat.le_refl u
    · exact Nat.le_trans (Nat.le_succ u) (ihm (u + 1))

theorem firstAux_anti (p p' : Nat → Bool) :
    ∀ n t, (∀ u, t ≤ u → u < t + n → p u = true → p' u = true) →
      firstAux p' t n ≤ firstAux p t n := by
  intro n
  induction n with
  | zero => intro t _; simp [firstAux]
  | succ n ih =>
    intro t hpp
    have hrest : ∀ u, t + 1 ≤ u → u < t + 1 + n → p u = true → p' u = true :=
      fun u h1 h2 hp => hpp u (by omega) (by omega) hp
    simp only [firstAux]
    by_cases hp : p t = true
    · simp [hp, hpp t (Nat.le_refl t) (by omega) hp]
    · have hp0 : p t = false := by simpa using hp
      rw [hp0]
      by_cases hp' : p' t = true
      · simp only [hp', ite_true, Bool.false_eq_true, ite_false]
        exact Nat.le_trans (Nat.le_succ t) (le_firstAux p n (t + 1))
      · have hp0' : p' t = false := by simpa using hp'
        rw [hp0']; simp only [Bool.false_eq_true, ite_false]; exact ih (t + 1) hrest

def quant (A : Nat → Nat) (K r d : Nat) : Nat :=
  firstAux (fun t => decide (r * sumTo A K ≤ d * sumTo A (t + 1))) 0 K

theorem quant_le_of (A : Nat → Nat) (K r d t : Nat) (ht : t < K)
    (h : r * sumTo A K ≤ d * sumTo A (t + 1)) : quant A K r d ≤ t :=
  firstAux_le _ K 0 t (Nat.zero_le t) (by omega) (by simpa using h)

/-- The quantile is monotone in the level. -/
theorem quant_mono_level (A : Nat → Nat) (K r r' d : Nat) (hr : r ≤ r') :
    quant A K r d ≤ quant A K r' d := by
  unfold quant
  apply firstAux_anti
  intro t _ _ ht
  have ht' : r' * sumTo A K ≤ d * sumTo A (t + 1) := by simpa using ht
  have : r * sumTo A K ≤ r' * sumTo A K := Nat.mul_le_mul_right _ hr
  simpa using Nat.le_trans this ht'

/-- The quantile is monotone in the law: if `B` is stochastically larger than `A`
(cross-multiplied distribution functions, as produced by `cdf_dom`), then the
quantiles of `A` are at most those of `B`. -/
theorem quant_mono_dist (A B : Nat → Nat) (K r d : Nat) (hB : 0 < sumTo B K)
    (hdom : ∀ s, s ≤ K → sumTo B s * sumTo A K ≤ sumTo A s * sumTo B K) :
    quant A K r d ≤ quant B K r d := by
  unfold quant
  apply firstAux_anti
  intro t _ htK ht
  have hB' : r * sumTo B K ≤ d * sumTo B (t + 1) := by simpa using ht
  have hd := hdom (t + 1) (by omega)
  -- r S_A S_B ≤ d F_B S_A ≤ d F_A S_B, then cancel S_B
  have e1 : r * sumTo A K * sumTo B K ≤ d * sumTo B (t + 1) * sumTo A K := by
    rw [Nat.mul_assoc, Nat.mul_comm (sumTo A K), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hB'
  have e2 : d * sumTo B (t + 1) * sumTo A K ≤ d * sumTo A (t + 1) * sumTo B K := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans e1 e2) hB
  simpa using this

end
