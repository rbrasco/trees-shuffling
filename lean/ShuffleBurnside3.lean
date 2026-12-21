/-!
# Shuffles up to automorphisms, III: the star against a linear tree
(Lean 4 core, no Mathlib)

Companion to `wip/round21/n9/n9.tex` (Part I, goal N9), Theorem `n9:StaLn`. With `N = n + 1`,
Burnside gives `a! · o(St_a, L_n) = Σ_{j=1}^N j^(a rising)` and `sh(St_a, L_n) = Σ_{j=1}^N j^a`,
so the mean stabiliser size is `R = Σ_j rising j a / Σ_j j^a` (this identification is the
paper's; here only the arithmetic). Proved (no `sorry`, no `native_decide` outside examples):

* `sum_rising`  : `(a+1) · Σ_{j=1}^N rising j a = rising N (a+1)` (telescoping;
  hence `o(St_a, L_n) = C(N+a, a+1)`);
* `pow_le_sum`  : `N^(a+1) ≤ (a+1) · Σ_{j=1}^N j^a` (discrete integral bound);
* `R_upper`     : `N^(a+1) · Σ rising j a ≤ rising N (a+1) · Σ j^a`, i.e.
  `R ≤ Π_{i=1}^a (1 + i/N)`;
* `R_lower`     : `(2N + (a+1)a) · Σ j^(a+1) ≤ 2N · Σ rising j (a+1)`, i.e.
  `R ≥ 1 + C(a,2)/N` (stated for `a+1`).
-/

namespace Burnside3

/-- `rising j k = j (j+1) ⋯ (j+k-1)`. -/
def rising (j : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => rising j k * (j + k)

/-- `sumTo f N = f 1 + ⋯ + f N`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo f N + f (N + 1)

theorem rising_succ_left (n : Nat) : ∀ k, rising n (k + 1) = n * rising (n + 1) k
  | 0 => by simp [rising]
  | k + 1 => by
    rw [rising, rising_succ_left n k, rising, Nat.mul_assoc,
      show n + (k + 1) = n + 1 + k by omega]

theorem sum_rising (a : Nat) : ∀ N, (a + 1) * sumTo (fun j => rising j a) N = rising N (a + 1)
  | 0 => by simp [sumTo, rising_succ_left]
  | N + 1 => by
    rw [sumTo, Nat.mul_add, sum_rising a N, rising_succ_left, rising, ← Nat.add_mul,
      Nat.mul_comm, show N + (a + 1) = N + 1 + a by omega]

theorem sumTo_le {f g : Nat → Nat} : ∀ N, (∀ j, j ≤ N → f j ≤ g j) → sumTo f N ≤ sumTo g N
  | 0, _ => Nat.le_refl _
  | N + 1, h => Nat.add_le_add (sumTo_le N fun j hj => h j (by omega)) (h _ (Nat.le_refl _))

theorem sumTo_add (f g : Nat → Nat) : ∀ N,
    sumTo (fun j => f j + g j) N = sumTo f N + sumTo g N
  | 0 => rfl
  | N + 1 => by simp only [sumTo, sumTo_add f g N]; omega

theorem sumTo_mul (c : Nat) (f : Nat → Nat) : ∀ N, sumTo (fun j => c * f j) N = c * sumTo f N
  | 0 => rfl
  | N + 1 => by simp only [sumTo, sumTo_mul c f N, Nat.mul_add]

/-- `(x+1)^(a+1) ≤ x^(a+1) + (a+1)(x+1)^a`. -/
theorem bernoulli (x : Nat) : ∀ a, (x + 1) ^ (a + 1) ≤ x ^ (a + 1) + (a + 1) * (x + 1) ^ a
  | 0 => by simp
  | a + 1 => by
    have ih := Nat.mul_le_mul_right (x + 1) (bernoulli x a)
    have hx : x ^ (a + 1) ≤ (x + 1) ^ (a + 1) := Nat.pow_le_pow_left (Nat.le_succ x) _
    have e1 : (x + 1) ^ (a + 1 + 1) = (x + 1) ^ (a + 1) * (x + 1) := Nat.pow_succ ..
    have e2 : x ^ (a + 1 + 1) = x ^ (a + 1) * x := Nat.pow_succ ..
    have e3 : (x + 1) ^ (a + 1) = (x + 1) ^ a * (x + 1) := Nat.pow_succ ..
    rw [e1, e2]
    rw [e3] at ih hx ⊢
    generalize x ^ (a + 1) = X at *
    generalize (x + 1) ^ a = Y at *
    grind

theorem pow_le_sum (a : Nat) : ∀ N, N ^ (a + 1) ≤ (a + 1) * sumTo (fun j => j ^ a) N
  | 0 => by simp
  | N + 1 => by
    rw [sumTo, Nat.mul_add]
    exact Nat.le_trans (bernoulli N a) (Nat.add_le_add_right (pow_le_sum a N) _)

/-- `R ≤ rising N (a+1) / N^(a+1) = Π_{i=1}^a (1 + i/N)`. -/
theorem R_upper (a N : Nat) :
    N ^ (a + 1) * sumTo (fun j => rising j a) N ≤ rising N (a + 1) * sumTo (fun j => j ^ a) N := by
  apply Nat.le_of_mul_le_mul_left (c := a + 1) _ (Nat.succ_pos a)
  calc (a + 1) * (N ^ (a + 1) * sumTo (fun j => rising j a) N)
      = N ^ (a + 1) * ((a + 1) * sumTo (fun j => rising j a) N) := Nat.mul_left_comm _ _ _
    _ = N ^ (a + 1) * rising N (a + 1) := by rw [sum_rising]
    _ ≤ ((a + 1) * sumTo (fun j => j ^ a) N) * rising N (a + 1) :=
        Nat.mul_le_mul_right _ (pow_le_sum a N)
    _ = (a + 1) * (rising N (a + 1) * sumTo (fun j => j ^ a) N) := by
        rw [Nat.mul_assoc, Nat.mul_comm (sumTo _ N)]

/-- Pointwise: `2 j^(a+1) + (a+1) a j^a ≤ 2 rising j (a+1)`. -/
theorem rising_lower (j : Nat) : ∀ a, 2 * j ^ (a + 1) + (a + 1) * a * j ^ a ≤ 2 * rising j (a + 1)
  | 0 => by simp [rising]
  | a + 1 => by
    have ih := Nat.mul_le_mul_right (j + (a + 1)) (rising_lower j a)
    rw [show 2 * rising j (a + 1 + 1) = 2 * rising j (a + 1) * (j + (a + 1)) by
      rw [rising, Nat.mul_assoc]]
    refine Nat.le_trans ?_ ih
    rw [Nat.pow_succ j (a + 1), Nat.pow_succ j a]
    generalize j ^ a = P
    grind

/-- `R ≥ 1 + C(a+1,2)/N`, for the exponent `a+1`. -/
theorem R_lower (a N : Nat) :
    (2 * N + (a + 1) * a) * sumTo (fun j => j ^ (a + 1)) N
      ≤ 2 * N * sumTo (fun j => rising j (a + 1)) N := by
  have h1 : sumTo (fun j => j ^ (a + 1)) N ≤ N * sumTo (fun j => j ^ a) N := by
    rw [← sumTo_mul]
    exact sumTo_le N fun j hj => by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hj
  have h2 : 2 * sumTo (fun j => j ^ (a + 1)) N + (a + 1) * a * sumTo (fun j => j ^ a) N
      ≤ 2 * sumTo (fun j => rising j (a + 1)) N := by
    rw [← sumTo_mul, ← sumTo_mul, ← sumTo_add, ← sumTo_mul]
    exact sumTo_le N fun j _ => rising_lower j a
  calc (2 * N + (a + 1) * a) * sumTo (fun j => j ^ (a + 1)) N
      = N * (2 * sumTo (fun j => j ^ (a + 1)) N) + (a + 1) * a * sumTo (fun j => j ^ (a + 1)) N := by
        rw [Nat.add_mul, Nat.mul_comm 2 N, Nat.mul_assoc]
    _ ≤ N * (2 * sumTo (fun j => j ^ (a + 1)) N) + (a + 1) * a * (N * sumTo (fun j => j ^ a) N) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
    _ = N * (2 * sumTo (fun j => j ^ (a + 1)) N + (a + 1) * a * sumTo (fun j => j ^ a) N) := by
        rw [Nat.mul_add, Nat.mul_left_comm ((a + 1) * a)]
    _ ≤ N * (2 * sumTo (fun j => rising j (a + 1)) N) := Nat.mul_le_mul_left _ h2
    _ = 2 * N * sumTo (fun j => rising j (a + 1)) N := by rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- `o(St_3, L_2) = C(6, 4) = 15` and `o(St_4, L_5) = C(10, 5) = 252` (checked by
`scripts/shuffle_burnside3.py` against the brute force for `a ≤ 4`, `n ≤ 3`). -/
example : sumTo (fun j => rising j 3) 3 = 6 * 15 ∧ sumTo (fun j => rising j 4) 6 = 24 * 252 := by
  native_decide

end Burnside3
