import Shuffle.Limits

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Limit statements without real numbers: `γ(S)`, Fekete, `K → ∞` (Lean 4 core, no Mathlib)

Self-contained, no imports. Section 1 copies verbatim sections A–F of
`ShuffleGrowth.lean` (the word model `e cs m n`, `e_upper`, `e_superadd`,
`growth_lower`, `growth_lower_pow`); the rest is new.

Core Lean 4.36 has `Rat` with field arithmetic, order and casts
(`Init/Data/Rat`, plus a `grind` field instance) but no real numbers,
no `n`-th roots and no limits. So every limit below is stated in **ε–N form
over the rationals**, written either in `Rat` or, equivalently, with
`q = a/b` (`a, b ∈ ℕ`) and cleared denominators. Throughout, for a sequence
`f : ℕ → ℕ` and `γ > 0`, "`f(n)^{1/n} → γ`" means exactly

  (U) `f(n) ≤ γ^n` for all `n` (or, generally, eventually `f(n) ≤ q^n` for each `q > γ`), and
  (L) for every rational `0 ≤ q < γ` there is `N₀` with `q^n ≤ f(n)` for all `n ≥ N₀`,

which is the definition of `lim f(n)^{1/n} = γ` read through the monotone map
`x ↦ x^n` (for `x ≥ 0`); since the rationals are dense this is equivalent to the
real-number statement.

## Link with the paper

For a tree `S` with `m = n_S` vertices, `cs = chainCs S` (ancestor–descendant
pairs) and the grading `h i = Δ_S - depth(i)`, `D = Δ_S`,
`e cs m n = e(S, L_n)` (`ShuffleChains2.linExtCount_L_word`:
`linExtCount S (L k) = e (chainCs S) n_S (k+1)`, and
`ShuffleChains2.chainCs_graded` gives exactly the hypotheses `hcs, hD, hh`
used below). Those two theorems are not re-proved here (they need the tree
machinery of `ShuffleChains2.lean`); here everything is about `e cs m n`.

## Proved here

* `exp_beats_poly` (via `bernoulli`): `x < y ⟹ ∃ k ≥ 1, x^k (ck+1)^d < y^k`.
* `eventually_of_blocks`: a supermultiplicative `f` (`f a f b ≤ f(a+b)`),
  `≥ 1` from some `D` on, with `P^N ≤ Q^N f(kN+E)` for all `N`, satisfies
  `a^n ≤ b^n f(n)` for all large `n` whenever `a^k Q < b^k P`.
* **`fekete`** / **`fekete_rat`** (paper: existence of
  `γ(S) = lim e(S,L_n)^{1/n}`): for supermultiplicative `f ≥ 1` (from `D` on),
  `q ≥ 0` rational and `q^k < f(k)` for some `k ≥ 1` imply `q^n ≤ f(n)` for
  all large `n`. With `γ = sup_k f(k)^{1/k} ∈ (0,∞]`, "`q < γ`" is exactly
  "`∃ k, q^k < f(k)`", so this is (L) for `γ`, and (U) holds by definition of
  the supremum: Fekete's lemma `f(n)^{1/n} → sup_k f(k)^{1/k}`.
* **`gamma`** / **`gamma_rat`** / `gamma_natural` (paper, Thm. `teo:gamma`(iii),
  `γ(S) = n_S^{n_S}`): (U) `e(S,L_n) ≤ (m^m)^n` for all `n`, and (L) for every
  rational `0 ≤ q < m^m`, `q^n ≤ e(S,L_n)` for all large `n`. This proves the
  existence of the limit directly (Fekete is not needed for it); the proof is
  the paper's: `growth_lower_pow` with `k` chosen by `exp_beats_poly` so that
  `q < m^m (mk+1)^{-(m-1)/k}`.
* `omegaPoly_bounds` (paper, Lemma `lema:polorden`, the limit
  `Ω_P(K)/K^p → e(P)/p!` in ratio form): if `Ω(K) = ∑_{s≤p} c_s C(K,s)` then,
  for `K ≥ 1`, `c_p (K-p)^p ≤ Ω(K) p! ≤ c_p K^p + C K^{p-1}`.
* `lead_le` (comparison of leading coefficients) and **`limit_transfer`** /
  **`correlacion2_of_discrete`** (paper, the step `K → ∞` in the proof of
  Thm. `teo:correlacion2`, and hence of the second form of
  Cor. `cor:correlacion`): if `Ω_X`, `Ω_{X×Q}` have the expansion of
  `lema:polorden` with leading coefficients `e(X)`, `e(X×Q)`, and the discrete
  inequality `Ω_X(K)^m e(Q)^n ≤ Ω_{X×Q}(K) (m!)^n` (Thm.
  `teo:correlacion2disc`) holds for all `K`, then
  `e(X)^m e(Q)^n (nm)! ≤ e(X×Q) (m!)^n (n!)^m`, i.e.
  `e(X×Q)/(nm)! ≥ (e(X)/n!)^m (e(Q)/m!)^n`.

## Not formalised (inputs or other limits)

* The expansion of `lema:polorden` itself (`Ω_P` in the basis `C(K,s)` with
  top coefficient `e(P)`) and Thm. `teo:correlacion2disc` (Ahlswede–Daykin,
  the law of the quantile map): they enter `correlacion2_of_discrete` as
  hypotheses.
* The limit `t → 1⁻` (P-partitions) of Thm. `teo:correlacion` from
  `prop:qcorrelacion`, and the volume argument (Lemma `lema:volumen`).
* The binary-tree constant `c` (`ShuffleBinary.lean` has the integer
  certificates; its existence needs completeness of `ℝ`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in `example`s.
-/

section

/-! ## 1. Copied from `ShuffleGrowth.lean` (sections A–F, verbatim) -/

/-! ## 2. Arithmetic: exponentials beat polynomials (in `Nat`) -/

/-- Bernoulli in integer form: `u^N (u + N) ≤ (u+1)^N u`, i.e. `(1 + 1/u)^N ≥ 1 + N/u`. -/
theorem bernoulli (u : Nat) : ∀ N, u ^ N * (u + N) ≤ (u + 1) ^ N * u
  | 0 => by simp
  | N + 1 => by
    have ih := bernoulli u N
    have h2 : u ^ (N + 1) * (u + (N + 1)) ≤ (u + 1) * (u ^ N * (u + N)) := by
      rw [Nat.pow_succ]; grind
    calc u ^ (N + 1) * (u + (N + 1)) ≤ (u + 1) * (u ^ N * (u + N)) := h2
      _ ≤ (u + 1) * ((u + 1) ^ N * u) := Nat.mul_le_mul_left _ ih
      _ = (u + 1) ^ (N + 1) * u := by rw [Nat.pow_succ]; grind

/-- If `u < v` then `u^N · A ≤ v^N` as soon as `N ≥ u·A` (and `N ≥ 1`). -/
theorem pow_mul_le_pow {u v A N : Nat} (huv : u < v) (hN : u * A + 1 ≤ N) :
    u ^ N * A ≤ v ^ N := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu; rw [Nat.zero_pow (by omega), Nat.zero_mul]; exact Nat.zero_le _
  · have hb := bernoulli u N
    have h1 : u ^ N * A * u ≤ u ^ N * (u + N) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; omega)
    have h2 : (u + 1) ^ N * u ≤ v ^ N * u :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left huv N)
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 (Nat.le_trans hb h2)) hu

/-- `A s + B < 2^s` for some `s`. -/
theorem lin_lt_two_pow (A B : Nat) : ∃ s, A * s + B < 2 ^ s := by
  refine ⟨2 * (2 * A + B + 1), ?_⟩
  have ht : 2 * A + B + 1 < 2 ^ (2 * A + B + 1) := Nat.lt_two_pow_self
  rw [Nat.two_mul (2 * A + B + 1), Nat.pow_add]
  generalize htd : 2 * A + B + 1 = t at ht ⊢
  generalize 2 ^ t = P at ht ⊢
  have h1 : (2 * A + B + 1) * (t + 1) ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
  have h2 : A * (t + t) + B < (2 * A + B + 1) * (t + 1) := by subst htd; grind
  omega

/-- `(c j + 1)^d < 2^j` for some `j ≥ 1`. -/
theorem poly_lt_two_pow (c d : Nat) : ∃ j, 1 ≤ j ∧ (c * j + 1) ^ d < 2 ^ j := by
  obtain ⟨s, hs⟩ := lin_lt_two_pow d (c * d)
  refine ⟨2 ^ s, Nat.one_le_two_pow, ?_⟩
  have hc : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have h1 : c * 2 ^ s + 1 ≤ 2 ^ (c + s) := by
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_right (2 ^ s) hc
    have := Nat.one_le_two_pow (n := s)
    grind
  calc (c * 2 ^ s + 1) ^ d ≤ (2 ^ (c + s)) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ ((c + s) * d) := (Nat.pow_mul _ _ _).symm
    _ < 2 ^ 2 ^ s := Nat.pow_lt_pow_right (by decide) (by grind)

/-- **Exponentials beat polynomials.** If `x < y`, then for some `k ≥ 1`,
`x^k (c k + 1)^d < y^k`, i.e. `(c k + 1)^{d/k} < y/x`. -/
theorem exp_beats_poly {x y : Nat} (c d : Nat) (h : x < y) :
    ∃ k, 1 ≤ k ∧ x ^ k * (c * k + 1) ^ d < y ^ k := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; exact ⟨1, Nat.le_refl 1, by simp; omega⟩
  · -- `2 x^x ≤ (x+1)^x ≤ y^x`
    have hb := bernoulli x x
    have h2 : 2 * x ^ x ≤ y ^ x := by
      have : x ^ x * (x + x) = 2 * x ^ x * x := by grind
      rw [this] at hb
      exact Nat.le_trans (Nat.le_of_mul_le_mul_right hb hx) (Nat.pow_le_pow_left h x)
    obtain ⟨j, hj, hpoly⟩ := poly_lt_two_pow (c * x) d
    refine ⟨x * j, Nat.mul_pos hx hj, ?_⟩
    have hX : 0 < (x ^ x) ^ j := Nat.pow_pos (Nat.pow_pos hx)
    calc x ^ (x * j) * (c * (x * j) + 1) ^ d
        = (x ^ x) ^ j * (c * x * j + 1) ^ d := by rw [Nat.pow_mul, Nat.mul_assoc]
      _ < (x ^ x) ^ j * 2 ^ j := Nat.mul_lt_mul_of_pos_left hpoly hX
      _ = (2 * x ^ x) ^ j := by rw [Nat.mul_pow, Nat.mul_comm]
      _ ≤ (y ^ x) ^ j := Nat.pow_le_pow_left h2 j
      _ = y ^ (x * j) := (Nat.pow_mul _ _ _).symm

/-! ## 3. From block lower bounds to all large `n` -/

/-- Superadditivity in multiplicative form plus positivity from `D` on:
`f(n)` is at least `f(n')` whenever `n ≥ n' + D`. -/
theorem le_of_superadd {f : Nat → Nat} (hsup : ∀ a b, f a * f b ≤ f (a + b)) {D : Nat}
    (hpos : ∀ r, D ≤ r → 1 ≤ f r) (n' r : Nat) (hr : D ≤ r) : f n' ≤ f (n' + r) :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (hpos r hr)) (hsup n' r)

/-- **Key lemma.** Let `f` be supermultiplicative (`f a f b ≤ f (a+b)`) and
`≥ 1` from `D` on, and suppose that along the blocks `n = kN + E` it satisfies
`P^N ≤ Q^N f(kN + E)` (that is, `f(kN+E)^{1/N} ≥ P/Q`, a growth rate
`(P/Q)^{1/k}` per unit). Then every rational `a/b` with `(a/b)^k < P/Q` is
eventually `≤ f(n)^{1/n}`: there is `N₀` with `a^n ≤ b^n f(n)` for all `n ≥ N₀`. -/
theorem eventually_of_blocks {f : Nat → Nat} (hsup : ∀ a b, f a * f b ≤ f (a + b)) {D : Nat}
    (hpos : ∀ r, D ≤ r → 1 ≤ f r) {k E P Q : Nat} (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (hblk : ∀ N, P ^ N ≤ Q ^ N * f (k * N + E)) {a b : Nat} (hb : 1 ≤ b)
    (hab : a ^ k * Q < b ^ k * P) : ∃ N₀, ∀ n, N₀ ≤ n → a ^ n ≤ b ^ n * f n := by
  obtain ⟨u, hu⟩ : ∃ u, u = a ^ k * Q := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = b ^ k * P := ⟨_, rfl⟩
  let R₀ := E + D + k
  let A := (a + 1) ^ R₀
  refine ⟨E + D + k * (u * A + 1), fun n hn => ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = (n - E - D) / k := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = D + (n - E - D) % k := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (n - E - D) k
  have hmod : (n - E - D) % k < k := Nat.mod_lt _ hk
  have hn' : n = k * N + E + r := by rw [hNdef, hrdef]; omega
  have hNge : u * A + 1 ≤ N := by
    rw [hNdef]; exact (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  -- the remainder `E + r ≤ R₀`
  have hR : E + r ≤ R₀ := by simp only [R₀]; omega
  have hkey : u ^ N * A ≤ v ^ N := pow_mul_le_pow (by rw [hu, hv]; exact hab) hNge
  have haR : a ^ (E + r) ≤ A :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ a) _) (Nat.pow_le_pow_right (by omega) hR)
  have hbR : 1 ≤ b ^ (E + r) := Nat.pow_pos hb
  have hf : f (k * N + E) ≤ f n := by
    rw [hn']; exact le_of_superadd hsup hpos _ _ (by omega)
  have hQN : 0 < Q ^ N := Nat.pow_pos hQ
  have hsplit : ∀ x : Nat, x ^ n = (x ^ k) ^ N * x ^ (E + r) := fun x => by
    rw [hn', ← Nat.pow_mul, ← Nat.pow_add, Nat.add_assoc]
  apply Nat.le_of_mul_le_mul_right (c := Q ^ N) _ hQN
  calc a ^ n * Q ^ N = u ^ N * a ^ (E + r) := by
        rw [hsplit a, hu, Nat.mul_pow]; grind
    _ ≤ u ^ N * A := Nat.mul_le_mul_left _ haR
    _ ≤ v ^ N := hkey
    _ ≤ v ^ N * b ^ (E + r) := Nat.le_mul_of_pos_right _ hbR
    _ = b ^ n * P ^ N := by rw [hsplit b, hv, Nat.mul_pow]; grind
    _ ≤ b ^ n * (Q ^ N * f (k * N + E)) := Nat.mul_le_mul_left _ (hblk N)
    _ ≤ b ^ n * (Q ^ N * f n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
    _ = b ^ n * f n * Q ^ N := by grind

/-! ## 4. Fekete's lemma (supermultiplicative form) -/

theorem pow_le_blocks {f : Nat → Nat} (hsup : ∀ a b, f a * f b ≤ f (a + b)) (k : Nat) :
    ∀ N, f k ^ (N + 1) ≤ f (k * N + k)
  | 0 => by simp
  | N + 1 => by
    rw [Nat.pow_succ, show k * (N + 1) + k = (k * N + k) + k by rw [Nat.mul_succ]]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (pow_le_blocks hsup k N)) (hsup _ _)

/-- **Fekete's lemma**, for a supermultiplicative sequence of naturals
(`f a · f b ≤ f (a+b)`) that is `≥ 1` from some `D` on. Write
`γ = sup_k f(k)^{1/k} ∈ (0, ∞]`. A nonnegative rational `a/b` is `< γ` iff
`(a/b)^k < f(k)` for some `k ≥ 1`, i.e. `a^k < b^k f(k)`; the theorem says
that then `(a/b)^n ≤ f(n)` for all large `n`. Hence `liminf f(n)^{1/n} ≥ γ`;
since `f(n)^{1/n} ≤ γ` by definition, `f(n)^{1/n} → γ`. -/
theorem fekete {f : Nat → Nat} (hsup : ∀ a b, f a * f b ≤ f (a + b)) {D : Nat}
    (hpos : ∀ r, D ≤ r → 1 ≤ f r) {k a b : Nat} (hk : 1 ≤ k) (hab : a ^ k < b ^ k * f k) :
    ∃ N₀, ∀ n, N₀ ≤ n → a ^ n ≤ b ^ n * f n := by
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; rw [Nat.zero_pow (by omega), Nat.zero_mul] at hab; omega
    · exact h
  have hfk : 1 ≤ f k := by
    rcases Nat.eq_zero_or_pos (f k) with h | h
    · rw [h, Nat.mul_zero] at hab; omega
    · exact h
  refine eventually_of_blocks hsup hpos (E := k) (P := f k) (Q := 1) hk (Nat.le_refl 1)
    (fun N => ?_) hb (by rw [Nat.mul_one]; exact hab)
  rw [Nat.one_pow, Nat.one_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right hfk (Nat.le_succ N)) (pow_le_blocks hsup k N)

/-! ## 5. `γ(S) = n_S^{n_S}` -/

section gamma
variable {cs : List (Nat × Nat)} {m : Nat}

theorem e_superadd' (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) :
    ∀ a b, e cs m a * e cs m b ≤ e cs m (a + b) := e_superadd hcs

/-- `e(S, L_n) ≥ 1` for `n ≥ D` (staircase with `k = 1`). -/
theorem e_pos (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (r : Nat) (hr : D ≤ r) :
    1 ≤ e cs m r := by
  have := growth_lower hcs h D hD hh 1 (r - D)
  rw [Nat.one_mul, Nat.sub_add_cancel hr] at this
  exact Nat.le_trans (Nat.pow_pos (multi_pos (m := m) 1)) this

/-- Upper half: `e(S,L_n)^{1/n} ≤ m^m` for every `n`. -/
theorem gamma_upper (n : Nat) : e cs m n ≤ (m ^ m) ^ n := by
  rw [← Nat.pow_mul]; exact e_upper n

/-- **Lower half of `γ(S) = n_S^{n_S}`.** For every rational `a/b < m^m` there is
`N₀` with `(a/b)^n ≤ e(S, L_n)` for all `n ≥ N₀`. -/
theorem gamma_lower (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m)
    {a b : Nat} (hab : a < b * m ^ m) : ∃ N₀, ∀ n, N₀ ≤ n → a ^ n ≤ b ^ n * e cs m n := by
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hab; omega
    · exact h0
  obtain ⟨k, hk, hpoly⟩ := exp_beats_poly m (m - 1) hab
  have hQ : 1 ≤ (m * k + 1) ^ (m - 1) := Nat.pow_pos (by omega)
  have hblk : ∀ N, (m ^ (m * k)) ^ N ≤ ((m * k + 1) ^ (m - 1)) ^ N * e cs m (k * N + k * D) := by
    intro N
    have := growth_lower_pow hcs h D hD hh hm k N
    rw [Nat.mul_add] at this
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact this
  have hab' : a ^ k * (m * k + 1) ^ (m - 1) < b ^ k * m ^ (m * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpoly; exact hpoly
  exact eventually_of_blocks (e_superadd' hcs) (e_pos hcs h D hD hh) hk hQ hblk hb hab'

/-- **`γ(S) = n_S^{n_S}`**, i.e. `e(S, L_n)^{1/n} → m^m`, in ε–N form over the
rationals `a/b`: (i) `e(S,L_n) ≤ (m^m)^n` for all `n`; (ii) for every rational
`0 ≤ a/b < m^m`, eventually `(a/b)^n ≤ e(S,L_n)`. -/
theorem gamma (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m) :
    (∀ n, e cs m n ≤ (m ^ m) ^ n) ∧
    (∀ a b, a < b * m ^ m → ∃ N₀, ∀ n, N₀ ≤ n → a ^ n ≤ b ^ n * e cs m n) :=
  ⟨gamma_upper, fun _ _ hab => gamma_lower hcs h D hD hh hm hab⟩

end gamma

/-! ## 6. Rational form -/

theorem rat_mul_pow (x y : Rat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow x y n]; grind

/-- Every rational `q ≥ 0` is `a/b` with `a, b` natural, `b > 0` (`a = num`, `b = den`). -/
theorem rat_num_den (q : Rat) (hq : 0 ≤ q) : ∃ a b : Nat, 0 < b ∧ (a : Rat) = q * b := by
  have hb : (0 : Rat) < q.den := Rat.natCast_pos.mpr q.den_pos
  have hnum : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_⟩
  have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  rw [← Rat.intCast_natCast, hnum]
  have h2 := Rat.div_mul_cancel (a := (q.num : Rat)) (Rat.ne_of_gt hb)
  rw [← h1] at h2
  exact h2.symm

/-- `a^n ≤ b^n F` in `Nat` with `a = q b`, `b > 0`, is `q^n ≤ F` in `Rat`. -/
theorem rat_pow_le {q : Rat} {a b F n : Nat} (hb : 0 < b) (hqa : (a : Rat) = q * b)
    (h : a ^ n ≤ b ^ n * F) : q ^ n ≤ (F : Rat) := by
  rw [← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, hqa,
    rat_mul_pow, Rat.mul_comm ((b : Rat) ^ n)] at h
  exact Rat.le_of_mul_le_mul_right h (Rat.pow_pos (Rat.natCast_pos.mpr hb))

/-- **Fekete's lemma over `Rat`.** If `q ≥ 0` and `q^k < f(k)` for some `k ≥ 1`
(i.e. `q < f(k)^{1/k}`), then `q^n ≤ f(n)` for all large `n`. -/
theorem fekete_rat {f : Nat → Nat} (hsup : ∀ a b, f a * f b ≤ f (a + b)) {D : Nat}
    (hpos : ∀ r, D ≤ r → 1 ≤ f r) {k : Nat} (hk : 1 ≤ k) (q : Rat) (hq : 0 ≤ q)
    (hqk : q ^ k < (f k : Rat)) : ∃ N₀, ∀ n, N₀ ≤ n → q ^ n ≤ (f n : Rat) := by
  obtain ⟨a, b, hb, hqa⟩ := rat_num_den q hq
  have hbr : (0 : Rat) < b := Rat.natCast_pos.mpr hb
  have hab : a ^ k < b ^ k * f k := by
    rw [← Rat.natCast_lt_natCast, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, hqa,
      rat_mul_pow, Rat.mul_comm ((b : Rat) ^ k)]
    exact Rat.mul_lt_mul_of_pos_right hqk (Rat.pow_pos hbr)
  obtain ⟨N₀, hN⟩ := fekete hsup hpos hk hab
  exact ⟨N₀, fun n hn => rat_pow_le hb hqa (hN n hn)⟩

/-- **`γ(S) = n_S^{n_S}` over `Rat`**: `e(S,L_n) ≤ (m^m)^n` for all `n`, and for
every rational `0 ≤ q < m^m` eventually `q^n ≤ e(S,L_n)`. -/
theorem gamma_rat {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m)
    (h : Nat → Nat) (D : Nat) (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m) :
    (∀ n, (e cs m n : Rat) ≤ ((m : Rat) ^ m) ^ n) ∧
    (∀ q : Rat, 0 ≤ q → q < (m : Rat) ^ m →
      ∃ N₀, ∀ n, N₀ ≤ n → q ^ n ≤ (e cs m n : Rat)) := by
  refine ⟨fun n => ?_, fun q hq hqm => ?_⟩
  · rw [← Rat.natCast_pow, ← Rat.natCast_pow, Rat.natCast_le_natCast]; exact gamma_upper n
  · obtain ⟨a, b, hb, hqa⟩ := rat_num_den q hq
    have hab : a < b * m ^ m := by
      rw [← Rat.natCast_lt_natCast, hqa, Rat.natCast_mul, Rat.natCast_pow,
        Rat.mul_comm (b : Rat)]
      exact Rat.mul_lt_mul_of_pos_right hqm (Rat.natCast_pos.mpr hb)
    obtain ⟨N₀, hN⟩ := gamma_lower hcs h D hD hh hm hab
    exact ⟨N₀, fun n hn => rat_pow_le hb hqa (hN n hn)⟩

/-- Naturally labelled posets (`a < b` for every pair `(a, b)` of `cs`; e.g. a tree
with its vertices in preorder and `cs` the pairs `(ancestor, descendant)`). -/
theorem gamma_natural {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < p.2 ∧ p.2 < m)
    (hm : 1 ≤ m) :
    (∀ n, e cs m n ≤ (m ^ m) ^ n) ∧
    (∀ a b, a < b * m ^ m → ∃ N₀, ∀ n, N₀ ≤ n → a ^ n ≤ b ^ n * e cs m n) :=
  gamma (fun p hp => by have := hcs p hp; omega) (fun i => m - i) m
    (fun i => Nat.sub_le m i) (fun p hp => by have := hcs p hp; omega) hm

/-! ## 7. The limit `K → ∞` in the correlation theorems -/

/-- The polynomial `Ω(K) = ∑_{s ≤ p} c_s C(K,s)` (paper, Lemma `lema:polorden`,
with `c_s = ē_s(P)` and `c_p = e(P)`). -/
def omegaPoly (c : Nat → Nat) (p K : Nat) : Nat := sumR (fun s => c s * choose K s) (p + 1)

theorem sumR_le_mul_pow (c : Nat → Nat) (p K : Nat) (hK : 1 ≤ K) : ∀ t, t ≤ p →
    sumR (fun s => c s * choose K s) t * fact p ≤
      sumR (fun s => c s * fact p) t * K ^ (p - 1)
  | 0, _ => by simp [sumR]
  | t + 1, ht => by
    have ih := sumR_le_mul_pow c p K hK t (by omega)
    have h1 : choose K t * fact p ≤ fact p * K ^ (p - 1) := by
      calc choose K t * fact p ≤ choose K t * fact t * fact p := by
            rw [Nat.mul_comm (choose K t) (fact t), Nat.mul_assoc]
            exact Nat.le_mul_of_pos_left _ (fact_pos t)
        _ ≤ K ^ t * fact p := Nat.mul_le_mul_right _ (choose_fact_le_pow K t)
        _ ≤ K ^ (p - 1) * fact p :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (by omega))
        _ = fact p * K ^ (p - 1) := Nat.mul_comm _ _
    have h2 : c t * choose K t * fact p ≤ c t * fact p * K ^ (p - 1) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
    simp only [sumR]
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add ih h2

/-- **`Ω_P(K)/K^p → e(P)/p!`, in ratio form** (from the expansion of Lemma
`lema:polorden`): for `K ≥ 1`,
`c_p (K-p)^p ≤ Ω(K) p! ≤ c_p K^p + C K^{p-1}` with `C = p! ∑_{s<p} c_s`. -/
theorem omegaPoly_bounds (c : Nat → Nat) (p K : Nat) (hK : 1 ≤ K) :
    c p * (K - p) ^ p ≤ omegaPoly c p K * fact p ∧
    omegaPoly c p K * fact p ≤ c p * K ^ p + sumR (fun s => c s * fact p) p * K ^ (p - 1) := by
  constructor
  · unfold omegaPoly
    simp only [sumR]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (pow_le_choose_fact K p)) (Nat.le_add_left _ _)
  · unfold omegaPoly
    simp only [sumR]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (choose_fact_le_pow K p))
      (sumR_le_mul_pow c p K hK p (Nat.le_refl p))

/-- `teo:correlacion2` from its two unformalised inputs, with `Ω` written in the
basis `C(K,s)` (Lemma `lema:polorden`: `Ω_P(K) = ∑_{s ≤ |P|} ē_s(P) C(K,s)`,
`ē_{|P|}(P) = e(P)`): if `Ω_X = omegaPoly cX n`, `Ω_{X×Q} = omegaPoly cP (n m)`
and the discrete inequality `teo:correlacion2disc` holds for all `K`, then
`e(X×Q)/(nm)! ≥ (e(X)/n!)^m (e(Q)/m!)^n` with `e(X) = cX n`, `e(X×Q) = cP (nm)`. -/
theorem correlacion2_of_discrete (cX cP : Nat → Nat) {n m eQ : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdisc : ∀ K, omegaPoly cX n K ^ m * eQ ^ n ≤ omegaPoly cP (n * m) K * fact m ^ n) :
    cX n ^ m * eQ ^ n * fact (n * m) ≤ cP (n * m) * fact m ^ n * fact n ^ m := by
  refine limit_transfer (A := omegaPoly cP (n * m)) (B := omegaPoly cX n)
    (C := sumR (fun s => cP s * fact (n * m)) (n * m)) hn hm
    (fun K hK => (omegaPoly_bounds cP (n * m) K hK).2) (fun K => ?_) hdisc
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; rw [Nat.zero_sub, Nat.zero_pow hn, Nat.mul_zero]; exact Nat.zero_le _
  · exact (omegaPoly_bounds cX n K h0).1

/-! ## 8. Examples -/

/-- `St_2` (root `0`, leaves `1, 2`): for `q = 26 < 3^3`, eventually
`26^n ≤ e(St_2, L_n)`. -/
example : ∃ N₀, ∀ n, N₀ ≤ n → 26 ^ n ≤ 1 ^ n * e [(0, 1), (0, 2)] 3 n :=
  (gamma_natural (cs := [(0, 1), (0, 2)]) (m := 3) (by decide) (by decide)).2 26 1 (by decide)

/-- `L_2` against `L_n` (Catalan numbers): `Cat_n^{1/n} → 4`; e.g. eventually
`(39/10)^n ≤ Cat_n`. -/
example : ∃ N₀, ∀ n, N₀ ≤ n → (39 / 10 : Rat) ^ n ≤ (e [(0, 1)] 2 n : Rat) :=
  (gamma_rat (cs := [(0, 1)]) (m := 2) (by decide) (fun i => 2 - i) 2 (fun i => Nat.sub_le 2 i)
    (by decide) (by decide)).2 _ (by grind) (by grind)

example : e [(0, 1), (0, 2)] 3 3 = 192 ∧ (192 : Nat) ≤ (3 ^ 3) ^ 3 := by native_decide

/-- `Ω_{L_2}(K) = C(K,1) + C(K,2) = K(K+1)/2` (`ē_1 = ē_2 = 1`). -/
example : (List.range 6).map (omegaPoly (fun s => if s = 0 then 0 else 1) 2) =
    [0, 1, 3, 6, 10, 15] := by decide

end
