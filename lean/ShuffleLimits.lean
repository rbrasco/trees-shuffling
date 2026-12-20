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

namespace ShuffleLimits

/-! ## 1. Copied from `ShuffleGrowth.lean` (sections A–F, verbatim) -/

/-! ## A. Finite sums and products over `i < m` -/

def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumR f m + f m

def prodR (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prodR f m * f m

theorem sumR_congr {f g : Nat → Nat} : ∀ m, (∀ i, i < m → f i = g i) → sumR f m = sumR g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [sumR]
    rw [sumR_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem sumR_le {f g : Nat → Nat} : ∀ m, (∀ i, i < m → f i ≤ g i) → sumR f m ≤ sumR g m
  | 0, _ => Nat.le_refl _
  | m + 1, h => by
    simp only [sumR]
    exact Nat.add_le_add (sumR_le m (fun i hi => h i (by omega))) (h m (by omega))

theorem sumR_mul (f : Nat → Nat) (c : Nat) : ∀ m, sumR f m * c = sumR (fun i => f i * c) m
  | 0 => by simp [sumR]
  | m + 1 => by simp only [sumR]; rw [Nat.add_mul, sumR_mul f c m]

theorem sumR_add (f g : Nat → Nat) : ∀ m, sumR (fun i => f i + g i) m = sumR f m + sumR g m
  | 0 => rfl
  | m + 1 => by simp only [sumR]; rw [sumR_add f g m]; omega

theorem sumR_const (c : Nat) : ∀ m, sumR (fun _ => c) m = m * c
  | 0 => by simp [sumR]
  | m + 1 => by simp only [sumR]; rw [sumR_const c m, Nat.succ_mul]

theorem sumR_eq_zero {f : Nat → Nat} : ∀ m, sumR f m = 0 → ∀ i, i < m → f i = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, h, i, hi => by
    simp only [sumR] at h
    by_cases him : i = m
    · subst him; omega
    · exact sumR_eq_zero m (by omega) i (by omega)

/-- Shift: `∑_{i<m+1} f i = f 0 + ∑_{i<m} f (i+1)`. -/
theorem sumR_succ' (f : Nat → Nat) : ∀ m, sumR f (m + 1) = f 0 + sumR (fun i => f (i + 1)) m
  | 0 => by simp [sumR]
  | m + 1 => by
    rw [sumR, sumR_succ' f m, sumR]; omega

theorem prodR_congr {f g : Nat → Nat} : ∀ m, (∀ i, i < m → f i = g i) → prodR f m = prodR g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [prodR]
    rw [prodR_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem prodR_const (c : Nat) : ∀ m, prodR (fun _ => c) m = c ^ m
  | 0 => rfl
  | m + 1 => by simp only [prodR]; rw [prodR_const c m, Nat.pow_succ]

theorem prodR_pos {f : Nat → Nat} : ∀ m, (∀ i, i < m → 0 < f i) → 0 < prodR f m
  | 0, _ => Nat.one_pos
  | m + 1, h => by
    simp only [prodR]
    exact Nat.mul_pos (prodR_pos m (fun i hi => h i (by omega))) (h m (by omega))

/-! ## B. Factorials -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-! ## C. The word model -/

abbrev State := Nat → Nat

/-- Add one occurrence of the letter `i`. -/
def upd (x : State) (i : Nat) : State := fun j => if j = i then x i + 1 else x j

theorem upd_self (x : State) (i : Nat) : upd x i i = x i + 1 := by simp [upd]

theorem upd_ne {x : State} {i j : Nat} (h : j ≠ i) : upd x i j = x j := by simp [upd, h]

/-- Validity of a state: `x b ≤ x a` for every `(a, b) ∈ cs`. -/
def ok (cs : List (Nat × Nat)) (x : State) : Bool := cs.all fun p => decide (x p.2 ≤ x p.1)

theorem ok_iff {cs : List (Nat × Nat)} {x : State} :
    ok cs x = true ↔ ∀ p ∈ cs, x p.2 ≤ x p.1 := by
  simp [ok, List.all_eq_true]

/-- Number of valid paths from `x` to `d` in `f` steps. -/
def paths (cs : List (Nat × Nat)) (m : Nat) : Nat → State → State → Nat
  | 0, _, _ => 1
  | f + 1, x, d => sumR (fun i => if x i < d i ∧ ok cs (upd x i) = true
      then paths cs m f (upd x i) d else 0) m

/-- `e(S, L_n)` in the word model. -/
def e (cs : List (Nat × Nat)) (m n : Nat) : Nat := paths cs m (m * n) (fun _ => 0) (fun _ => n)

/-- The number of words with `k` occurrences of each of `m` letters. -/
def multi (m k : Nat) : Nat := paths [] m (m * k) (fun _ => 0) (fun _ => k)

/-- `∑_{i<m} (d i - x i)`: the number of steps from `x` to `d`. -/
def dist (m : Nat) (x d : State) : Nat := sumR (fun i => d i - x i) m

theorem dist_upd {m : Nat} {x d : State} {i : Nat} (hi : i < m) (hxd : x i < d i) :
    dist m (upd x i) d + 1 = dist m x d := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [dist, sumR] at ih ⊢
    by_cases him : i = m
    · subst him
      rw [sumR_congr i (g := fun j => d j - x j) (fun j hj => by rw [upd_ne (by omega)]),
        upd_self]
      omega
    · have := ih (by omega)
      rw [upd_ne (Ne.symm him)]
      omega

theorem eq_of_dist_zero {m : Nat} {x d : State} (h : dist m x d = 0)
    (hle : ∀ i, i < m → x i ≤ d i) : ∀ i, i < m → x i = d i := by
  intro i hi
  have h1 : d i - x i = 0 := sumR_eq_zero m h i hi
  have := hle i hi
  omega

theorem dist_add {m : Nat} {x y z : State} (hxy : ∀ i, i < m → x i ≤ y i)
    (hyz : ∀ i, i < m → y i ≤ z i) : dist m x z = dist m x y + dist m y z := by
  unfold dist
  rw [← sumR_add]
  exact sumR_congr m (fun i hi => by have := hxy i hi; have := hyz i hi; omega)

theorem ok_congr {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m)
    {x y : State} (h : ∀ i, i < m → x i = y i) : ok cs x = ok cs y := by
  apply Bool.eq_iff_iff.mpr
  rw [ok_iff, ok_iff]
  constructor
  · intro H p hp
    have := H p hp
    rwa [← h p.1 (hcs p hp).1, ← h p.2 (hcs p hp).2]
  · intro H p hp
    have := H p hp
    rwa [h p.1 (hcs p hp).1, h p.2 (hcs p hp).2]

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem ok_nil (x : State) : ok [] x = true := rfl

theorem le_upd (x : State) (i j : Nat) : x j ≤ upd x i j := by
  by_cases h : j = i
  · subst h; rw [upd_self]; omega
  · rw [upd_ne h]; omega

theorem upd_le {m : Nat} {x y : State} {i : Nat} (hxy : ∀ j, j < m → x j ≤ y j) (hi : x i < y i) :
    ∀ j, j < m → upd x i j ≤ y j := by
  intro j hj
  by_cases h : j = i
  · subst h; rw [upd_self]; omega
  · rw [upd_ne h]; exact hxy j hj

theorem prodR_upd {m : Nat} {x d : State} {i : Nat} (hi : i < m) (hxd : x i < d i) :
    prodR (fun j => fact (d j - x j)) m = (d i - x i) * prodR (fun j => fact (d j - upd x i j)) m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prodR]
    by_cases him : i = m
    · subst him
      rw [prodR_congr i (f := fun j => fact (d j - upd x i j)) (g := fun j => fact (d j - x j))
          (fun j hj => by rw [upd_ne (by omega)]),
        upd_self, show d i - x i = (d i - (x i + 1)) + 1 by omega, fact, Nat.mul_left_comm]
    · rw [ih (by omega), upd_ne (Ne.symm him), Nat.mul_assoc]

/-! ## D. Properties of `paths` -/

section paths
variable {cs : List (Nat × Nat)} {m : Nat}

theorem paths_zero (x d : State) : paths cs m 0 x d = 1 := rfl

theorem paths_succ (f : Nat) (x d : State) : paths cs m (f + 1) x d =
    sumR (fun i => if x i < d i ∧ ok cs (upd x i) = true then paths cs m f (upd x i) d else 0) m :=
  rfl

/-- `paths` only depends on the coordinates `< m` of the starting state. -/
theorem paths_congr (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) :
    ∀ (f : Nat) (x x' d : State), (∀ i, i < m → x i = x' i) →
      paths cs m f x d = paths cs m f x' d
  | 0, _, _, _, _ => rfl
  | f + 1, x, x', d, h => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i hi
    have hu : ∀ j, j < m → upd x i j = upd x' i j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [upd_self, upd_self, h j hj]
      · rw [upd_ne hji, upd_ne hji, h j hj]
    rw [ok_congr hcs hu, paths_congr hcs f (upd x i) (upd x' i) d hu, h i hi]

/-- `paths` only depends on the coordinates `< m` of the target. -/
theorem paths_congr_d : ∀ (f : Nat) (x d d' : State), (∀ i, i < m → d i = d' i) →
    paths cs m f x d = paths cs m f x d'
  | 0, _, _, _, _ => rfl
  | f + 1, x, d, d', h => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i hi
    rw [paths_congr_d f (upd x i) d d' h, h i hi]

theorem paths_le_free : ∀ (f : Nat) (x d : State), paths cs m f x d ≤ paths [] m f x d
  | 0, _, _ => Nat.le_refl _
  | f + 1, x, d => by
    rw [paths_succ, paths_succ]
    apply sumR_le m
    intro i _
    by_cases h1 : x i < d i
    · by_cases h2 : ok cs (upd x i) = true
      · rw [ite_t ⟨h1, h2⟩, ite_t ⟨h1, ok_nil _⟩]; exact paths_le_free f _ d
      · rw [ite_f (fun h => h2 h.2)]; exact Nat.zero_le _
    · rw [ite_f (fun h => h1 h.1)]; exact Nat.zero_le _

theorem free_le_pow : ∀ (f : Nat) (x d : State), paths [] m f x d ≤ m ^ f
  | 0, _, _ => Nat.le_refl _
  | f + 1, x, d => by
    rw [paths_succ, Nat.pow_succ, Nat.mul_comm, ← sumR_const]
    apply sumR_le m
    intro i _
    split
    · exact free_le_pow f _ d
    · exact Nat.zero_le _

/-- Concatenation of paths. -/
theorem paths_concat (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) :
    ∀ (f g : Nat) (x y d : State), (∀ i, i < m → x i ≤ y i) → (∀ i, i < m → y i ≤ d i) →
      dist m x y = f → paths cs m f x y * paths cs m g y d ≤ paths cs m (f + g) x d
  | 0, g, x, y, d, hxy, _, hf => by
    rw [paths_zero, Nat.one_mul, Nat.zero_add,
      paths_congr hcs g x y d (eq_of_dist_zero hf hxy)]
    exact Nat.le_refl _
  | f + 1, g, x, y, d, hxy, hyd, hf => by
    rw [show f + 1 + g = (f + g) + 1 by omega, paths_succ, paths_succ, sumR_mul]
    apply sumR_le m
    intro i hi
    by_cases hc : x i < y i ∧ ok cs (upd x i) = true
    · rw [ite_t hc, ite_t ⟨Nat.lt_of_lt_of_le hc.1 (hyd i hi), hc.2⟩]
      apply paths_concat hcs f g (upd x i) y d (upd_le hxy hc.1) hyd
      have := dist_upd (m := m) (d := y) hi hc.1
      omega
    · rw [ite_f hc, Nat.zero_mul]; exact Nat.zero_le _

/-- If every state of the box `[x, d]` is valid, the constraints play no role. -/
theorem paths_box : ∀ (f : Nat) (x d : State), (∀ i, i < m → x i ≤ d i) →
    (∀ z : State, (∀ i, i < m → x i ≤ z i ∧ z i ≤ d i) → ok cs z = true) →
      paths cs m f x d = paths [] m f x d
  | 0, _, _, _, _ => rfl
  | f + 1, x, d, hxd, hbox => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i _
    by_cases hlt : x i < d i
    · have hb' : ∀ z : State, (∀ j, j < m → upd x i j ≤ z j ∧ z j ≤ d j) → ok cs z = true :=
        fun z hz => hbox z (fun j hj => ⟨Nat.le_trans (le_upd x i j) (hz j hj).1, (hz j hj).2⟩)
      have hu := upd_le hxd hlt
      have hz : ok cs (upd x i) = true := hb' _ (fun j hj => ⟨Nat.le_refl _, hu j hj⟩)
      rw [ite_t ⟨hlt, hz⟩, ite_t ⟨hlt, ok_nil _⟩, paths_box f (upd x i) d hu hb']
    · rw [ite_f (fun h => hlt h.1), ite_f (fun h => hlt h.1)]

/-- The unconstrained count is a multinomial coefficient. -/
theorem free_closed : ∀ (f : Nat) (x d : State), (∀ i, i < m → x i ≤ d i) → dist m x d = f →
    paths [] m f x d * prodR (fun i => fact (d i - x i)) m = fact f
  | 0, x, d, hxd, hf => by
    rw [paths_zero, Nat.one_mul, prodR_congr m (g := fun _ => 1) (fun i hi => by
      rw [show d i - x i = 0 by have := eq_of_dist_zero hf hxd i hi; omega]; rfl),
      prodR_const, Nat.one_pow]
    rfl
  | f + 1, x, d, hxd, hf => by
    rw [paths_succ, sumR_mul, sumR_congr m (g := fun i => (d i - x i) * fact f) ?_, ← sumR_mul]
    · show dist m x d * fact f = fact (f + 1)
      rw [hf]; rfl
    · intro i hi
      by_cases hlt : x i < d i
      · rw [ite_t ⟨hlt, ok_nil _⟩, prodR_upd hi hlt, Nat.mul_left_comm,
          free_closed f (upd x i) d (upd_le hxd hlt)
            (by have := dist_upd (m := m) (d := d) hi hlt; omega)]
      · rw [ite_f (fun h => hlt h.1), Nat.zero_mul, show d i - x i = 0 by omega, Nat.zero_mul]

theorem free_pos {f : Nat} {x d : State} (hxd : ∀ i, i < m → x i ≤ d i) (hf : dist m x d = f) :
    0 < paths [] m f x d := by
  have h := free_closed f x d hxd hf
  have h1 := fact_pos f
  rw [← h] at h1
  exact Nat.pos_of_mul_pos_right h1

theorem dist_const (a b : Nat) : dist m (fun _ => a) (fun _ => b) = m * (b - a) :=
  sumR_const (b - a) m

theorem multi_closed (k : Nat) : multi m k * fact k ^ m = fact (m * k) := by
  have h := free_closed (m := m) (m * k) (fun _ => 0) (fun _ => k) (fun _ _ => Nat.zero_le _)
    (by rw [dist_const, Nat.sub_zero])
  rw [prodR_const] at h
  exact h

theorem multi_pos (k : Nat) : 0 < multi m k :=
  free_pos (fun _ _ => Nat.zero_le _) (by rw [dist_const, Nat.sub_zero])

/-- Upper bound: `e(S, L_n) ≤ m^(m n)`. -/
theorem e_upper (n : Nat) : e cs m n ≤ m ^ (m * n) :=
  Nat.le_trans (paths_le_free _ _ _) (free_le_pow _ _ _)

/-- Upper bound: `e(S, L_n) ≤ (m n)! / (n!)^m`. -/
theorem e_upper_multinomial (n : Nat) : e cs m n * fact n ^ m ≤ fact (m * n) := by
  rw [← multi_closed (m := m) n]
  exact Nat.mul_le_mul_right _ (paths_le_free _ _ _)

/-! ### Translation invariance and supermultiplicativity -/

theorem upd_shift (x : State) (c i : Nat) :
    upd (fun j => x j + c) i = fun j => upd x i j + c := by
  funext j
  by_cases h : j = i
  · subst h; rw [upd_self, upd_self]; omega
  · rw [upd_ne h, upd_ne h]

theorem ok_shift (y : State) (c : Nat) : ok cs (fun j => y j + c) = ok cs y := by
  apply Bool.eq_iff_iff.mpr
  rw [ok_iff, ok_iff]
  constructor
  · intro H p hp; have := H p hp; omega
  · intro H p hp; have := H p hp; omega

theorem paths_shift (c : Nat) : ∀ (f : Nat) (x d : State),
    paths cs m f (fun i => x i + c) (fun i => d i + c) = paths cs m f x d
  | 0, _, _ => rfl
  | f + 1, x, d => by
    rw [paths_succ, paths_succ]
    apply sumR_congr m
    intro i _
    rw [upd_shift, ok_shift, paths_shift c f (upd x i) d]
    by_cases h : x i < d i
    · simp only [Nat.add_lt_add_iff_right, h]
    · simp only [Nat.add_lt_add_iff_right, h]

/-- `e(S, L_a) e(S, L_b) ≤ e(S, L_{a+b})` (paper, Prop. `prop:cadenasgen`(iv)). -/
theorem e_superadd (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (a b : Nat) :
    e cs m a * e cs m b ≤ e cs m (a + b) := by
  have h := paths_concat (cs := cs) hcs (m * a) (m * b) (fun _ => 0) (fun _ => a) (fun _ => a + b)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_add_right _ _) (by rw [dist_const, Nat.sub_zero])
  have hs := paths_shift (cs := cs) (m := m) a (m * b) (fun _ => 0) (fun _ => b)
  simp only [Nat.zero_add] at hs
  rw [show (fun _ : Nat => b + a) = (fun _ : Nat => a + b) by funext; omega] at hs
  unfold e
  rw [← hs, Nat.mul_add]
  exact h

/-! ### Chains of boxes -/

theorem chain_mono (s : Nat → State) (hmono : ∀ j i, i < m → s j i ≤ s (j + 1) i) :
    ∀ J i, i < m → s 0 i ≤ s J i
  | 0, _, _ => Nat.le_refl _
  | J + 1, i, hi => Nat.le_trans (chain_mono s hmono J i hi) (hmono J i hi)

theorem paths_chain (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (s : Nat → State)
    (hmono : ∀ j i, i < m → s j i ≤ s (j + 1) i) : ∀ J,
    prodR (fun j => paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1))) J ≤
      paths cs m (dist m (s 0) (s J)) (s 0) (s J)
  | 0 => by
    have : dist m (s 0) (s 0) = 0 := by
      unfold dist
      rw [sumR_congr m (g := fun _ => 0) (fun i _ => Nat.sub_self _), sumR_const, Nat.mul_zero]
    rw [this]; exact Nat.le_refl _
  | J + 1 => by
    have h0J := chain_mono s hmono J
    rw [prodR, dist_add (m := m) h0J (hmono J)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (paths_chain hcs s hmono J))
      (paths_concat hcs _ _ _ _ _ h0J (hmono J) rfl)

/-! ### The staircase -/

/-- `s_j(i) = k · min(L, j + h(i) - D)`: the letter `i` starts moving at time
`D - h(i)`, by `k` per box, until it reaches `k L`. -/
def stair (k L D : Nat) (h : Nat → Nat) (j : Nat) : State := fun i => k * min L (j + h i - D)

theorem stair_mono (k L D : Nat) (h : Nat → Nat) (j i : Nat) :
    stair k L D h j i ≤ stair k L D h (j + 1) i :=
  Nat.mul_le_mul_left k (by omega)

theorem stair_zero (k L D : Nat) (h : Nat → Nat) (hD : ∀ i, h i ≤ D) :
    stair k L D h 0 = fun _ => 0 := by
  funext i
  have := hD i
  simp only [stair, show min L (0 + h i - D) = 0 by omega, Nat.mul_zero]

theorem stair_top (k L D : Nat) (h : Nat → Nat) (i : Nat) :
    stair k L D h (L + D) i = k * L := by
  simp only [stair, show min L (L + D + h i - D) = L by omega]

/-- Every state between two consecutive steps of the staircase is valid. -/
theorem stair_box (k L D : Nat) (h : Nat → Nat) (hh : ∀ p ∈ cs, h p.2 < h p.1) (j : Nat)
    (z : State) (hz : ∀ i, i < m → stair k L D h j i ≤ z i ∧ z i ≤ stair k L D h (j + 1) i)
    (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) : ok cs z = true := by
  rw [ok_iff]
  intro p hp
  have h1 := (hz p.2 (hcs p hp).2).2
  have h2 := (hz p.1 (hcs p hp).1).1
  have h3 : stair k L D h (j + 1) p.2 ≤ stair k L D h j p.1 :=
    Nat.mul_le_mul_left k (by have := hh p hp; omega)
  omega

/-- In the boxes `D ≤ j < L` every letter moves by exactly `k`. -/
theorem stair_full (k L D : Nat) (h : Nat → Nat) (hD : ∀ i, h i ≤ D) (j : Nat) (hj1 : D ≤ j)
    (hj2 : j < L) (i : Nat) : stair k L D h (j + 1) i - stair k L D h j i = k := by
  simp only [stair]
  rw [show min L (j + 1 + h i - D) = min L (j + h i - D) + 1 by have := hD i; omega,
    Nat.mul_succ]
  omega

/-- `∏_{j<J} g j ≥ M^N` if `g ≥ 1` and `g = M` on `[D, D+N)`. -/
theorem pow_le_prodR (g : Nat → Nat) (M D N : Nat) (h1 : ∀ j, 1 ≤ g j)
    (h2 : ∀ j, D ≤ j → j < D + N → g j = M) : ∀ J, M ^ (min J (D + N) - D) ≤ prodR g J
  | 0 => by simp [prodR]
  | J + 1 => by
    have ih := pow_le_prodR g M D N h1 h2 J
    rw [prodR]
    by_cases hJ : D ≤ J ∧ J < D + N
    · rw [show min (J + 1) (D + N) - D = min J (D + N) - D + 1 by omega, Nat.pow_succ,
        h2 J hJ.1 hJ.2]
      exact Nat.mul_le_mul_right _ ih
    · rw [show min (J + 1) (D + N) - D = min J (D + N) - D by omega, ← Nat.mul_one (M ^ _)]
      exact Nat.mul_le_mul ih (h1 J)

/-- **Lower bound (staircase construction).** If `h` is a strict grading of the
constraints bounded by `D`, then `e(S, L_{k(N+D)}) ≥ multi(m,k)^N`. -/
theorem growth_lower (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m) (h : Nat → Nat) (D : Nat)
    (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (k N : Nat) :
    multi m k ^ N ≤ e cs m (k * (N + D)) := by
  let L := N + D
  let s := stair k L D h
  have hmono : ∀ j i, i < m → s j i ≤ s (j + 1) i := fun j i _ => stair_mono k L D h j i
  -- every box count is the unconstrained one
  have hbox : ∀ j, paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) =
      paths [] m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) := fun j =>
    paths_box _ _ _ (hmono j) (fun z hz => stair_box k L D h hh j z hz hcs)
  have hg1 : ∀ j, 1 ≤ paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) := fun j => by
    rw [hbox j]; exact free_pos (hmono j) rfl
  have hg2 : ∀ j, D ≤ j → j < D + N →
      paths cs m (dist m (s j) (s (j + 1))) (s j) (s (j + 1)) = multi m k := fun j hj1 hj2 => by
    have hfull : ∀ i, s (j + 1) i - s j i = k := stair_full k L D h hD j hj1 (by omega)
    have hd : dist m (s j) (s (j + 1)) = m * k := by
      unfold dist; rw [sumR_congr m (g := fun _ => k) (fun i _ => hfull i), sumR_const]
    rw [hbox j]
    have h1 := free_closed (m := m) _ (s j) (s (j + 1)) (hmono j) rfl
    rw [prodR_congr m (g := fun _ => fact k) (fun i _ => by rw [hfull i]), prodR_const, hd,
      ← multi_closed (m := m) k] at h1
    rw [hd]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (fact_pos k)) h1
  have hprod := pow_le_prodR _ (multi m k) D N hg1 hg2 (L + D)
  rw [show min (L + D) (D + N) - D = N by omega] at hprod
  have hchain := paths_chain hcs s hmono (L + D)
  have hd : dist m (s 0) (s (L + D)) = m * (k * L) := by
    unfold dist
    rw [sumR_congr m (g := fun _ => k * L) (fun i _ => by
      show stair k L D h (L + D) i - stair k L D h 0 i = k * L
      rw [stair_top, stair_zero k L D h hD]; rfl), sumR_const]
  rw [hd, show s 0 = (fun _ => 0) from stair_zero k L D h hD,
    paths_congr_d _ _ _ (fun _ => k * L) (fun i _ => stair_top k L D h i)] at hchain
  exact Nat.le_trans hprod hchain

end paths

/-! ## E. The binomial theorem and the maximal term -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, i + 1 => choose n i + choose n (i + 1)

theorem choose_eq_zero : ∀ n i, n < i → choose n i = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i + 1, h => by
    rw [choose, choose_eq_zero n i (by omega), choose_eq_zero n (i + 1) (by omega)]

theorem choose_mul_fact : ∀ n i, i ≤ n → choose n i * fact i * fact (n - i) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, i + 1, h => by
    rw [choose, show n + 1 - (i + 1) = n - i by omega]
    by_cases hin : i = n
    · subst hin
      rw [choose_eq_zero i (i + 1) (by omega), Nat.add_zero]
      have hc : choose i i * fact i = fact i := by
        have := choose_mul_fact i i (Nat.le_refl i)
        rw [Nat.sub_self, show fact 0 = 1 from rfl, Nat.mul_one] at this
        exact this
      rw [Nat.sub_self]
      show choose i i * ((i + 1) * fact i) * fact 0 = (i + 1) * fact i
      rw [show fact 0 = 1 from rfl, Nat.mul_one, Nat.mul_left_comm, hc]
    · have e1 := choose_mul_fact n i (by omega)
      have e2 := choose_mul_fact n (i + 1) (by omega)
      obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
      rw [ht, fact] at e1
      rw [show n - (i + 1) = t by omega, fact] at e2
      rw [ht, fact, fact]
      show _ = (n + 1) * fact n
      rw [show n + 1 = (i + 1) + (t + 1) by omega, Nat.add_mul]
      calc (choose n i * ((i + 1) * fact i) + choose n (i + 1) * ((i + 1) * fact i)) *
              ((t + 1) * fact t)
          = (i + 1) * (choose n i * fact i * ((t + 1) * fact t)) +
              (t + 1) * (choose n (i + 1) * ((i + 1) * fact i) * fact t) := by grind
        _ = (i + 1 + (t + 1)) * fact n := by rw [e1, e2, ← Nat.add_mul]

theorem choose_succ_mul (n i : Nat) : choose n (i + 1) * (i + 1) = choose n i * (n - i) := by
  by_cases h : i < n
  · have e1 := choose_mul_fact n i (by omega)
    have e2 := choose_mul_fact n (i + 1) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
    rw [ht, fact] at e1
    rw [show n - (i + 1) = t by omega, fact] at e2
    rw [ht]
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos i) (fact_pos t))
    rw [← e2] at e1
    grind
  · rw [choose_eq_zero n (i + 1) (by omega), show n - i = 0 by omega, Nat.zero_mul, Nat.mul_zero]

/-- The binomial theorem: `∑_{i ≤ n} C(n,i) j^(n-i) = (j+1)^n`. -/
theorem binomial (j : Nat) : ∀ n, sumR (fun i => choose n i * j ^ (n - i)) (n + 1) = (j + 1) ^ n
  | 0 => by simp [sumR, choose]
  | n + 1 => by
    have ih := binomial j n
    rw [sumR_succ', sumR_congr (n + 1)
      (g := fun i => choose n i * j ^ (n - i) + choose n (i + 1) * j ^ (n - i))
      (fun i _ => by
        simp only [choose, show n + 1 - (i + 1) = n - i by omega]; rw [Nat.add_mul]),
      sumR_add, ih, sumR, choose_eq_zero n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    have hj : (j + 1) ^ n * j = j ^ (n + 1) + sumR (fun i => choose n (i + 1) * j ^ (n - i)) n := by
      rw [← ih, sumR_mul, sumR_succ']
      simp only [choose, Nat.sub_zero, Nat.one_mul, Nat.pow_succ]
      congr 1
      apply sumR_congr n
      intro i hi
      rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one, show n - (i + 1) + 1 = n - i by omega]
    rw [Nat.pow_succ, Nat.mul_succ, hj]
    simp only [choose, Nat.sub_zero, Nat.one_mul]
    omega

/-- The `i`-th term of `(j+1)^N = ∑ C(N,i) j^(N-i)`. -/
def term (N j i : Nat) : Nat := choose N i * j ^ (N - i)

theorem term_ratio (N j i : Nat) (hi : i < N) :
    term N j (i + 1) * (j * (i + 1)) = term N j i * (N - i) := by
  unfold term
  have hp : j ^ (N - (i + 1)) * j = j ^ (N - i) := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hc := choose_succ_mul N i
  generalize choose N (i + 1) = c1 at *
  generalize choose N i = c0 at *
  generalize N - i = r at *
  rw [← hp]
  calc c1 * j ^ (N - (i + 1)) * (j * (i + 1)) = (c1 * (i + 1)) * (j ^ (N - (i + 1)) * j) := by
        grind
    _ = (c0 * r) * (j ^ (N - (i + 1)) * j) := by rw [hc]
    _ = c0 * (j ^ (N - (i + 1)) * j) * r := by grind

theorem term_up {N j k i : Nat} (hj : 1 ≤ j) (hN : N = (j + 1) * k) (hik : i < k) :
    term N j i ≤ term N j (i + 1) := by
  have h1 : j * (i + 1) ≤ j * k := Nat.mul_le_mul_left j hik
  have h2 : (j + 1) * k = j * k + k := Nat.succ_mul j k
  have hpos : 0 < j * (i + 1) := Nat.mul_pos hj (Nat.succ_pos i)
  have hr := term_ratio N j i (by omega)
  have hle : j * (i + 1) ≤ N - i := by
    generalize j * k = a at *; generalize j * (i + 1) = b at *; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [hr]
  exact Nat.mul_le_mul_left _ hle

theorem term_down {N j k i : Nat} (hN : N = (j + 1) * k) (hki : k ≤ i) (hiN : i < N) :
    term N j (i + 1) ≤ term N j i := by
  have h1 : j * k ≤ j * (i + 1) := Nat.mul_le_mul_left j (by omega)
  have h2 : (j + 1) * k = j * k + k := Nat.succ_mul j k
  have hr := term_ratio N j i hiN
  have hle : N - i ≤ j * (i + 1) := by
    generalize j * k = a at *; generalize j * (i + 1) = b at *; omega
  by_cases hj : j = 0
  · subst hj
    unfold term
    rw [Nat.zero_pow (by omega), Nat.mul_zero]; exact Nat.zero_le _
  · have hpos : 0 < j * (i + 1) := Nat.mul_pos (by omega) (Nat.succ_pos i)
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [hr]
    exact Nat.mul_le_mul_left _ hle

/-- The maximal term is the `k`-th one when `N = (j+1) k`. -/
theorem term_le_max {N j k : Nat} (hj : 1 ≤ j) (hN : N = (j + 1) * k) :
    ∀ i, i ≤ N → term N j i ≤ term N j k := by
  have hkN : k ≤ N := by rw [hN, Nat.succ_mul]; omega
  have up : ∀ d i, i + d = k → term N j i ≤ term N j k := by
    intro d
    induction d with
    | zero => intro i h; rw [show i = k by omega]; exact Nat.le_refl _
    | succ d ih =>
      intro i h
      exact Nat.le_trans (term_up hj hN (by omega)) (ih (i + 1) (by omega))
  have down : ∀ i, k ≤ i → i ≤ N → term N j i ≤ term N j k := by
    intro i
    induction i with
    | zero => intro h _; rw [show k = 0 by omega]; exact Nat.le_refl _
    | succ i ih =>
      intro h1 h2
      by_cases hk : k = i + 1
      · rw [hk]; exact Nat.le_refl _
      · exact Nat.le_trans (term_down hN (by omega) (by omega)) (ih (by omega) (by omega))
  intro i hi
  by_cases h : i ≤ k
  · exact up (k - i) i (by omega)
  · exact down i (by omega) hi

/-- `(j+1)^((j+1)k) k! (jk)! ≤ ((j+1)k+1) ((j+1)k)! j^(jk)`. -/
theorem binom_step (j k : Nat) (hj : 1 ≤ j) :
    (j + 1) ^ ((j + 1) * k) * fact k * fact (j * k) ≤
      ((j + 1) * k + 1) * fact ((j + 1) * k) * j ^ (j * k) := by
  have hNk : (j + 1) * k - k = j * k := by rw [Nat.succ_mul]; omega
  have hkN : k ≤ (j + 1) * k := by rw [Nat.succ_mul]; omega
  have hmax : (j + 1) ^ ((j + 1) * k) ≤ ((j + 1) * k + 1) * term ((j + 1) * k) j k := by
    rw [← binomial j ((j + 1) * k), ← sumR_const (term ((j + 1) * k) j k) ((j + 1) * k + 1)]
    exact sumR_le _ (fun i hi => term_le_max hj rfl i (by omega))
  have hc := choose_mul_fact ((j + 1) * k) k hkN
  rw [hNk] at hc
  calc (j + 1) ^ ((j + 1) * k) * fact k * fact (j * k)
      ≤ ((j + 1) * k + 1) * term ((j + 1) * k) j k * fact k * fact (j * k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmax)
    _ = ((j + 1) * k + 1) * (choose ((j + 1) * k) k * fact k * fact (j * k)) * j ^ (j * k) := by
        unfold term; rw [hNk]; grind
    _ = ((j + 1) * k + 1) * fact ((j + 1) * k) * j ^ (j * k) := by rw [hc]

/-- `m^(mk) (k!)^m ≤ (mk+1)^(m-1) (mk)!`. -/
theorem pow_fact_le (k : Nat) : ∀ m, 1 ≤ m → m ^ (m * k) * fact k ^ m ≤ (m * k + 1) ^ (m - 1) * fact (m * k)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_fact_le k (m + 1) (by omega)
    have hb := binom_step (m + 1) k (by omega)
    have hq : ((m + 1) * k + 1) ^ m ≤ ((m + 2) * k + 1) ^ m :=
      Nat.pow_le_pow_left (by have := Nat.mul_le_mul_right k (show m + 1 ≤ m + 2 by omega); omega) m
    have hX := fact_pos ((m + 1) * k)
    rw [show m + 1 - 1 = m by omega] at ih
    rw [show m + 2 - 1 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega] at *
    generalize (m + 2) ^ ((m + 2) * k) = A at *
    generalize fact k = F at *
    generalize fact ((m + 1) * k) = X at *
    generalize (m + 2) * k + 1 = B at *
    generalize fact ((m + 2) * k) = Y at *
    generalize (m + 1) ^ ((m + 1) * k) = W at *
    generalize ((m + 1) * k + 1) ^ m = Q at *
    apply Nat.le_of_mul_le_mul_right _ hX
    calc A * F ^ (m + 2) * X = (A * F * X) * F ^ (m + 1) := by rw [Nat.pow_succ]; grind
      _ ≤ (B * Y * W) * F ^ (m + 1) := Nat.mul_le_mul_right _ hb
      _ = B * Y * (W * F ^ (m + 1)) := by grind
      _ ≤ B * Y * (Q * X) := Nat.mul_le_mul_left _ ih
      _ ≤ B * Y * (B ^ m * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
      _ = B ^ (m + 1) * Y * X := by rw [Nat.pow_succ]; grind

/-- `m^(mk) ≤ (mk+1)^(m-1) · multi(m,k)`: `multi(m,k)^{1/k} → m^m`. -/
theorem pow_le_multi (m k : Nat) (hm : 1 ≤ m) : m ^ (m * k) ≤ (m * k + 1) ^ (m - 1) * multi m k := by
  have h := pow_fact_le k m hm
  rw [← multi_closed (m := m) k, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (fact_pos k))

/-! ## F. Main theorem -/

/-- **`γ(S) = n_S^{n_S}` in integer form.** For every strictly graded constraint
system and all `k, N`: `m^(mkN) ≤ (mk+1)^((m-1)N) · e(S, L_{k(N+D)})`. -/
theorem growth_lower_pow {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < m ∧ p.2 < m)
    (h : Nat → Nat) (D : Nat) (hD : ∀ i, h i ≤ D) (hh : ∀ p ∈ cs, h p.2 < h p.1) (hm : 1 ≤ m)
    (k N : Nat) : m ^ (m * k * N) ≤ (m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + D)) :=
  calc m ^ (m * k * N) = (m ^ (m * k)) ^ N := Nat.pow_mul _ _ _
    _ ≤ ((m * k + 1) ^ (m - 1) * multi m k) ^ N := Nat.pow_le_pow_left (pow_le_multi m k hm) N
    _ = (m * k + 1) ^ ((m - 1) * N) * multi m k ^ N := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ (m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + D)) :=
        Nat.mul_le_mul_left _ (growth_lower hcs h D hD hh k N)

/-- Naturally labelled posets (`a < b` for every constraint `(a, b)`; e.g. the
pairs `(parent, child)` of a tree with its vertices in preorder): take
`h i = m - i`, `D = m`. -/
theorem growth_natural {cs : List (Nat × Nat)} {m : Nat} (hcs : ∀ p ∈ cs, p.1 < p.2 ∧ p.2 < m)
    (hm : 1 ≤ m) (k N : Nat) :
    m ^ (m * k * N) ≤ (m * k + 1) ^ ((m - 1) * N) * e cs m (k * (N + m)) :=
  growth_lower_pow (fun p hp => by have := hcs p hp; omega) (fun i => m - i) m
    (fun i => Nat.sub_le m i) (fun p hp => by have := hcs p hp; omega) hm k N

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

end ShuffleLimits
