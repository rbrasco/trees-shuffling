import ShuffleCorrelationFull

/-!
# The symmetric discrete row/column correlation for stars (Lean 4 core, no Mathlib)

Companion of `wip/round15/correlacion3/correlacion3.tex` (the symmetric discrete version
`Ω_{X×Q}(K) K^{nm} ≥ Ω_X(K)^m Ω_Q(K)^n` of `obs:correlacion2b`(iii) of
`latex/extensiones/extensiones_III_cadenas.tex`, proved there when `X` or `Q` is arborescent).
Imports `ShuffleCorrelationFull.lean` (`bsum`, `AD_box`, `mono`, `Om`, `prodRel`, …).

**Formalised** (`sorry`-free; `native_decide` only in `example`s):
* §1 **`riemann`** (lema:riemann3, in general, over `Rat`): if `j P(j+1) ≥ (j+r) P(j)` and
  `0 ≤ d_1 ≤ … ≤ d_B`, then `S_B^{r+1} ∑_j P(j) ≤ B^{r+1} ∑_j (P(j)/j^r) d_j S_j^r`; with the
  tangent-line inequality `tangent` and step (a) `riemann_a`.
* §2 `riemann_pow` (the case `P(j) = j^e`, in `Nat`), `bern` (Bernoulli), and
  **`apow_mono`** (eq:Mestrella3: `c(b) = (1^e + … + b^e)/b^{e+1}` is nonincreasing).
* §3 bounded lattices `L_β(Y)` (`inL`: order-preserving, `f i < β i`) of a naturally
  labelled poset `Y` (`rel i j → i < j`); `inL_snoc` (removing the maximal element `p`);
  **`harris_tau`** (lema:harris3 for the ideals used, from `AD_box`).
* §3 **`star_bound`** (lema:estrella3 for `P(j) = j^e`, i.e. teo:acotada3 for the star
  `Λ_e`, with arbitrary bounds `1 ≤ β_i ≤ K`):
  `|L_β|^{e+1} ∏_i (1^e + … + β_i^e) ≤ (∑_{g ∈ L_β} |L_{β, ≤ g}|^e) ∏_i β_i^{e+1}`.
* §4 **`simetrica_star`** (teo:simetrica3 for `Q = Λ_e`) and **`simetrica_C2`** (the case
  `m = 2`): `Ω_X(K)^2 (K(K+1))^n ≤ #{g ≤ h in L_K(X)} (2K^2)^n`.
  `starL rel n K (fun _ => K) e = |Hom(Λ_e, L_K(X))| = Ω_{X×Λ_e}(K)` is checked against
  `Om (prodRel …)` in `example`s.

**Not formalised:** lema:estrella3 with general weights `Π`, lema:PM3, the recursion over
the class of arborescent posets (teo:acotada3 and teo:simetrica3 in general), and the
identification `|Hom(Q, L_K(X))| = Ω_{X×Q}(K)` in general.
-/

set_option linter.deprecated false
/-! ## 1. lema:riemann3 (discrete Riemann sums), over `Rat` -/

/-- `qsum f n = f 0 + … + f (n-1)` in `Rat`. -/
def qsum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => qsum f n + f n

theorem natCast_nonneg' (n : Nat) : (0 : Rat) ≤ (n : Rat) := by exact_mod_cast Nat.zero_le n

theorem qsum_nonneg (f : Nat → Rat) : ∀ n, (∀ i, i < n → 0 ≤ f i) → 0 ≤ qsum f n
  | 0, _ => by simp [qsum]
  | n + 1, h => by
    simp only [qsum]
    have h1 := qsum_nonneg f n (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem qsum_le_mul (f : Nat → Rat) (D : Rat) : ∀ n, (∀ i, i < n → f i ≤ D) → qsum f n ≤ (n : Rat) * D
  | 0, _ => by simp [qsum]
  | n + 1, h => by
    simp only [qsum]
    have h1 := qsum_le_mul f D n (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    push_cast; grind

theorem sq_nonneg' (a : Rat) : 0 ≤ a * a := by
  rcases @Rat.le_total 0 a with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem mul_pow' (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, mul_pow' a b n]; grind

theorem one_pow' : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => by simp
  | n + 1 => by rw [Rat.pow_succ, one_pow' n]; grind

theorem chain_le (d : Nat → Rat) (n : Nat) (hd : ∀ i, i + 1 < n → d i ≤ d (i + 1)) :
    ∀ k i, i + k < n → d i ≤ d (i + k)
  | 0, i, _ => by simp
  | k + 1, i, h => by
    have h1 := chain_le d n hd k i (by omega)
    have h2 := hd (i + k) (by omega)
    rw [← Nat.add_assoc]; exact Rat.le_trans h1 h2

/-- The tangent-line inequality `x^r ((r+1) y - r x) ≤ y^(r+1)` for `x, y ≥ 0`. -/
theorem tangent (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ r : Nat, x ^ r * (((r : Rat) + 1) * y - (r : Rat) * x) ≤ y ^ (r + 1)
  | 0 => by simp; grind
  | r + 1 => by
    have ih := tangent x y hx hy r
    have H1 : x ^ r * (((r : Rat) + 1) * y - r * x) * y ≤ y ^ (r + 1) * y :=
      Rat.mul_le_mul_of_nonneg_right ih hy
    have hr : (0 : Rat) ≤ (r : Rat) + 1 := by have := natCast_nonneg' r; grind
    have hsq : (0 : Rat) ≤ (y - x) * (y - x) := sq_nonneg' (y - x)
    have H2 : 0 ≤ x ^ r * (((r : Rat) + 1) * ((y - x) * (y - x))) :=
      Rat.mul_nonneg (Rat.pow_nonneg hx) (Rat.mul_nonneg hr hsq)
    rw [Rat.pow_succ x r, Rat.pow_succ y (r + 1)]
    push_cast
    grind

/-- Step (a): `(r+1) (P_0 + … + P_{b-1}) ≤ b P_b`. -/
theorem riemann_a (r : Nat) (P : Nat → Rat) (B : Nat)
    (hP : ∀ i, i + 1 < B → ((i : Rat) + 1 + r) * P i ≤ ((i : Rat) + 1) * P (i + 1)) :
    ∀ b, b < B → ((r : Rat) + 1) * qsum P b ≤ (b : Rat) * P b
  | 0, _ => by simp [qsum]
  | b + 1, hb => by
    have ih := riemann_a r P B hP b (by omega)
    have h := hP b hb
    simp only [qsum]; push_cast
    grind

/-- **lema:riemann3** (index `i` stands for `j = i + 1`; `Pi i = Π(i+1)`,
`P(j) = Π(j) j^r`): if `j P(j+1) ≥ (j+r) P(j)` and `0 ≤ d_1 ≤ … ≤ d_B`, then
`S_B^{r+1} ∑_j P(j) ≤ B^{r+1} ∑_j Π(j) d_j S_j^r`. -/
theorem riemann (r : Nat) (Pi d : Nat → Rat) : ∀ B : Nat,
    (∀ i, i < B → 0 ≤ Pi i) →
    (∀ i, i + 1 < B → ((i : Rat) + 1 + r) * (Pi i * ((i : Rat) + 1) ^ r)
        ≤ ((i : Rat) + 1) * (Pi (i + 1) * ((i : Rat) + 2) ^ r)) →
    (∀ i, i < B → 0 ≤ d i) → (∀ i, i + 1 < B → d i ≤ d (i + 1)) →
    (qsum d B) ^ (r + 1) * qsum (fun i => Pi i * ((i : Rat) + 1) ^ r) B
      ≤ (B : Rat) ^ (r + 1) * qsum (fun i => Pi i * d i * (qsum d (i + 1)) ^ r) B
  | 0, _, _, _, _ => by simp [qsum]
  | B + 1, hPi, hP, hd0, hd => by
    have ih := riemann r Pi d B (fun i hi => hPi i (by omega)) (fun i hi => hP i (by omega))
      (fun i hi => hd0 i (by omega)) (fun i hi => hd i (by omega))
    have hPP : ∀ i, i + 1 < B + 1 → ((i : Rat) + 1 + r) * (Pi i * ((i : Rat) + 1) ^ r)
        ≤ ((i : Rat) + 1) * (Pi (i + 1) * (((i + 1 : Nat) : Rat) + 1) ^ r) := by
      intro i hi
      have e : (((i + 1 : Nat) : Rat) + 1) = (i : Rat) + 2 := by push_cast; grind
      rw [e]; exact hP i hi
    have ha := riemann_a r (fun i => Pi i * ((i : Rat) + 1) ^ r) (B + 1) hPP B (by omega)
    -- `S' ≤ B d_B`
    have hS' : qsum d B ≤ (B : Rat) * d B :=
      qsum_le_mul d (d B) B (fun i hi => by
        have := chain_le d (B + 1) hd (B - i) i (by omega)
        rwa [show i + (B - i) = B by omega] at this)
    -- abbreviations
    have e1 : qsum d (B + 1) = qsum d B + d B := rfl
    have e2 : qsum (fun i => Pi i * ((i : Rat) + 1) ^ r) (B + 1)
        = qsum (fun i => Pi i * ((i : Rat) + 1) ^ r) B + Pi B * ((B : Rat) + 1) ^ r := rfl
    have e3 : qsum (fun i => Pi i * d i * (qsum d (i + 1)) ^ r) (B + 1)
        = qsum (fun i => Pi i * d i * (qsum d (i + 1)) ^ r) B + Pi B * d B * (qsum d (B + 1)) ^ r := rfl
    rw [e2, e3, e1]
    generalize hS : qsum d B = S' at ih hS' ⊢
    generalize hA : qsum (fun i => Pi i * ((i : Rat) + 1) ^ r) B = A at ih ha ⊢
    generalize hU : qsum (fun i => Pi i * d i * (qsum d (i + 1)) ^ r) B = U at ih ⊢
    have hdB := hd0 B (by omega)
    have hPB := hPi B (by omega)
    have hB0 := natCast_nonneg' B
    have hS'0 : 0 ≤ S' := by rw [← hS]; exact qsum_nonneg d B (fun i hi => hd0 i (by omega))
    have hA0 : 0 ≤ A := by
      rw [← hA]; exact qsum_nonneg _ B (fun i hi => Rat.mul_nonneg (hPi i (by omega))
        (Rat.pow_nonneg (by have := natCast_nonneg' i; grind)))
    push_cast
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · -- `B = 0`: both sides are `Π_0 d_0^{r+1}`
      subst h0
      have h1 : S' = 0 := by rw [← hS]; rfl
      have h2 : A = 0 := by rw [← hA]; rfl
      have h3 : U = 0 := by rw [← hU]; rfl
      rw [h1, h2, h3]
      have e : ((0 : Nat) : Rat) + 1 = 1 := by simp; grind
      rw [e, one_pow', one_pow', Rat.pow_succ]; grind
    -- `B ≥ 1`
    have hBpos : (0 : Rat) < (B : Rat) := by exact_mod_cast hpos
    -- the tangent inequality at y = (B+1) S', x = B S
    have ht := tangent ((B : Rat) * (S' + d B)) (((B : Rat) + 1) * S')
      (Rat.mul_nonneg hB0 (by grind)) (Rat.mul_nonneg (by grind) hS'0) r
    rw [mul_pow', mul_pow', Rat.pow_succ ((B : Rat) + 1), Rat.pow_succ S'] at ht
    generalize hX : (B : Rat) ^ r = X at ht ⊢
    generalize hY : (S' + d B) ^ r = Y at ht ⊢
    generalize hZ : ((B : Rat) + 1) ^ r = Z at ht ⊢
    generalize hW : S' ^ r = W at ht ⊢
    have hX0 : 0 < X := by rw [← hX]; exact Rat.pow_pos hBpos
    have hY0 : 0 ≤ Y := by rw [← hY]; exact Rat.pow_nonneg (by grind)
    have hZ0 : 0 ≤ Z := by rw [← hZ]; exact Rat.pow_nonneg (by grind)
    rw [Rat.pow_succ, Rat.pow_succ, hY, hZ]
    rw [Rat.pow_succ, Rat.pow_succ, hW, hX] at ih
    rw [hZ] at ha
    have hZB : 0 ≤ Z * ((B : Rat) + 1) := Rat.mul_nonneg hZ0 (by grind)
    have ih' : Z * ((B : Rat) + 1) * (W * S' * A) ≤ Z * ((B : Rat) + 1) * (X * B * U) :=
      Rat.mul_le_mul_of_nonneg_left ih hZB
    have ht' := Rat.mul_le_mul_of_nonneg_left ht hA0
    have H : 0 ≤ X * Y * (((B : Rat) * (Pi B * Z) - ((r : Rat) + 1) * A) * ((B : Rat) * d B - S')) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hX0) hY0)
        (Rat.mul_nonneg (by grind) (by grind))
    have hXB : 0 < X * (B : Rat) := Rat.mul_pos hX0 hBpos
    apply Rat.le_of_mul_le_mul_left _ hXB
    grind

/-! ## 2. From `Rat` to `Nat`: lema:riemann3 for `P(j) = j^e` and the monotonicity (Mestrella3) -/

theorem cast_sumTo (f : Nat → Nat) : ∀ n, ((sumTo f n : Nat) : Rat) = qsum (fun i => (f i : Rat)) n
  | 0 => by simp [sumTo, qsum]
  | n + 1 => by simp only [sumTo, qsum]; push_cast; rw [cast_sumTo f n]

/-- Bernoulli: `a^e (a + e) ≤ (a+1)^e a`. -/
theorem bern (a : Nat) : ∀ e, a ^ e * (a + e) ≤ (a + 1) ^ e * a
  | 0 => by simp
  | e + 1 => by
    have ih := bern a e
    have h1 : (a + 1) * (a ^ e * (a + e)) ≤ (a + 1) * ((a + 1) ^ e * a) := Nat.mul_le_mul_left _ ih
    have h2 : a ^ e * (a * (a + e + 1)) ≤ a ^ e * ((a + 1) * (a + e)) :=
      Nat.mul_le_mul_left _ (by grind)
    rw [Nat.pow_succ, Nat.pow_succ]
    calc a ^ e * a * (a + (e + 1)) = a ^ e * (a * (a + e + 1)) := by grind
      _ ≤ a ^ e * ((a + 1) * (a + e)) := h2
      _ = (a + 1) * (a ^ e * (a + e)) := by grind
      _ ≤ (a + 1) * ((a + 1) ^ e * a) := h1
      _ = (a + 1) ^ e * (a + 1) * a := by grind

/-- `Apow e b = 1^e + 2^e + … + b^e`. -/
def Apow (e b : Nat) : Nat := sumTo (fun j => (j + 1) ^ e) b

/-- lema:riemann3 with `Π ≡ 1`, `P(j) = j^e`, in `Nat`: for `d_0 ≤ … ≤ d_{B-1}`,
`S_B^{e+1} (1^e + … + B^e) ≤ B^{e+1} ∑_t d_t S_{t+1}^e`, `S_k = d_0 + … + d_{k-1}`. -/
theorem riemann_pow (e : Nat) (d : Nat → Nat) (B : Nat) (hd : ∀ i, i + 1 < B → d i ≤ d (i + 1)) :
    (sumTo d B) ^ (e + 1) * Apow e B ≤ B ^ (e + 1) * sumTo (fun t => d t * (sumTo d (t + 1)) ^ e) B := by
  have h := riemann e (fun _ => 1) (fun i => (d i : Rat)) B (fun _ _ => by grind)
    (fun i hi => by
      have hb := bern (i + 1) e
      have hb' : (((i + 1) ^ e * (i + 1 + e) : Nat) : Rat) ≤ (((i + 1 + 1) ^ e * (i + 1) : Nat) : Rat) := by
        exact_mod_cast hb
      push_cast at hb'
      have e2 : ((i : Rat) + 1 + 1) = (i : Rat) + 2 := by grind
      rw [e2] at hb'
      grind)
    (fun i _ => natCast_nonneg' _) (fun i hi => by exact_mod_cast hd i hi)
  have c1 := cast_sumTo d B
  have c2 := cast_sumTo (fun j => (j + 1) ^ e) B
  have c3 := cast_sumTo (fun t => d t * (sumTo d (t + 1)) ^ e) B
  have c4 : ∀ t, ((d t * (sumTo d (t + 1)) ^ e : Nat) : Rat) = 1 * (d t : Rat) * (qsum (fun i => (d i : Rat)) (t + 1)) ^ e := by
    intro t; push_cast; rw [cast_sumTo d (t + 1)]; grind
  have c5 : ∀ j, (((j + 1) ^ e : Nat) : Rat) = 1 * ((j : Rat) + 1) ^ e := by intro j; push_cast; grind
  have q1 : qsum (fun t => ((d t * (sumTo d (t + 1)) ^ e : Nat) : Rat)) B
      = qsum (fun i => 1 * (d i : Rat) * (qsum (fun i => (d i : Rat)) (i + 1)) ^ e) B := by
    congr 1; funext t; exact c4 t
  have q2 : qsum (fun j => (((j + 1) ^ e : Nat) : Rat)) B = qsum (fun i => 1 * ((i : Rat) + 1) ^ e) B := by
    congr 1; funext j; exact c5 j
  rw [← c1, ← q2, ← c2, ← q1, ← c3] at h
  exact_mod_cast h

theorem sumTo_shift1 (f : Nat → Nat) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun i => f (i + 1)) n
  | 0 => by simp [sumTo]
  | n + 1 => by
    rw [sumTo, sumTo_shift1 f n, sumTo]; grind

/-- One step of (Mestrella3): `b^{e+1} A(b+1) ≤ (b+1)^{e+1} A(b)`. -/
theorem apow_step (e b : Nat) : b ^ (e + 1) * Apow e (b + 1) ≤ (b + 1) ^ (e + 1) * Apow e b := by
  let d : Nat → Nat := fun t => if t = 0 then 0 else 1
  have hS : ∀ t, sumTo d (t + 1) = t := by
    intro t; induction t with
    | zero => simp [sumTo, d]
    | succ t ih => rw [sumTo, ih]; simp [d]
  have h := riemann_pow e d (b + 1) (fun i _ => by simp only [d]; split <;> split <;> omega)
  rw [hS b] at h
  have hsum : sumTo (fun t => d t * (sumTo d (t + 1)) ^ e) (b + 1) = Apow e b := by
    rw [sumTo_shift1]
    simp only [d, hS]
    simp only [Apow]
    rw [sumTo_congr b (g := fun j => (j + 1) ^ e) (fun t _ => by simp)]
    simp
  rw [hsum] at h
  exact h

/-- (Mestrella3): `c(b) = A(b)/b^{e+1}` is nonincreasing:
`a^{e+1} A(b) ≤ b^{e+1} A(a)` for `1 ≤ a ≤ b`. -/
theorem apow_mono (e a : Nat) (ha : 1 ≤ a) : ∀ k, a ^ (e + 1) * Apow e (a + k) ≤ (a + k) ^ (e + 1) * Apow e a
  | 0 => by simp
  | k + 1 => by
    have ih := apow_mono e a ha k
    have st := apow_step e (a + k)
    have hpos : 0 < (a + k) ^ (e + 1) := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (a + k) ^ (e + 1) * (a ^ (e + 1) * Apow e (a + (k + 1)))
        = a ^ (e + 1) * ((a + k) ^ (e + 1) * Apow e (a + k + 1)) := by grind
      _ ≤ a ^ (e + 1) * ((a + k + 1) ^ (e + 1) * Apow e (a + k)) := Nat.mul_le_mul_left _ st
      _ = (a + k + 1) ^ (e + 1) * (a ^ (e + 1) * Apow e (a + k)) := by grind
      _ ≤ (a + k + 1) ^ (e + 1) * ((a + k) ^ (e + 1) * Apow e a) := Nat.mul_le_mul_left _ ih
      _ = (a + k) ^ (e + 1) * ((a + (k + 1)) ^ (e + 1) * Apow e a) := by grind

/-! ## 3. Bounded lattices `L_β(Y)`, Harris, and the star lemma (lema:estrella3 with `P(j) = j^e`) -/

section Star

variable (rel : Nat → Nat → Bool)

/-- `f ∈ L_β(Y)`: order-preserving on `Y = ({0,…,p-1}, rel)` with `f i < β i`
(values `0, …, β i - 1` stand for `1, …, β i`). -/
def inL (p : Nat) (β : Nat → Nat) (f : List Nat) : Prop :=
  mono rel p f ∧ ∀ i, i < p → nth f i < β i

instance instDecInL (p : Nat) (β : Nat → Nat) (f : List Nat) : Decidable (inL rel p β f) := by
  unfold inL; exact inferInstance

/-- `h ≤ g` coordinatewise on `{0, …, p-1}`. -/
def leL (p : Nat) (h g : List Nat) : Prop := ∀ i, i < p → nth h i ≤ nth g i

instance instDecLeL (p : Nat) (h g : List Nat) : Decidable (leL p h g) := by
  unfold leL; exact inferInstance

/-- `|L_β(Y)|`. -/
def cntL (p K : Nat) (β : Nat → Nat) : Nat := bsum K p (fun f => ind (inL rel p β f))

/-- `|L_β(Y)_{≤ g}|`. -/
def vL (p K : Nat) (β : Nat → Nat) (g : List Nat) : Nat :=
  bsum K p (fun h => ind (inL rel p β h ∧ leL p h g))

/-- `∑_{g ∈ L_β(Y)} |L_β(Y)_{≤ g}|^e`, i.e. `|Hom(Λ_e, L_β(Y))|`. -/
def starL (p K : Nat) (β : Nat → Nat) (e : Nat) : Nat :=
  bsum K p (fun g => ind (inL rel p β g) * vL rel p K β g ^ e)

/-- The bounds `τ_t` after fixing the value `t` of the maximal element `p`. -/
def tau (p : Nat) (β : Nat → Nat) (t : Nat) : Nat → Nat :=
  fun i => if rel i p = true then min (β i) (t + 1) else β i

/-- `∏_{i < m} f i` (last factor last). -/
def prodL (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prodL f m * f m

theorem prodL_pos (f : Nat → Nat) : ∀ m, (∀ i, i < m → 0 < f i) → 0 < prodL f m
  | 0, _ => Nat.one_pos
  | m + 1, h => Nat.mul_pos (prodL_pos f m (fun i hi => h i (by omega))) (h m (by omega))

/-- `∏ a_i ∏ b_i ≤ ∏ c_i ∏ d_i` from the termwise inequalities. -/
theorem prodL_cross (a b c d : Nat → Nat) : ∀ m, (∀ i, i < m → a i * b i ≤ c i * d i) →
    prodL a m * prodL b m ≤ prodL c m * prodL d m
  | 0, _ => by simp [prodL]
  | m + 1, h => by
    have ih := prodL_cross a b c d m (fun i hi => h i (by omega))
    have hm := h m (by omega)
    simp only [prodL]
    calc prodL a m * a m * (prodL b m * b m) = (prodL a m * prodL b m) * (a m * b m) := by grind
      _ ≤ (prodL c m * prodL d m) * (c m * d m) := Nat.mul_le_mul ih hm
      _ = prodL c m * c m * (prodL d m * d m) := by grind

theorem prodL_congr (f g : Nat → Nat) : ∀ m, (∀ i, i < m → f i = g i) → prodL f m = prodL g m
  | 0, _ => rfl
  | m + 1, h => by simp only [prodL]; rw [prodL_congr f g m (fun i hi => h i (by omega)), h m (by omega)]

theorem le_sumTo (f : Nat → Nat) : ∀ n a, a < n → f a ≤ sumTo f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, a, h => by
    simp only [sumTo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have := le_sumTo f n a h; omega
    · subst h; omega

theorem le_bsum (K : Nat) : ∀ p (F : List Nat → Nat) (v : List Nat), v.length = p → (∀ x ∈ v, x < K) →
    F v ≤ bsum K p F
  | 0, F, v, hv, _ => by
    have : v = [] := List.eq_nil_of_length_eq_zero hv
    subst this; exact Nat.le_refl _
  | p + 1, F, v, hv, hx => by
    match v, hv with
    | x :: v', hv =>
      simp only [bsum]
      have h1 := le_bsum K p (fun u => F (x :: u)) v' (by simpa using hv)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      have h2 := le_sumTo (fun t => bsum K p (fun u => F (t :: u))) K x (hx x (List.mem_cons_self))
      exact Nat.le_trans h1 h2

variable {rel}

theorem nth_rep0 : ∀ p i, nth (List.replicate p 0) i = 0
  | 0, i => by simp [nth]
  | p + 1, 0 => by simp [List.replicate, nth]
  | p + 1, i + 1 => by simp only [List.replicate, nth]; exact nth_rep0 p i

/-- The zero map lies in `L_β(Y)` when all bounds are `≥ 1`, so `|L_β(Y)| ≥ 1`. -/
theorem cntL_pos (p K : Nat) (β : Nat → Nat) (hβ : ∀ i, i < p → 1 ≤ β i) (hK : p = 0 ∨ 1 ≤ K) :
    1 ≤ cntL rel p K β := by
  have h := le_bsum K p (fun f => ind (inL rel p β f)) (List.replicate p 0) (by simp)
    (fun x hx => by
      rcases hK with h0 | hK
      · subst h0; simp at hx
      · rw [List.eq_of_mem_replicate hx]; omega)
  have hin : inL rel p β (List.replicate p 0) := by
    refine ⟨fun i _ j _ _ => by rw [nth_rep0, nth_rep0]; exact Nat.le_refl _, fun i hi => by rw [nth_rep0]; exact hβ i hi⟩
  rw [ind_pos hin] at h
  exact h

theorem nth_snoc_lt (u : List Nat) (t i : Nat) (hi : i < u.length) : nth (u ++ [t]) i = nth u i :=
  nth_append_lt u [t] i hi

theorem nth_snoc_len (u : List Nat) (t : Nat) : nth (u ++ [t]) u.length = t := by
  have := nth_append_len u [t] 0; simpa [nth] using this

/-- Splitting off the maximal element `p` (natural labelling: `rel i j → i < j`). -/
theorem inL_snoc (hnat : ∀ i j, rel i j = true → i < j) (p : Nat) (β : Nat → Nat) (u : List Nat)
    (hu : u.length = p) (t : Nat) :
    inL rel (p + 1) β (u ++ [t]) ↔ inL rel p (tau rel p β t) u ∧ t < β p := by
  have hlt : ∀ i, i < p → nth (u ++ [t]) i = nth u i := fun i hi => nth_snoc_lt u t i (by omega)
  have hp : nth (u ++ [t]) p = t := by rw [← hu]; exact nth_snoc_len u t
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨⟨fun i hi j hj hr => ?_, fun i hi => ?_⟩, ?_⟩
    · have := hm i (by omega) j (by omega) hr; rwa [hlt i hi, hlt j hj] at this
    · unfold tau; have hbi := hb i (by omega); rw [hlt i hi] at hbi
      split
      · rename_i hr
        have := hm i (by omega) p (by omega) hr; rw [hlt i hi, hp] at this; omega
      · exact hbi
    · have := hb p (by omega); rwa [hp] at this
  · rintro ⟨⟨hm, hb⟩, ht⟩
    refine ⟨fun i hi j hj hr => ?_, fun i hi => ?_⟩
    · have hij := hnat i j hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · rw [hlt i (by omega), hlt j hj']; exact hm i (by omega) j hj' hr
      · subst hj'
        rw [hlt i hij, hp]
        have := hb i hij; unfold tau at this; rw [if_pos hr] at this; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · rw [hlt i hi']; have := hb i hi'; unfold tau at this; split at this <;> omega
      · subst hi'; rw [hp]; exact ht

theorem leL_snoc (p : Nat) (h u : List Nat) (hh : h.length = p) (hu : u.length = p) (s t : Nat) :
    leL (p + 1) (h ++ [s]) (u ++ [t]) ↔ leL p h u ∧ s ≤ t := by
  have hlt : ∀ i, i < p → nth (h ++ [s]) i = nth h i := fun i hi => nth_snoc_lt h s i (by omega)
  have hlt' : ∀ i, i < p → nth (u ++ [t]) i = nth u i := fun i hi => nth_snoc_lt u t i (by omega)
  have hp : nth (h ++ [s]) p = s := by rw [← hh]; exact nth_snoc_len h s
  have hp' : nth (u ++ [t]) p = t := by rw [← hu]; exact nth_snoc_len u t
  constructor
  · intro H
    refine ⟨fun i hi => ?_, ?_⟩
    · have := H i (by omega); rwa [hlt i hi, hlt' i hi] at this
    · have := H p (by omega); rwa [hp, hp'] at this
  · rintro ⟨H, hst⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · rw [hlt i hi', hlt' i hi']; exact H i hi'
    · subst hi'; rw [hp, hp']; exact hst

theorem tau_le (p : Nat) (β : Nat → Nat) (t i : Nat) : tau rel p β t i ≤ β i := by
  unfold tau; split <;> omega

theorem tau_mono (p : Nat) (β : Nat → Nat) {s t : Nat} (hst : s ≤ t) (i : Nat) :
    tau rel p β s i ≤ tau rel p β t i := by
  unfold tau; split <;> omega

theorem tau_pos (p : Nat) (β : Nat → Nat) (t i : Nat) (h : 1 ≤ β i) : 1 ≤ tau rel p β t i := by
  unfold tau; split <;> omega

/-- `L_{τ_s} ⊆ L_{τ_t}` for `s ≤ t`. -/
theorem inL_tau_mono (p : Nat) (β : Nat → Nat) {s t : Nat} (hst : s ≤ t) (f : List Nat) :
    inL rel p (tau rel p β s) f → inL rel p (tau rel p β t) f := by
  rintro ⟨hm, hb⟩
  exact ⟨hm, fun i hi => Nat.lt_of_lt_of_le (hb i hi) (tau_mono p β hst i)⟩

/-- **Harris** (lema:harris3) for the ideals `L_{τ_s}` and `L_{τ_t} ∩ ↓u` of `L_{τ_t}`,
from `AD_box`: `|L_{τ_s}| · |L_{τ_t, ≤ u}| ≤ |L_{τ_t}| · |L_{τ_s, ≤ u}|`. -/
theorem harris_tau (p K : Nat) (β : Nat → Nat) {s t : Nat} (hst : s ≤ t) (u : List Nat) :
    cntL rel p K (tau rel p β s) * vL rel p K (tau rel p β t) u
      ≤ cntL rel p K (tau rel p β t) * vL rel p K (tau rel p β s) u := by
  unfold cntL vL
  apply AD_box K p
  intro a b ha hb
  by_cases h1 : inL rel p (tau rel p β s) a
  · by_cases h2 : inL rel p (tau rel p β t) b ∧ leL p b u
    · rw [ind_pos h1, ind_pos h2]
      have hl : a.length = b.length := by rw [ha, hb]
      have hmax : inL rel p (tau rel p β t) (List.zipWith max a b) := by
        refine ⟨mono_zip rel p max (by simp) (fun _ _ _ _ h h' => by omega) a b hl h1.1 h2.1.1,
          fun i hi => ?_⟩
        rw [nth_zipWith max (by simp) a b hl i]
        have := h1.2 i hi; have := h2.1.2 i hi; have := tau_mono p β (rel := rel) hst i; omega
      have hmin : inL rel p (tau rel p β s) (List.zipWith min a b) ∧ leL p (List.zipWith min a b) u := by
        refine ⟨⟨mono_zip rel p min (by simp) (fun _ _ _ _ h h' => by omega) a b hl h1.1 h2.1.1,
          fun i hi => ?_⟩, fun i hi => ?_⟩
        · rw [nth_zipWith min (by simp) a b hl i]; have := h1.2 i hi; omega
        · rw [nth_zipWith min (by simp) a b hl i]; have := h2.2 i hi; omega
      rw [ind_pos hmax, ind_pos hmin]; exact Nat.le_refl _
    · rw [ind_neg h2]; simp
  · rw [ind_neg h1]; simp

end Star

section StarMain

variable {rel : Nat → Nat → Bool}

/-- Splitting a sum over `L_β` by the value `t < β p` of the maximal element `p`. -/
theorem split_last (hnat : ∀ i j, rel i j = true → i < j) (p K : Nat) (β : Nat → Nat)
    (hβK : β p ≤ K) (G : List Nat → Nat) :
    bsum K (p + 1) (fun f => ind (inL rel (p + 1) β f) * G f)
      = sumTo (fun t => bsum K p (fun u => ind (inL rel p (tau rel p β t) u) * G (u ++ [t]))) (β p) := by
  rw [bsum_last, ← sumTo_restrict _ K hβK]
  apply sumTo_congr; intro t _
  by_cases htb : t < β p
  · rw [if_pos htb]
    apply bsum_congr; intro u hu _
    have := inL_snoc hnat p β u hu t
    by_cases h : inL rel p (tau rel p β t) u
    · rw [ind_pos (this.mpr ⟨h, htb⟩), ind_pos h]
    · rw [ind_neg (fun h' => h (this.mp h').1), ind_neg h]
  · rw [if_neg htb]
    refine Eq.trans ?_ (bsum_zero K p)
    apply bsum_congr; intro u hu _
    rw [ind_neg (fun h' => htb ((inL_snoc hnat p β u hu t).mp h').2)]; simp

/-- `|L_β(Y)_{≤ (u, t)}| = ∑_{s ≤ t} |L_{τ_s}(Y')_{≤ u}|`. -/
theorem vL_snoc (hnat : ∀ i j, rel i j = true → i < j) (p K : Nat) (β : Nat → Nat)
    (u : List Nat) (hu : u.length = p) (t : Nat) (ht : t < β p) (hβK : β p ≤ K) :
    vL rel (p + 1) K β (u ++ [t]) = sumTo (fun s => vL rel p K (tau rel p β s) u) (t + 1) := by
  unfold vL
  rw [bsum_last, ← sumTo_restrict _ K (show t + 1 ≤ K by omega)]
  apply sumTo_congr; intro s _
  by_cases hs : s < t + 1
  · rw [if_pos hs]
    apply bsum_congr; intro h hh _
    have e1 := inL_snoc hnat p β h hh s
    have e2 := leL_snoc p h u hh hu s t
    apply ind_iff
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(e1.mp h1).1, (e2.mp h2).1⟩
    · rintro ⟨h1, h2⟩; exact ⟨e1.mpr ⟨h1, by omega⟩, e2.mpr ⟨h2, by omega⟩⟩
  · rw [if_neg hs]
    refine Eq.trans ?_ (bsum_zero K p)
    apply bsum_congr; intro h hh _
    rw [ind_neg (fun h' => by have := ((leL_snoc p h u hh hu s t).mp h'.2).2; omega)]

theorem cntL_mono (p K : Nat) (β : Nat → Nat) {s t : Nat} (hst : s ≤ t) :
    cntL rel p K (tau rel p β s) ≤ cntL rel p K (tau rel p β t) := by
  unfold cntL; apply bsum_le; intro u _ _; exact ind_mono (inL_tau_mono p β hst u)

/-- The Harris step summed over `s ≤ t`. -/
theorem harris_sum (hnat : ∀ i j, rel i j = true → i < j) (p K : Nat) (β : Nat → Nat)
    (u : List Nat) (hu : u.length = p) (t : Nat) (ht : t < β p) (hβK : β p ≤ K) :
    sumTo (fun s => cntL rel p K (tau rel p β s)) (t + 1) * vL rel p K (tau rel p β t) u
      ≤ cntL rel p K (tau rel p β t) * vL rel (p + 1) K β (u ++ [t]) := by
  rw [vL_snoc hnat p K β u hu t ht hβK, sumTo_mul, Nat.mul_comm, sumTo_mul]
  apply sumTo_le; intro s hs
  have := harris_tau (rel := rel) p K β (show s ≤ t by omega) u
  exact Nat.le_trans this (Nat.le_of_eq (Nat.mul_comm _ _))

/-- **lema:estrella3 for the star `Λ_e`** (`P(j) = j^e`, `Π ≡ 1`): for every naturally
labelled poset `Y = ({0,…,p-1}, rel)` and bounds `1 ≤ β_i ≤ K`,
`|L_β|^{e+1} ∏_i (1^e + … + β_i^e) ≤ (∑_{g ∈ L_β} |L_{β, ≤ g}|^e) ∏_i β_i^{e+1}`. -/
theorem star_bound (hnat : ∀ i j, rel i j = true → i < j) (K e : Nat) : ∀ (p : Nat) (β : Nat → Nat),
    (∀ i, i < p → 1 ≤ β i) → (∀ i, i < p → β i ≤ K) →
    cntL rel p K β ^ (e + 1) * prodL (fun i => Apow e (β i)) p
      ≤ starL rel p K β e * prodL (fun i => β i ^ (e + 1)) p
  | 0, β, _, _ => by
    have h1 : inL rel 0 β [] := ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    have h2 : inL rel 0 β [] ∧ leL 0 [] [] := ⟨h1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [cntL, starL, vL, bsum, prodL]
    rw [ind_pos h1, ind_pos h2]; simp
  | p + 1, β, hβ1, hβK => by
    -- notation
    let d : Nat → Nat := fun t => cntL rel p K (tau rel p β t)
    let X : Nat → Nat := fun t =>
      bsum K p (fun u => ind (inL rel p (tau rel p β t) u) * vL rel (p + 1) K β (u ++ [t]) ^ e)
    let Aβ := prodL (fun i => Apow e (β i)) p
    let Bβ := prodL (fun i => β i ^ (e + 1)) p
    have hB1 := hβ1 p (by omega)
    have hBK := hβK p (by omega)
    have hcnt : cntL rel (p + 1) K β = sumTo d (β p) := by
      have := split_last hnat p K β hBK (fun _ => 1)
      simp only [Nat.mul_one] at this
      exact this
    have hstar : starL rel (p + 1) K β e = sumTo X (β p) := by
      exact split_last hnat p K β hBK (fun g => vL rel (p + 1) K β g ^ e)
    -- the inequality for each value `t` of the maximal element
    have step : ∀ t, t < β p → (sumTo d (t + 1)) ^ e * d t * Aβ ≤ X t * Bβ := by
      intro t ht
      have hτ1 : ∀ i, i < p → 1 ≤ tau rel p β t i := fun i hi => tau_pos p β t i (hβ1 i (by omega))
      have hτK : ∀ i, i < p → tau rel p β t i ≤ K := fun i hi =>
        Nat.le_trans (tau_le p β t i) (hβK i (by omega))
      have IH := star_bound hnat K e p (tau rel p β t) hτ1 hτK
      let At := prodL (fun i => Apow e (tau rel p β t i)) p
      let Bt := prodL (fun i => tau rel p β t i ^ (e + 1)) p
      have hmono : Aβ * Bt ≤ At * Bβ := by
        apply prodL_cross; intro i hi
        have ha := hτ1 i hi
        have hk := tau_le (rel := rel) p β t i
        have := apow_mono e (tau rel p β t i) ha (β i - tau rel p β t i)
        rw [show tau rel p β t i + (β i - tau rel p β t i) = β i by omega] at this
        calc Apow e (β i) * tau rel p β t i ^ (e + 1) = tau rel p β t i ^ (e + 1) * Apow e (β i) := Nat.mul_comm _ _
          _ ≤ β i ^ (e + 1) * Apow e (tau rel p β t i) := this
          _ = Apow e (tau rel p β t i) * β i ^ (e + 1) := Nat.mul_comm _ _
      have hD4 : (sumTo d (t + 1)) ^ e * starL rel p K (tau rel p β t) e ≤ d t ^ e * X t := by
        simp only [starL, X]
        rw [Nat.mul_comm, bsum_mul, Nat.mul_comm, bsum_mul]
        apply bsum_le; intro u hu _
        by_cases hin : inL rel p (tau rel p β t) u
        · rw [ind_pos hin]
          have hh := harris_sum hnat p K β u hu t ht hBK
          have hp := Nat.pow_le_pow_left hh e
          rw [Nat.mul_pow, Nat.mul_pow] at hp
          simp only [Nat.one_mul]
          calc vL rel p K (tau rel p β t) u ^ e * sumTo d (t + 1) ^ e
              = sumTo d (t + 1) ^ e * vL rel p K (tau rel p β t) u ^ e := Nat.mul_comm _ _
            _ ≤ d t ^ e * vL rel (p + 1) K β (u ++ [t]) ^ e := hp
            _ = vL rel (p + 1) K β (u ++ [t]) ^ e * d t ^ e := Nat.mul_comm _ _
        · rw [ind_neg hin]; simp
      have hd1 : 1 ≤ d t := cntL_pos p K (tau rel p β t) hτ1 (Or.inr (by omega))
      have hBt : 0 < Bt := prodL_pos _ p (fun i hi => Nat.pow_pos (hτ1 i hi))
      have hpos : 0 < d t ^ e * Bt := Nat.mul_pos (Nat.pow_pos (by omega)) hBt
      apply Nat.le_of_mul_le_mul_right _ hpos
      generalize sumTo d (t + 1) = S at hD4 ⊢
      generalize starL rel p K (tau rel p β t) e = Z at IH hD4
      change d t ^ (e + 1) * At ≤ Z * Bt at IH
      generalize d t = D at IH hD4 hd1 hpos ⊢
      generalize X t = Xt at hD4 ⊢
      calc S ^ e * D * Aβ * (D ^ e * Bt) = S ^ e * D ^ (e + 1) * (Aβ * Bt) := by rw [Nat.pow_succ]; grind
        _ ≤ S ^ e * D ^ (e + 1) * (At * Bβ) := Nat.mul_le_mul_left _ hmono
        _ = S ^ e * Bβ * (D ^ (e + 1) * At) := by grind
        _ ≤ S ^ e * Bβ * (Z * Bt) := Nat.mul_le_mul_left _ IH
        _ = Bt * Bβ * (S ^ e * Z) := by grind
        _ ≤ Bt * Bβ * (D ^ e * Xt) := Nat.mul_le_mul_left _ hD4
        _ = Xt * Bβ * (D ^ e * Bt) := by grind
    -- summing over `t`, and lema:riemann3
    have hsum : Aβ * sumTo (fun t => d t * (sumTo d (t + 1)) ^ e) (β p) ≤ starL rel (p + 1) K β e * Bβ := by
      rw [hstar, sumTo_mul, Nat.mul_comm, sumTo_mul]
      apply sumTo_le; intro t ht
      have := step t ht
      calc d t * sumTo d (t + 1) ^ e * Aβ = sumTo d (t + 1) ^ e * d t * Aβ := by grind
        _ ≤ X t * Bβ := this
    have hR := riemann_pow e d (β p) (fun i _ => cntL_mono p K β (by omega))
    show cntL rel (p + 1) K β ^ (e + 1) * (Aβ * Apow e (β p)) ≤ starL rel (p + 1) K β e * (Bβ * β p ^ (e + 1))
    rw [hcnt]
    calc sumTo d (β p) ^ (e + 1) * (Aβ * Apow e (β p))
        = Aβ * (sumTo d (β p) ^ (e + 1) * Apow e (β p)) := by grind
      _ ≤ Aβ * (β p ^ (e + 1) * sumTo (fun t => d t * sumTo d (t + 1) ^ e) (β p)) := Nat.mul_le_mul_left _ hR
      _ = β p ^ (e + 1) * (Aβ * sumTo (fun t => d t * sumTo d (t + 1) ^ e) (β p)) := by grind
      _ ≤ β p ^ (e + 1) * (starL rel (p + 1) K β e * Bβ) := Nat.mul_le_mul_left _ hsum
      _ = starL rel (p + 1) K β e * (Bβ * β p ^ (e + 1)) := by grind

end StarMain

/-! ## 4. teo:simetrica3 for the stars `Q = Λ_e` (and `Q = C_2`, `e = 1`) -/

theorem prodL_const (c : Nat) : ∀ m, prodL (fun _ => c) m = c ^ m
  | 0 => rfl
  | m + 1 => by simp only [prodL]; rw [prodL_const c m, Nat.pow_succ]

theorem cntL_full {rel : Nat → Nat → Bool} (n K : Nat) : cntL rel n K (fun _ => K) = Om rel n K := by
  unfold cntL Om
  apply bsum_congr; intro u hu hx
  apply ind_iff
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun i hi => hx _ (nth_mem u i (by omega))⟩

/-- **teo:simetrica3 for `Q = Λ_e`** (a top element over an antichain of `e` elements; `e = 1`
is the chain `C_2`, the case `m = 2`): for every naturally labelled poset `X` on
`{0, …, n-1}` and every `K`,
`Ω_X(K)^{e+1} · Ω_{Λ_e}(K)^n ≤ |Hom(Λ_e, L_K(X))| · K^{n(e+1)}`,
with `Ω_{Λ_e}(K) = 1^e + … + K^e = Apow e K` and
`|Hom(Λ_e, L_K(X))| = ∑_{g ∈ L_K(X)} |L_K(X)_{≤ g}|^e = starL` `(= Ω_{X × Λ_e}(K))`. -/
theorem simetrica_star (rel : Nat → Nat → Bool) (hnat : ∀ i j, rel i j = true → i < j)
    (n K e : Nat) (hK : 1 ≤ K) :
    Om rel n K ^ (e + 1) * Apow e K ^ n ≤ starL rel n K (fun _ => K) e * (K ^ (e + 1)) ^ n := by
  have h := star_bound hnat K e n (fun _ => K) (fun _ _ => hK) (fun _ _ => Nat.le_refl _)
  rw [prodL_const, prodL_const, cntL_full] at h
  exact h

/-- The case `m = 2` (`Q = C_2`): the proportion of comparable pairs in `L_K(X)` is at
least `((K+1)/(2K))^n`. -/
theorem simetrica_C2 (rel : Nat → Nat → Bool) (hnat : ∀ i j, rel i j = true → i < j)
    (n K : Nat) (hK : 1 ≤ K) :
    Om rel n K ^ 2 * (K * (K + 1)) ^ n ≤ starL rel n K (fun _ => K) 1 * (2 * K ^ 2) ^ n := by
  have h := simetrica_star rel hnat n K 1 hK
  have hA : ∀ b, 2 * Apow 1 b = b * (b + 1) := by
    intro b; induction b with
    | zero => rfl
    | succ b ih => simp only [Apow, sumTo] at ih ⊢; grind
  have e1 : (K * (K + 1)) ^ n = 2 ^ n * Apow 1 K ^ n := by rw [← hA K, Nat.mul_pow]
  have e2 : (2 * K ^ 2) ^ n = 2 ^ n * (K ^ (1 + 1)) ^ n := by rw [Nat.mul_pow]
  rw [e1, e2]
  calc Om rel n K ^ 2 * (2 ^ n * Apow 1 K ^ n) = 2 ^ n * (Om rel n K ^ (1 + 1) * Apow 1 K ^ n) := by grind
    _ ≤ 2 ^ n * (starL rel n K (fun _ => K) 1 * (K ^ (1 + 1)) ^ n) := Nat.mul_le_mul_left _ h
    _ = starL rel n K (fun _ => K) 1 * (2 ^ n * (K ^ (1 + 1)) ^ n) := by grind

/-! ### Sanity checks (`native_decide` only in `example`s): `starL = Ω_{X × Λ_e}` -/

/-- The chain `0 < 1`, the star `Λ_2` (`0, 1 < 2`) and the `N` poset (`0 < 2 > 1 < 3`, `0 < 3`). -/
def c3C2 (i j : Nat) : Bool := i == 0 && j == 1
def c3L2 (i j : Nat) : Bool := (i == 0 || i == 1) && j == 2
def c3N (i j : Nat) : Bool := (i == 0 && (j == 2 || j == 3)) || (i == 1 && j == 3)

example : starL c3C2 2 3 (fun _ => 3) 1 = Om (prodRel 2 c3C2 c3C2) 4 3 := by native_decide
example : starL c3C2 2 4 (fun _ => 4) 2 = Om (prodRel 3 c3C2 c3L2) 6 4 := by native_decide
example : starL c3N 4 3 (fun _ => 3) 1 = Om (prodRel 2 c3N c3C2) 8 3 := by native_decide
example : starL c3N 4 2 (fun _ => 2) 2 = Om (prodRel 3 c3N c3L2) 12 2 := by native_decide

