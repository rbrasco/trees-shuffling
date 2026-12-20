/-!
# Growth of the number of maximal chains: `γ(S) = n_S^{n_S}` (Lean 4 core, no Mathlib)

Self-contained (no definitions are needed from the other files: we work in
the word model below).

## The word model

Let `Q` be a finite poset on `m` elements `0, …, m-1`, given by a list `cs` of
pairs `(a, b)` (typically its cover relations).  A *state* is a function
`x : Nat → Nat` (`x i` = how many times the letter `i` has been used; only
`i < m` matter), and it is *valid* (`ok cs x`) when `x b ≤ x a` for every
`(a, b) ∈ cs`.  `paths cs m f x d` is the number of ways of going from `x` to
`d` in `f` steps, each step adding `1` to one coordinate `i < m` with
`x i < d i`, through valid states; `e cs m n = paths cs m (m*n) 0 (n,…,n)`.

For a tree `S` with `m = n_S` vertices and `cs` the pairs `(parent, child)`,
`e cs m n` is the paper's `e(S, L_n)`: a linear extension of
`V(S) × [n]^op` (Lean orientation of `linExtCount S (L (n-1))`; the paper's
`V(S)^op × [n]` has the same number) is the word of its first coordinates, and
the prefixes of a linear extension are exactly the valid states (paper,
Prop. `prop:cadenasgen`(iv) and Thm. `teo:caminos`).  This identification is
proved in `ShuffleChains2.lean` (`linExtCount_L_word`, with `cs = chainCs S`, all
ancestor-descendant pairs, and `linExtCount_L_growth`); here it is checked on examples at the end (`native_decide`, against
the values of the paper `e(St_2,L_n) = 2, 16, 192`, `e(L_2,L_n)` = Catalan,
`e(St_3,L_3) = 24444`, and `91` for the four-vertex tree root–leaf,
root–vertex–leaf; there `cs` lists the pairs `(parent, child)`; the pairs
`(child, parent)`, the paper's orientation, give the same counts, by reversing
the words).

## Proved here

* `paths_concat` (concatenation): `paths f x y * paths g y d ≤ paths (f+g) x d`;
* `paths_box`: if every state of the box `[x, d]` is valid, the count equals the
  unconstrained one, and `free_closed`: the unconstrained count times
  `∏ (d i - x i)!` is `f!` (multinomial coefficient);
* `e_upper : e cs m n ≤ m ^ (m*n)` and `e_upper_multinomial :
  e cs m n * (n!)^m ≤ (m*n)!`;
* `e_superadd : e cs m a * e cs m b ≤ e cs m (a+b)`;
* **`growth_lower`**: if `h : Nat → Nat` satisfies `h i ≤ D` and `h b < h a`
  for `(a,b) ∈ cs` (cs on `0..m-1`), then for all `k, N`,
  `multi m k ^ N ≤ e cs m (k * (N + D))`, where `multi m k` is the number of
  words with `k` occurrences of each of `m` letters (`multi_closed :
  multi m k * (k!)^m = (m*k)!`) — the staircase construction of the paper;
* `pow_le_multi : m^(m*k) ≤ (m*k+1)^(m-1) * multi m k` (via the binomial
  theorem `binomial` and the maximal term `term_le_max`);
* **`growth_lower_pow`**: `m^(m*k*N) ≤ (m*k+1)^((m-1)*N) * e cs m (k*(N+D))`,
  and `growth_natural` for naturally labelled posets (`a < b` for all
  `(a, b) ∈ cs`; every finite poset, in particular every `V(S)`, has one),
  with `D = m`.

## Paper-only

The identification above; Fekete's lemma (existence of
`γ = lim e(S,L_n)^{1/n}`, from `e_superadd`); and taking `k`-th roots and limits:
`growth_lower_pow` gives `γ ≥ m^m (m k + 1)^{-(m-1)/k}` for every `k`, and
`e_upper` gives `γ ≤ m^m`, so `γ = m^m = n_S^{n_S}`.  The inequality
`e(S,T) ≥ e(S,C)^{n_T} e(T,C)^{n_S}` (paper, Thm. `teo:cadenasprod` of
`borradores/growth.tex`) is not formalised.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in `example`s.
-/

namespace ShuffleGrowth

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

/-! ## G. Examples (word model against the values of the paper) -/

/-- `St_2`: root `0`, leaves `1, 2`; `e(St_2, L_n) = 2, 16, 192` (Kreweras). -/
example : (List.range 3).map (fun n => e [(0, 1), (0, 2)] 3 (n + 1)) = [2, 16, 192] := by
  native_decide

/-- `L_2` against `L_n`: Catalan numbers. -/
example : (List.range 5).map (fun n => e [(0, 1)] 2 (n + 1)) = [1, 2, 5, 14, 42] := by
  native_decide

/-- `St_3` against `L_3`: `24444` (paper, after Cor. `cor:kreweras`). -/
example : e [(0, 1), (0, 2), (0, 3)] 4 3 = 24444 := by native_decide

/-- The four-vertex tree root–leaf, root–(vertex–leaf): `e(S, L_2) = 91`. -/
example : e [(0, 1), (0, 2), (2, 3)] 4 2 = 91 := by native_decide

example : multi 3 2 = 90 ∧ multi 2 3 = 20 := by native_decide

end ShuffleGrowth
