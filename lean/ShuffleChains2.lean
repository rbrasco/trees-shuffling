/-!
# Maximal chains of the shuffle lattice: general properties (Lean 4 core, no Mathlib)

Self-contained (no imports). Two blocks are **copied literally** from other
files of this directory:

* sections A–F of `ShuffleGrowth.lean` (namespace `ShuffleGrowth`: the word
  model `paths`, `e cs m n`, `multi`, and `growth_lower`, `growth_lower_pow`,
  `growth_natural`, with everything they use); its examples are not copied;
* from `ShuffleChains.lean` (trees, `sumList`, vertices as root paths,
  `Admissible`, `C`, `L`, `St`, cells, `remaining`, `admissibleB`,
  `linExtFrom`, `linExtCount`, `admissible_nil`, `fact`, `linExtFrom_unique`,
  `vertices_C`, `withIdx_rep`, `vertices_St`, `sumRange` and its first lemmas)
  and `ShuffleSemantics.lean` (`prodList`, `size`, `size_lt_of_mem`, the
  `withIdx` lemmas, `nodup_map_of_inj`, `root_mem_vertices`,
  `sumList_map_mul_*`, `sumList_map_add`, `sumList_map_zero`,
  `length_vertices`, `nodup_map_on`, `withIdx_nodup`, `vertices_nodup`,
  `sumList_perm`, `nodup_filter`, `pairs_nodup`, `cells_nodup`,
  `length_filter_ne`, `remaining_cons`, `sumList_map_perm`), namespace
  `ShuffleSemantics`.

Everything after the heading "New material" is new.

`linExtCount S T` is the paper's `e(S,T)` (`maxChainCount_eq_linExtCount` in
`ShuffleSemantics.lean`); it counts the linear extensions of
`V(S) × V(T)^op = P_{S,T}^op`. **Indexing**: `L k` has `k + 1` vertices, so the
paper's `L_n` is `L (n - 1)`; `St a` has `a + 1` vertices, as in the paper;
`n_S` is `(vertices S).length` (`= S.size` by `length_vertices`).

New material:
* A. an abstract count `ext r xs` of the linear extensions of a list `xs`
  under a Boolean precedence `r`, with: invariance under permutation
  (`ext_perm`) and injective relabelling (`ext_map`); **duality**
  `ext_flip : ext r xs = ext (flip r) xs` (no repetitions); concatenation
  `ext_append_ge`; the row-by-row bound `ext_fiber_ge`; positivity
  `ext_pos`; the bound `ext_le_pow`; disjoint unions `ext_append_indep`
  (`e(X ⊔ Y) |X|! |Y|! = (|X|+|Y|)! e(X) e(Y)`); bottom removal `ext_cons_bot`.
* B. `linExtCount_eq_ext : linExtCount S T = ext Qr (cells S T)`.
* **`linExtCount_comm : linExtCount S T = linExtCount T S`** (prop. (i)).
* **`hook_formula : linExtCount S C * hookProd S = fact (vertices S).length`**
  and `hook_formula_div` (prop. (ii)).
* **`linExtCount_ge_rows : linExtCount T C * linExtCount S C ^ (vertices T).length
  ≤ linExtCount S T`** and `linExtCount_ge_cols` (prop. (iii)).
* **`linExtCount_L_supermul : linExtCount S (L m) * linExtCount S (L n) ≤
  linExtCount S (L (m + n + 1))`**, and the bounds before the limit
  `linExtCount_L_lower : e(S,C)^(k+1) ≤ e(S, L k)`,
  `linExtCount_L_upper : e(S, L k) ≤ n_S^(n_S (k+1))` (prop. (iv)).
* **`linExtCount_St_L : linExtCount (St a) (L m) = excCount a (m + 1)`** and
  `linExtCount_L_St` (theorem `teo:caminos`), where `excCount a n =
  walkCount a ((a+1) n) 0` counts the walks in `ℕ^a` from the origin to the
  origin of length `(a+1) n` with steps `e_1, …, e_a, -(e_1+⋯+e_a)`.
* I. **`linExtCount_L_word : linExtCount S (L k) = ShuffleGrowth.e (chainCs S)
  (vertices S).length (k + 1)`**: the word model of `ShuffleGrowth.lean`
  computes `e(S, L_{k+1})`, with `chainCs S` the pairs `(a, b)` of positions
  in `vertices S`, `a ≠ b`, `V[a]` a prefix (ancestor) of `V[b]`. Hence
  **`linExtCount_L_growth`**: for `k, N ≥ 1`, `m = n_S` and `D = D_S`
  (`depthMax S`, the maximal depth),
  `m^(m k N) ≤ (m k + 1)^((m-1) N) · linExtCount S (L (k (N + D) - 1))`
  (the lower bound behind `γ(S) = n_S^{n_S}` for genuine maximal chains);
  `linExtCount_L_upper_multinomial : e(S, L_n) (n!)^{n_S} ≤ (n_S n)!`.

Paper-only: Fekete's lemma, roots and limits (existence and value of `γ(S)`);
the stronger bound `e(S,T) ≥ e(S,C)^{n_T} e(T,C)^{n_S}`.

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
end ShuffleGrowth
namespace ShuffleSemantics

inductive Tree where
  | node : List Tree → Tree

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs


theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- The vertices of a tree, as paths of child indices from the root. -/
def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)


abbrev Shuffle := List (Vertex × Vertex)

/-- `A ⊆ VS × VT`, down-closed in the first coordinate, up-closed in the second. -/
structure AdmissibleF (VS VT : List Vertex) (A : Shuffle) : Prop where
  sub  : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT
  down : ∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A
  up   : ∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A

/-- The admissible subsets of `V(S) × V(T)`: the "shuffles" of the lattice theorem. -/
def Admissible (S T : Tree) (A : Shuffle) : Prop :=
  AdmissibleF (vertices S) (vertices T) A


/-- The corolla / single vertex. -/
def C : Tree := node []

/-- The linear tree with `n+1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

/-- The star: a root with `m` vertices above it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

abbrev Cell := Vertex × Vertex

def pairs : List Vertex → List Vertex → List Cell
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => (s, t)) ++ pairs ss ts

theorem mem_pairs {ss ts : List Vertex} {p : Cell} :
    p ∈ pairs ss ts ↔ p.1 ∈ ss ∧ p.2 ∈ ts := by
  induction ss with
  | nil => simp [pairs]
  | cons s ss ih =>
    simp only [pairs, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
      · exact Or.inr ⟨h1, h2⟩

/-- All cells `V(S) × V(T)`: the top element of the lattice. -/
def cells (S T : Tree) : List Cell := pairs (vertices S) (vertices T)

theorem mem_cells {S T : Tree} {p : Cell} :
    p ∈ cells S T ↔ p.1 ∈ vertices S ∧ p.2 ∈ vertices T := mem_pairs


/-- The cells not yet in `A`. -/
def remaining (S T : Tree) (A : List Cell) : List Cell :=
  (cells S T).filter fun c => decide (c ∉ A)

theorem length_filter_mono {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (xs.filter f).length ≤ (xs.filter g).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := length_filter_mono f g h xs
    by_cases hf : f x = true
    · have hg := h x hf
      simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
    · by_cases hg : g x = true
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem length_filter_lt {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (∃ x ∈ xs, g x = true ∧ f x = false) →
      (xs.filter f).length < (xs.filter g).length
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: xs, ⟨y, hy, hgy, hfy⟩ => by
    rcases List.mem_cons.mp hy with hyx | hy
    · rw [hyx] at hgy hfy
      have hf : ¬ f x = true := by simp [hfy]
      simp only [List.filter_cons, hf, hgy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := length_filter_mono f g h xs; omega
    · have ih := length_filter_lt f g h xs ⟨y, hy, hgy, hfy⟩
      by_cases hf : f x = true
      · have hg := h x hf
        simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
      · by_cases hg : g x = true
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem remaining_lt {S T : Tree} {A : List Cell} {p : Cell} (hp : p ∈ cells S T) (hpA : p ∉ A) :
    (remaining S T (p :: A)).length < (remaining S T A).length :=
  length_filter_lt _ _
    (fun c hc => by
      simp only [decide_eq_true_iff] at hc ⊢
      exact fun h => hc (List.mem_cons_of_mem _ h))
    (cells S T) ⟨p, hp, by simp [hpA], by simp⟩
/-! ### Computable counts -/

/-- Decidable admissibility. -/
def admissibleB (VS VT : List Vertex) (A : Shuffle) : Bool :=
  A.all (fun p => decide (p.1 ∈ VS ∧ p.2 ∈ VT)) &&
  A.all (fun p => VS.all fun s' => decide (s' <+: p.1 → (s', p.2) ∈ A)) &&
  A.all (fun p => VT.all fun t' => decide (p.2 <+: t' → (p.1, t') ∈ A))

theorem admissibleB_iff {VS VT : List Vertex} {A : Shuffle} :
    admissibleB VS VT A = true ↔ AdmissibleF VS VT A := by
  simp only [admissibleB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Number of linear extensions extending the admissible set `A` of already
placed cells, by adding one admissible cell at a time (= number of maximal
chains from `A` to ⊤, by `covers_iff`). -/
def linExtFrom (S T : Tree) (A : List Cell) : Nat :=
  if remaining S T A = [] then 1 else
  sumList (((remaining S T A).filter fun p => admissibleB (vertices S) (vertices T) (p :: A)).attach.map
    fun x => linExtFrom S T (x.1 :: A))
termination_by (remaining S T A).length
decreasing_by
  have hp' := List.mem_filter.mp x.2
  have hpr := List.mem_filter.mp hp'.1
  exact remaining_lt hpr.1 (by simpa using hpr.2)

/-- The number of linear extensions of `V(S) × V(T)^op` = maximal chains of
the shuffle lattice. -/
def linExtCount (S T : Tree) : Nat := linExtFrom S T []

theorem admissible_nil (S T : Tree) : Admissible S T [] where
  sub := fun _ hp => absurd hp List.not_mem_nil
  down := fun _ hp => absurd hp List.not_mem_nil
  up := fun _ hp => absurd hp List.not_mem_nil


def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

def size : Tree → Nat
  | node cs => 1 + sumList (cs.map size)

theorem le_sumList_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ sumList l
  | _ :: _, List.Mem.head _ => by simp [sumList]
  | _ :: _, List.Mem.tail _ h => by
    have := le_sumList_of_mem h
    simp [sumList]; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [size]; omega


theorem head_of_mem_withIdx : ∀ {i : Nat} {Vs : List (List Vertex)} {v : Vertex},
    v ∈ withIdx i Vs → ∃ k w, v = k :: w ∧ i ≤ k
  | i, V :: Vs, v, h => by
    simp only [withIdx, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, _, rfl⟩ | h
    · exact ⟨i, w, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx h
      exact ⟨k, w, rfl, by omega⟩

theorem ne_nil_of_mem_withIdx {i : Nat} {Vs : List (List Vertex)} {v : Vertex}
    (h : v ∈ withIdx i Vs) : v ≠ [] := by
  obtain ⟨k, w, rfl, _⟩ := head_of_mem_withIdx h
  simp

/-- `i :: s` is a vertex of the forest `V :: Vs` (indexed from `i`) iff `s ∈ V`. -/
theorem cons_mem_withIdx {i : Nat} {V : List Vertex} {Vs : List (List Vertex)} {s : Vertex} :
    i :: s ∈ withIdx i (V :: Vs) ↔ s ∈ V := by
  simp only [withIdx, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · cases he; exact hw
    · obtain ⟨k, w, he, hk⟩ := head_of_mem_withIdx h
      cases he; omega
  · intro h; exact Or.inl ⟨s, h, rfl⟩

/-- Vertices of two different child subtrees are never comparable. -/
theorem sep_withIdx {i : Nat} {V : List Vertex} {Vs : List (List Vertex)} :
    ∀ s ∈ V.map (i :: ·), ∀ s' ∈ withIdx (i + 1) Vs, ¬ s' <+: s ∧ ¬ s <+: s' := by
  intro s hs s' hs'
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hs'
  constructor <;> intro h <;> rw [List.cons_prefix_cons] at h <;> omega


theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne] at h
  exact h.imp fun hab he => hab (hf _ _ he)

theorem root_mem_vertices (T : Tree) : [] ∈ vertices T := by
  cases T with
  | node cs => rw [vertices.eq_1]; exact List.mem_cons_self


theorem sumList_map_mul_right (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => f x * k) = sumList (l.map f) * k
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_right f k xs, Nat.add_mul]

theorem sumList_map_mul_left (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_left f k xs, Nat.mul_add]


theorem sumList_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_add f g l]; omega

theorem sumList_map_zero {α : Type} (f : α → Nat) (h : ∀ x, f x = 0) :
    ∀ l : List α, sumList (l.map f) = 0
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, h x, sumList_map_zero f h l]


theorem length_withIdx : ∀ (i : Nat) (Vs : List (List Vertex)),
    (withIdx i Vs).length = sumList (Vs.map List.length)
  | _, [] => rfl
  | i, V :: Vs => by
    simp only [withIdx, List.length_append, List.length_map, List.map_cons, sumList,
      length_withIdx (i + 1) Vs]

/-- `|V(T)| = T.size`. -/
theorem length_vertices : ∀ T : Tree, (vertices T).length = T.size
  | node cs => by
    rw [vertices, List.length_cons, length_withIdx, List.map_map, size, Nat.add_comm]
    congr 2
    apply List.map_congr_left
    intro c hc
    exact length_vertices c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc


theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, hl => by
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    refine ⟨fun hm => ?_, nodup_map_on f l
      (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hl⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he
    rw [this] at hb; exact ha hb

theorem withIdx_nodup : ∀ (i : Nat) (Vs : List (List Vertex)), (∀ V ∈ Vs, V.Nodup) →
    (withIdx i Vs).Nodup
  | _, [], _ => List.nodup_nil
  | i, V :: Vs, h => by
    rw [withIdx, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (h V List.mem_cons_self),
      withIdx_nodup (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW)), ?_⟩
    intro a ha b hb hab
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hb
    cases hab; omega

/-- Vertices are listed without repetition. -/
theorem vertices_nodup : ∀ T : Tree, (vertices T).Nodup
  | node cs => by
    rw [vertices, List.nodup_cons]
    refine ⟨fun h => ne_nil_of_mem_withIdx h rfl, withIdx_nodup 0 _ ?_⟩
    intro V hV
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    exact vertices_nodup c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc


theorem sumList_perm {l l' : List Nat} (h : l.Perm l') : sumList l = sumList l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2


theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem pairs_nodup : ∀ (ss ts : List Vertex), ss.Nodup → ts.Nodup → (pairs ss ts).Nodup
  | [], _, _, _ => List.nodup_nil
  | s :: ss, ts, hs, ht => by
    obtain ⟨hs1, hs2⟩ := List.nodup_cons.mp hs
    rw [pairs, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => by cases e; rfl) ht, pairs_nodup ss ts hs2 ht, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_pairs.mp hb).1
    rw [← hab] at this; exact hs1 this

theorem cells_nodup (S T : Tree) : (cells S T).Nodup :=
  pairs_nodup _ _ (vertices_nodup S) (vertices_nodup T)

theorem length_filter_ne {α : Type} [DecidableEq α] (p : α) :
    ∀ l : List α, l.Nodup → p ∈ l → (l.filter fun c => decide (c ≠ p)).length + 1 = l.length
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, hnd, hp => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with e | e
    · subst e
      have : l.filter (fun c => decide (c ≠ p)) = l :=
        List.filter_eq_self.mpr fun c hc => by
          simp only [decide_eq_true_eq]; intro e; subst e; exact ha hc
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, this, List.length_cons]
    · have hne : a ≠ p := fun e => ha (e ▸ ‹p ∈ l›)
      have := length_filter_ne p l hl e
      simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.length_cons]
      simp only [ne_eq] at this
      omega

theorem remaining_cons (S T : Tree) (A : List Cell) (p : Cell) :
    remaining S T (p :: A) = (remaining S T A).filter fun c => decide (c ≠ p) := by
  unfold remaining
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  simp only [List.mem_cons, not_or, Bool.decide_and, ne_eq]


theorem sumList_map_perm {α : Type} (g : α → Nat) {l l' : List α} (h : l.Perm l') :
    sumList (l.map g) = sumList (l'.map g) :=
  sumList_perm (h.map g)


def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-! ## B. Uniqueness for the recursion of `linExtFrom` -/

/-- Any function `F` satisfying the defining recursion of `linExtFrom` on a class
of states `P` closed under the admissible steps agrees with `linExtFrom` there. -/
theorem linExtFrom_unique (S T : Tree) (P : List Cell → Prop) (F : List Cell → Nat)
    (hstep : ∀ A p, P A → p ∈ remaining S T A →
      admissibleB (vertices S) (vertices T) (p :: A) = true → P (p :: A))
    (hrec : ∀ A, P A → F A = if remaining S T A = [] then 1 else
      sumList (((remaining S T A).filter fun p => admissibleB (vertices S) (vertices T) (p :: A)).map
        fun p => F (p :: A))) :
    ∀ A, P A → linExtFrom S T A = F A := by
  intro A hA
  induction h : (remaining S T A).length using Nat.strongRecOn generalizing A with
  | _ n ih =>
    rw [linExtFrom, hrec A hA]
    split
    · rfl
    · congr 1
      rw [← List.attach_map_val (f := fun p => F (p :: A))]
      apply List.map_congr_left
      intro x _
      have hx := List.mem_filter.mp x.2
      have hr := List.mem_filter.mp hx.1
      have hlt := remaining_lt (S := S) (T := T) (A := A) hr.1 (by simpa using hr.2)
      exact ih _ (h ▸ hlt) (x.1 :: A) (hstep A x.1 hA hx.1 hx.2) rfl


theorem vertices_C : vertices (node []) = [[]] := by rw [vertices]; rfl

theorem withIdx_rep : ∀ (i a : Nat),
    withIdx i ((List.replicate a (node [])).map vertices) = (List.range' i a).map fun j => [j]
  | _, 0 => rfl
  | i, a + 1 => by
    rw [List.replicate_succ, List.map_cons, withIdx, withIdx_rep (i + 1) a, List.range'_succ,
      vertices_C]
    rfl

theorem vertices_St (a : Nat) : vertices (St a) = [] :: (List.range a).map fun i => [i] := by
  rw [St, vertices, withIdx_rep 0 a, List.range_eq_range']



/-- `Σ_{i<n} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumList_map_range (f : Nat → Nat) : ∀ n, sumList ((List.range n).map f) = sumRange f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumList_append, sumList_map_range f n]
    simp [sumList, sumRange]

theorem sumRange_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by simp only [sumRange, sumRange_add f g n]; omega


/-! # New material -/

/-! ## A. Linear extensions of a finite relation, abstractly

`ext r xs` counts the orderings of the list `xs` in which `y` comes before `x`
whenever `r y x` (for `y ≠ x`), by choosing a minimal first element. -/

section Abstract
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem ite_pos' {c : Prop} [Decidable c] {a b : Nat} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {c : Prop} [Decidable c] {a b : Nat} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem sumList_filter_ite (p : α → Bool) (g : α → Nat) :
    ∀ l : List α, sumList ((l.filter p).map g) = sumList (l.map fun x => if p x then g x else 0)
  | [] => rfl
  | x :: l => by
    by_cases h : p x = true
    · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, sumList, sumList_filter_ite p g l]
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.map_cons, sumList,
        sumList_filter_ite p g l, Nat.zero_add]

theorem sumList_map_congr {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumList (l.map f) = sumList (l.map g) := by
  rw [List.map_congr_left h]

theorem sumList_map_le {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    sumList (l.map f) ≤ sumList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, sumList]
    have := h x List.mem_cons_self
    have := sumList_map_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

theorem sumList_swap {β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList (l1.map fun x => sumList (l2.map fun y => f x y)) =
      sumList (l2.map fun y => sumList (l1.map fun x => f x y)) := by
  induction l1 with
  | nil => simp only [List.map_nil, sumList]; exact (sumList_map_zero _ (fun _ => rfl) l2).symm
  | cons x l1 ih =>
    simp only [List.map_cons, sumList, ih]
    exact (sumList_map_add (fun y => f x y) (fun y => sumList (l1.map fun x => f x y)) l2).symm

theorem sumList_map_zero_on {f : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x = 0) →
    sumList (l.map f) = 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, sumList, h x List.mem_cons_self,
      sumList_map_zero_on (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem ite_sumList (c : Bool) (l : List α) (g : α → Nat) :
    (if c = true then sumList (l.map g) else 0) = sumList (l.map fun y => if c = true then g y else 0) := by
  by_cases h : c = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (sumList_map_zero _ (fun _ => rfl) l).symm

/-- `x` is minimal in `xs` for the precedence relation `r` (`r y x`: `y` before `x`). -/
def isMinB (r : α → α → Bool) (xs : List α) (x : α) : Bool :=
  xs.all fun y => decide (y = x) || !(r y x)

theorem isMinB_iff {r : α → α → Bool} {xs : List α} {x : α} :
    isMinB r xs x = true ↔ ∀ y ∈ xs, y ≠ x → r y x = false := by
  simp only [isMinB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro h y hy hne; exact (h y hy).resolve_left hne
  · intro h y hy; by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr (h y hy e)

/-- Remove `x` (all its copies) from `xs`. -/
def del (x : α) (xs : List α) : List α := xs.filter fun y => decide (y ≠ x)

theorem mem_del {x y : α} {xs : List α} : y ∈ del x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp [del, List.mem_filter]

theorem del_comm (x y : α) (xs : List α) : del x (del y xs) = del y (del x xs) := by
  simp only [del, List.filter_filter]
  apply List.filter_congr
  intro z _; simp only [Bool.and_comm]

theorem length_del_lt {x : α} {xs : List α} (h : x ∈ xs) : (del x xs).length < xs.length := by
  have := length_filter_lt (fun y => decide (y ≠ x)) (fun _ => true) (fun _ _ => rfl) xs
    ⟨x, h, rfl, by simp⟩
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at this

theorem length_del {x : α} {xs : List α} (hnd : xs.Nodup) (h : x ∈ xs) :
    (del x xs).length + 1 = xs.length := length_filter_ne x xs hnd h

theorem del_nodup (x : α) {xs : List α} (h : xs.Nodup) : (del x xs).Nodup := nodup_filter _ h

/-- The number of linear extensions of `xs` for the precedence `r`. -/
def ext (r : α → α → Bool) (xs : List α) : Nat :=
  if xs = [] then 1 else
  sumList ((xs.filter (isMinB r xs)).attach.map fun x => ext r (del x.1 xs))
termination_by xs.length
decreasing_by exact length_del_lt (List.mem_filter.mp x.2).1

theorem ext_eq (r : α → α → Bool) (xs : List α) :
    ext r xs = if xs = [] then 1 else
      sumList ((xs.filter (isMinB r xs)).map fun x => ext r (del x xs)) := by
  rw [ext]
  split
  · rfl
  · congr 1
    exact List.attach_map_val (f := fun x => ext r (del x xs))

theorem ext_nil (r : α → α → Bool) : ext r [] = 1 := by rw [ext_eq]; rfl

theorem ext_sum (r : α → α → Bool) {xs : List α} (h : xs ≠ []) :
    ext r xs = sumList (xs.map fun x => if isMinB r xs x then ext r (del x xs) else 0) := by
  rw [ext_eq, ite_neg' h, sumList_filter_ite]

theorem ext_singleton (r : α → α → Bool) (a : α) : ext r [a] = 1 := by
  rw [ext_sum r (List.cons_ne_nil a [])]
  have h1 : isMinB r [a] a = true := isMinB_iff.mpr fun y hy hne => absurd (List.mem_singleton.mp hy) hne
  have h2 : del a [a] = [] := by simp [del]
  simp [h1, h2, ext_nil, sumList]

theorem ext_congr_rel {r r' : α → α → Bool} (h : ∀ a b, r a b = r' a b) (xs : List α) :
    ext r xs = ext r' xs := by
  have : r = r' := funext fun a => funext fun b => h a b
  subst this; rfl

/-- `ext` only depends on the list up to permutation. -/
theorem ext_perm (r : α → α → Bool) : ∀ (n : Nat) (xs ys : List α), xs.length = n → xs.Perm ys →
    ext r xs = ext r ys := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs ys hn hp
  have hmin : isMinB r xs = isMinB r ys := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [isMinB_iff]
    exact ⟨fun h y hy => h y (hp.mem_iff.mpr hy), fun h y hy => h y (hp.mem_iff.mp hy)⟩
  rw [ext_eq, ext_eq]
  by_cases hx : xs = []
  · subst hx; have := List.Perm.nil_eq hp; subst this; rfl
  · have hy : ys ≠ [] := fun e => hx (List.Perm.eq_nil (e ▸ hp))
    rw [ite_neg' hx, ite_neg' hy, hmin]
    rw [sumList_map_congr (g := fun x => ext r (del x ys)) (fun x hxm => ?_)]
    · exact sumList_map_perm _ (hp.filter _)
    · have hxm' := (List.mem_filter.mp hxm).1
      exact ih _ (hn ▸ length_del_lt hxm') _ _ rfl (hp.filter _)

/-- `ext` is invariant under relabelling by an injective map. -/
theorem ext_map {β : Type} [DecidableEq β] (r : β → β → Bool) (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) : ∀ (n : Nat) (xs : List α), xs.length = n →
    ext r (xs.map f) = ext (fun a b => r (f a) (f b)) xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn
  have hmin : ∀ x, isMinB r (xs.map f) (f x) = isMinB (fun a b => r (f a) (f b)) xs x := by
    intro x
    simp only [isMinB, List.all_map]
    congr 1; funext y
    simp only [Function.comp]
    by_cases e : y = x
    · subst e; simp
    · have : f y ≠ f x := fun h => e (hf _ _ h)
      simp [e, this]
  have hdel : ∀ x, del (f x) (xs.map f) = (del x xs).map f := by
    intro x
    simp only [del, List.filter_map]
    congr 1
    apply List.filter_congr
    intro y _
    simp only [Function.comp, ne_eq, decide_not]
    by_cases e : y = x
    · subst e; simp
    · have : f y ≠ f x := fun h => e (hf _ _ h)
      simp [e, this]
  rw [ext_eq, ext_eq]
  by_cases hx : xs = []
  · subst hx; rfl
  · have hx' : xs.map f ≠ [] := by simpa using hx
    rw [ite_neg' hx, ite_neg' hx', List.filter_map, List.map_map]
    have : (isMinB r (xs.map f) ∘ f) = isMinB (fun a b => r (f a) (f b)) xs := funext hmin
    rw [this]
    apply sumList_map_congr
    intro x hxm
    simp only [Function.comp, hdel]
    exact ih _ (hn ▸ length_del_lt (List.mem_filter.mp hxm).1) _ rfl

theorem sumList_del (x : α) (l : List α) (h : α → Nat) :
    sumList ((del x l).map h) = sumList (l.map fun y => if decide (y ≠ x) = true then h y else 0) :=
  sumList_filter_ite _ h l

theorem ite3 (c d m : Bool) (e : Nat) :
    (if c = true then (if d = true then (if m = true then e else 0) else 0) else 0) =
      if (c && (m && d)) = true then e else 0 := by
  cases c <;> cases d <;> cases m <;> rfl

theorem min_swap (r : α → α → Bool) {xs : List α} {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) :
    (isMinB r xs x && (isMinB (fun a b => r b a) (del x xs) y && decide (y ≠ x))) =
      (isMinB (fun a b => r b a) xs y && (isMinB r (del y xs) x && decide (x ≠ y))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, isMinB_iff, mem_del]
  constructor
  · rintro ⟨h1, h2, hne⟩
    refine ⟨fun z hz hzy => ?_, fun z ⟨hz, _⟩ hzx => h1 z hz hzx, fun e => hne e.symm⟩
    by_cases e : z = x
    · subst e; exact h1 y hy hne
    · exact h2 z ⟨hz, e⟩ hzy
  · rintro ⟨h1, h2, hne⟩
    refine ⟨fun z hz hzx => ?_, fun z ⟨hz, _⟩ hzy => h1 z hz hzy, fun e => hne e.symm⟩
    by_cases e : z = y
    · subst e; exact h1 x hx hne
    · exact h2 z ⟨hz, e⟩ hzx

/-- **Duality**: a finite relation and its opposite have the same number of
linear extensions (on a list without repetitions). -/
theorem ext_flip (r : α → α → Bool) : ∀ (n : Nat) (xs : List α), xs.length = n → xs.Nodup →
    ext r xs = ext (fun a b => r b a) xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn hnd
  by_cases hsmall : xs.length ≤ 1
  · match xs, hsmall with
    | [], _ => rw [ext_nil, ext_nil]
    | [a], _ => rw [ext_singleton, ext_singleton]
  have hne : xs ≠ [] := fun e => hsmall (by simp [e])
  have hdne : ∀ x ∈ xs, del x xs ≠ [] := by
    intro x hx e
    have := length_del hnd hx
    rw [e] at this; simp at this; omega
  have hlt : ∀ x ∈ xs, (del x xs).length < n := fun x hx => hn ▸ length_del_lt hx
  have hlt2 : ∀ x ∈ xs, ∀ y, (del y (del x xs)).length < n := fun x hx y =>
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (hlt x hx)
  have hL : ext r xs = sumList (xs.map fun x => sumList (xs.map fun y =>
      if (isMinB r xs x && (isMinB (fun a b => r b a) (del x xs) y && decide (y ≠ x))) = true then
        ext (fun a b => r b a) (del y (del x xs)) else 0)) := by
    rw [ext_sum r hne]
    apply sumList_map_congr
    intro x hx
    rw [ih _ (hlt x hx) _ rfl (del_nodup _ hnd), ext_sum _ (hdne x hx), sumList_del, ite_sumList]
    apply sumList_map_congr
    intro y _
    exact ite3 _ _ _ _
  have hR : ext (fun a b => r b a) xs = sumList (xs.map fun y => sumList (xs.map fun x =>
      if (isMinB (fun a b => r b a) xs y && (isMinB r (del y xs) x && decide (x ≠ y))) = true then
        ext (fun a b => r b a) (del y (del x xs)) else 0)) := by
    rw [ext_sum _ hne]
    apply sumList_map_congr
    intro y hy
    rw [← ih _ (hlt y hy) _ rfl (del_nodup _ hnd), ext_sum r (hdne y hy), sumList_del, ite_sumList]
    apply sumList_map_congr
    intro x hx
    rw [ite3, del_comm x y, ih _ (hlt2 x hx y) _ rfl (del_nodup _ (del_nodup _ hnd))]
  rw [hL, hR, sumList_swap]
  apply sumList_map_congr
  intro y hy
  apply sumList_map_congr
  intro x hx
  rw [min_swap r hx hy]

end Abstract

section Abstract2
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem ite_mul_right (c : Bool) (a b : Nat) :
    (if c = true then a else 0) * b = if c = true then a * b else 0 := by
  cases c <;> simp

theorem del_append_of_not_mem {x : α} {X Y : List α} (h : x ∉ Y) : del x (X ++ Y) = del x X ++ Y := by
  simp only [del, List.filter_append]
  congr 1
  exact List.filter_eq_self.mpr fun y hy => by simp; intro e; subst e; exact h hy

/-- **Concatenation**: if nothing in `Y` must precede anything in `X`, listing an
extension of `X` and then one of `Y` is an extension of `X ++ Y`. -/
theorem ext_append_ge (r : α → α → Bool) : ∀ (n : Nat) (X Y : List α), X.length = n →
    (∀ x ∈ X, x ∉ Y) → (∀ y ∈ Y, ∀ x ∈ X, r y x = false) → ext r X * ext r Y ≤ ext r (X ++ Y) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro X Y hn hdis hr
  by_cases hX : X = []
  · subst hX; simp [ext_nil]
  have hXY : X ++ Y ≠ [] := by simp [hX]
  rw [ext_sum r hX, ext_sum r hXY, List.map_append, sumList_append]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [← sumList_map_mul_right]
  apply sumList_map_le
  intro x hx
  rw [ite_mul_right]
  by_cases hm : isMinB r X x = true
  · have hm' : isMinB r (X ++ Y) x = true := by
      rw [isMinB_iff] at hm ⊢
      intro z hz hne
      rcases List.mem_append.mp hz with hz | hz
      · exact hm z hz hne
      · exact hr z hz x hx
    rw [ite_pos' hm, ite_pos' hm', del_append_of_not_mem (hdis x hx)]
    exact ih _ (hn ▸ length_del_lt hx) _ _ rfl (fun z hz => hdis z (mem_del.mp hz).1)
      (fun y hy z hz => hr y hy z (mem_del.mp hz).1)
  · simp [hm]

theorem sumList_le_of_nodup {β : Type} [DecidableEq β] (P : β → Bool) (b : β) (g : Nat) :
    ∀ ys : List β, ys.Nodup →
      sumList (ys.map fun y => if (P y && decide (b = y)) = true then g else 0) ≤ g
  | [], _ => Nat.zero_le _
  | y :: ys, hnd => by
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, sumList]
    by_cases e : b = y
    · subst e
      have : sumList (ys.map fun y => if (P y && decide (b = y)) = true then g else 0) = 0 :=
        sumList_map_zero_on fun z hz => by
          have : b ≠ z := fun e => hy (e ▸ hz)
          simp [this]
      rw [this]; split <;> omega
    · simp only [e, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact sumList_le_of_nodup P b g ys hys

/-- The fibre of `ρ` over `y`. -/
def fib {β : Type} [DecidableEq β] (ρ : α → β) (y : β) (xs : List α) : List α :=
  xs.filter fun a => decide (ρ a = y)

theorem perm_del_fib {β : Type} [DecidableEq β] (ρ : α → β) (y : β) (xs : List α) {a : α}
    (ha : ρ a = y) :
    (del a xs).Perm (del a (fib ρ y xs) ++ xs.filter fun z => decide (ρ z ≠ y)) := by
  have h := List.filter_append_perm (fun z => decide (ρ z = y)) (del a xs)
  have h1 : (del a xs).filter (fun z => decide (ρ z = y)) = del a (fib ρ y xs) := by
    simp only [del, fib, List.filter_filter]
    apply List.filter_congr; intro z _; simp only [Bool.and_comm]
  have h2 : (del a xs).filter (fun z => !decide (ρ z = y)) = xs.filter fun z => decide (ρ z ≠ y) := by
    simp only [del, List.filter_filter]
    apply List.filter_congr; intro z _
    by_cases e : ρ z = y
    · simp [e]
    · have : z ≠ a := fun h => e (h ▸ ha)
      simp [e, this]
  rw [h1, h2] at h
  exact h.symm

/-- **Row by row**: if `ρ` is monotone to a relation `rb` on `ys` and each
fibre has at least `c` extensions, then listing the fibres along an extension
of `ys`, each in one of its own extensions, gives `c ^ |ys| · ext rb ys`
distinct extensions. -/
theorem ext_fiber_ge {β : Type} [DecidableEq β] (r : α → α → Bool) (rb : β → β → Bool)
    (ρ : α → β) (c : Nat) (hcomp : ∀ a b, r a b = true → ρ a ≠ ρ b → rb (ρ a) (ρ b) = true) :
    ∀ (n : Nat) (ys : List β) (xs : List α), ys.length = n → ys.Nodup → (∀ a ∈ xs, ρ a ∈ ys) →
      (∀ y ∈ ys, fib ρ y xs ≠ [] ∧ c ≤ ext r (fib ρ y xs)) → c ^ n * ext rb ys ≤ ext r xs := by
  intro n
  induction n with
  | zero =>
    intro ys xs hn _ hxs _
    have hys : ys = [] := List.eq_nil_of_length_eq_zero hn
    subst hys
    have : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using hxs a ha
    subst this; simp [ext_nil]
  | succ n ih =>
    intro ys xs hn hnd hxs hfib
    have hys : ys ≠ [] := fun e => by simp [e] at hn
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ys hys
    have hxne : xs ≠ [] := by
      intro e; apply (hfib y0 hy0).1; simp [fib, e]
    -- one block
    have hblock : ∀ y ∈ ys, isMinB rb ys y = true →
        ext r (fib ρ y xs) * ext r (xs.filter fun z => decide (ρ z ≠ y)) ≤
          sumList ((fib ρ y xs).map fun a => if isMinB r xs a = true then ext r (del a xs) else 0) := by
      intro y hy hmin
      have hno : ∀ b ∈ xs.filter (fun z => decide (ρ z ≠ y)), ∀ a, ρ a = y → r b a = false := by
        intro b hb a hay
        cases h : r b a
        · rfl
        · have hb' := List.mem_filter.mp hb
          have hne : ρ b ≠ y := by simpa using hb'.2
          have h3 := hcomp b a h (by rw [hay]; exact hne)
          rw [hay] at h3
          have h4 := (isMinB_iff.mp hmin) (ρ b) (hxs b hb'.1) hne
          rw [h3] at h4; exact absurd h4 (by simp)
      rw [ext_sum r (hfib y hy).1, ← sumList_map_mul_right]
      apply sumList_map_le
      intro a ha
      have hay : ρ a = y := by simpa [fib] using (List.mem_filter.mp ha).2
      have hax : a ∈ xs := (List.mem_filter.mp ha).1
      rw [ite_mul_right]
      by_cases hm : isMinB r (fib ρ y xs) a = true
      · have hm' : isMinB r xs a = true := by
          rw [isMinB_iff] at hm ⊢
          intro z hz hne
          by_cases e : ρ z = y
          · exact hm z (List.mem_filter.mpr ⟨hz, by simpa using e⟩) hne
          · exact hno z (List.mem_filter.mpr ⟨hz, by simpa using e⟩) a hay
        rw [ite_pos' hm, ite_pos' hm', ext_perm r _ _ _ rfl (perm_del_fib ρ y xs hay)]
        refine ext_append_ge r _ _ _ rfl ?_ ?_
        · intro z hz hz'
          have h1 : ρ z = y := by
            have := (mem_del.mp hz).1; simpa [fib] using (List.mem_filter.mp this).2
          have h2 : ρ z ≠ y := by simpa using (List.mem_filter.mp hz').2
          exact h2 h1
        · intro b hb z hz
          have := (mem_del.mp hz).1
          exact hno b hb z (by simpa [fib] using (List.mem_filter.mp this).2)
      · simp [hm]
    -- sum over the minimal `y`
    have hsum : sumList (ys.map fun y => if isMinB rb ys y = true then
          ext r (fib ρ y xs) * ext r (xs.filter fun z => decide (ρ z ≠ y)) else 0) ≤ ext r xs := by
      refine Nat.le_trans (sumList_map_le (g := fun y => sumList (xs.map fun a =>
        if (isMinB rb ys y && decide (ρ a = y)) = true then
          (if isMinB r xs a = true then ext r (del a xs) else 0) else 0)) ?_) ?_
      · intro y hy
        by_cases hm : isMinB rb ys y = true
        · rw [ite_pos' hm]
          refine Nat.le_trans (hblock y hy hm) (Nat.le_of_eq ?_)
          unfold fib
          rw [sumList_filter_ite]
          apply sumList_map_congr; intro a _; simp [hm]
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.zero_le]
      · rw [sumList_swap, ext_sum r hxne]
        apply sumList_map_le
        intro a _
        exact sumList_le_of_nodup (isMinB rb ys) (ρ a) _ ys hnd
    refine Nat.le_trans ?_ hsum
    rw [ext_sum rb hys, ← sumList_map_mul_left]
    apply sumList_map_le
    intro y hy
    by_cases hm : isMinB rb ys y = true
    · rw [ite_pos' hm, ite_pos' hm, Nat.pow_succ, Nat.mul_comm (c ^ n) c, Nat.mul_assoc]
      apply Nat.mul_le_mul (hfib y hy).2
      have hlen : (del y ys).length = n := by have := length_del hnd hy; omega
      refine ih (del y ys) _ hlen (del_nodup _ hnd) ?_ ?_
      · intro a ha
        have ha' := List.mem_filter.mp ha
        exact mem_del.mpr ⟨hxs a ha'.1, by simpa using ha'.2⟩
      · intro y' hy'
        have hne : y' ≠ y := (mem_del.mp hy').2
        have : fib ρ y' (xs.filter fun z => decide (ρ z ≠ y)) = fib ρ y' xs := by
          simp only [fib, List.filter_filter]
          apply List.filter_congr; intro z _
          by_cases e : ρ z = y'
          · simp [e, hne]
          · simp [e]
        rw [this]; exact hfib y' (mem_del.mp hy').1
    · simp [hm]

end Abstract2

/-! ## B. `linExtCount` as an abstract count

`Qr c d` says that cell `c` must be added before cell `d`: `c ≤ d` in
`V(S) × V(T)^op` (Lean's admissible sets are its down-sets). -/

def Qr (c d : Cell) : Bool := decide (c.1 <+: d.1) && decide (d.2 <+: c.2)

theorem mem_remaining {S T : Tree} {A : List Cell} {c : Cell} :
    c ∈ remaining S T A ↔ c ∈ cells S T ∧ c ∉ A := by
  simp [remaining, List.mem_filter]

/-- Adding a remaining cell keeps admissibility iff it is minimal among the remaining cells. -/
theorem adm_cons_iff {S T : Tree} {A : List Cell} {p : Cell} (hA : Admissible S T A)
    (hp : p ∈ cells S T) :
    Admissible S T (p :: A) ↔ ∀ c ∈ remaining S T A, c ≠ p → Qr c p = false := by
  constructor
  · intro h c hc hne
    cases hq : Qr c p
    · rfl
    · exfalso
      simp only [Qr, Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hcc, hcA⟩ := mem_remaining.mp hc
      have hc' := mem_cells.mp hcc
      have h1 := h.down p List.mem_cons_self c.1 hc'.1 hq.1
      have h2 := h.up _ h1 c.2 hc'.2 hq.2
      rcases List.mem_cons.mp h2 with e | e
      · exact hne e
      · exact hcA e
  · intro h
    have hp' := mem_cells.mp hp
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with e | e
      · subst e; exact hp'
      · exact hA.sub q e
    · intro q hq s' hs' hpre
      rcases List.mem_cons.mp hq with e | e
      · subst e
        by_cases e1 : (s', q.2) = q
        · rw [e1]; exact List.mem_cons_self
        by_cases e2 : (s', q.2) ∈ A
        · exact List.mem_cons_of_mem _ e2
        exfalso
        have := h (s', q.2) (mem_remaining.mpr ⟨mem_cells.mpr ⟨hs', hp'.2⟩, e2⟩) e1
        simp [Qr, hpre] at this
      · exact List.mem_cons_of_mem _ (hA.down q e s' hs' hpre)
    · intro q hq t' ht' hpre
      rcases List.mem_cons.mp hq with e | e
      · subst e
        by_cases e1 : (q.1, t') = q
        · rw [e1]; exact List.mem_cons_self
        by_cases e2 : (q.1, t') ∈ A
        · exact List.mem_cons_of_mem _ e2
        exfalso
        have := h (q.1, t') (mem_remaining.mpr ⟨mem_cells.mpr ⟨hp'.1, ht'⟩, e2⟩) e1
        simp [Qr, hpre] at this
      · exact List.mem_cons_of_mem _ (hA.up q e t' ht' hpre)

theorem admissibleB_cons_eq {S T : Tree} {A : List Cell} {p : Cell} (hA : Admissible S T A)
    (hp : p ∈ cells S T) :
    admissibleB (vertices S) (vertices T) (p :: A) = isMinB Qr (remaining S T A) p := by
  apply Bool.eq_iff_iff.mpr
  rw [admissibleB_iff, isMinB_iff]
  exact adm_cons_iff hA hp

theorem linExtFrom_eq_ext (S T : Tree) (A : List Cell) (hA : Admissible S T A) :
    linExtFrom S T A = ext Qr (remaining S T A) := by
  refine linExtFrom_unique S T (Admissible S T) (fun A => ext Qr (remaining S T A)) ?_ ?_ A hA
  · intro A p _ _ h; exact admissibleB_iff.mp h
  · intro A hA
    rw [ext_eq]
    split
    · rfl
    · congr 1
      rw [List.filter_congr (q := isMinB Qr (remaining S T A)) (fun p hp =>
        admissibleB_cons_eq hA (mem_remaining.mp hp).1)]
      apply List.map_congr_left
      intro p _
      rw [remaining_cons]; rfl

/-- `e(S,T)` is the number of linear extensions of the cells under `Qr`. -/
theorem linExtCount_eq_ext (S T : Tree) : linExtCount S T = ext Qr (cells S T) := by
  rw [linExtCount, linExtFrom_eq_ext S T [] (admissible_nil S T)]
  congr 1
  exact List.filter_eq_self.mpr fun c _ => by simp

/-! ## C. Symmetry `e(S,T) = e(T,S)` -/

/-- **Prop. `prop:cadenasgen`(i)**: `e(S,T) = e(T,S)`. -/
theorem linExtCount_comm (S T : Tree) : linExtCount S T = linExtCount T S := by
  rw [linExtCount_eq_ext, linExtCount_eq_ext]
  have hperm : (cells T S).Perm ((cells S T).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup (cells_nodup T S)
      (nodup_map_of_inj (fun a b h => by simpa using h) (cells_nodup S T))).mpr
    intro c
    simp only [List.mem_map, mem_cells]
    constructor
    · intro h; exact ⟨c.swap, by simpa using h.symm, by simp⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨hd.2, hd.1⟩
  rw [ext_perm Qr _ _ _ rfl hperm,
    ext_map Qr Prod.swap (fun a b h => by simpa using h) _ _ rfl,
    ext_flip Qr _ _ rfl (cells_nodup S T)]
  apply ext_congr_rel
  intro a b
  simp only [Qr, Prod.fst_swap, Prod.snd_swap, Bool.and_comm]

/-! ## D. `e(S,C)` and the row-by-row lower bound -/

/-- The prefix order on vertices (`v ≤ v'` in `V(S)`: `v` is an ancestor of `v'`). -/
def pre (a b : Vertex) : Bool := decide (a <+: b)

theorem pairs_C (ss : List Vertex) : pairs ss [[]] = ss.map fun s => (s, []) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [pairs, ih]

/-- `e(S,C)` is the number of linear extensions of `V(S)`. -/
theorem linExtCount_C (S : Tree) : linExtCount S C = ext pre (vertices S) := by
  rw [linExtCount_eq_ext, cells, C, vertices_C, pairs_C,
    ext_map Qr (fun s => (s, ([] : Vertex))) (fun a b h => by simpa using h) _ _ rfl]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

theorem ext_fib_cells (S T : Tree) {t : Vertex} (ht : t ∈ vertices T) :
    ext Qr (fib Prod.snd t (cells S T)) = linExtCount S C := by
  have hperm : (fib Prod.snd t (cells S T)).Perm ((vertices S).map fun s => (s, t)) := by
    apply (List.perm_ext_iff_of_nodup (nodup_filter _ (cells_nodup S T))
      (nodup_map_of_inj (fun a b h => by simpa using h) (vertices_nodup S))).mpr
    intro c
    simp only [List.mem_filter, mem_cells, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨c.1, h1, by rw [← h3]⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨hs, ht⟩, rfl⟩
  rw [ext_perm Qr _ _ _ rfl hperm,
    ext_map Qr (fun s => (s, t)) (fun a b h => by simpa using h) _ _ rfl, linExtCount_C]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

/-- **Prop. `prop:cadenasgen`(iii)**, first inequality:
`e(S,T) ≥ e(T,C) · e(S,C)^{n_T}`. -/
theorem linExtCount_ge_rows (S T : Tree) :
    linExtCount T C * linExtCount S C ^ (vertices T).length ≤ linExtCount S T := by
  have h := ext_fiber_ge Qr (fun t t' => pre t' t) Prod.snd (linExtCount S C)
    (fun a b hab _ => by simp only [Qr, Bool.and_eq_true] at hab; simpa [pre] using hab.2)
    _ (vertices T) (cells S T) rfl (vertices_nodup T)
    (fun a ha => (mem_cells.mp ha).2)
    (fun t ht => ⟨fun e => by
        have : (([] : Vertex), t) ∈ fib Prod.snd t (cells S T) :=
          List.mem_filter.mpr ⟨mem_cells.mpr ⟨root_mem_vertices S, ht⟩, by simp⟩
        rw [e] at this; exact absurd this List.not_mem_nil,
      Nat.le_of_eq (ext_fib_cells S T ht).symm⟩)
  rw [← ext_flip pre _ _ rfl (vertices_nodup T), ← linExtCount_C, ← linExtCount_eq_ext] at h
  rw [Nat.mul_comm]; exact h

/-- **Prop. `prop:cadenasgen`(iii)**, second inequality:
`e(S,T) ≥ e(S,C) · e(T,C)^{n_S}`. -/
theorem linExtCount_ge_cols (S T : Tree) :
    linExtCount S C * linExtCount T C ^ (vertices S).length ≤ linExtCount S T := by
  rw [linExtCount_comm S T]; exact linExtCount_ge_rows T S

/-! ## E. Linear trees: supermultiplicativity and the bounds on `e(S, L_n)` -/

/-- All pairs, first coordinate outermost (the generic form of `pairs`). -/
def gp {β γ : Type} : List β → List γ → List (β × γ)
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => (s, t)) ++ gp ss ts

theorem mem_gp {β γ : Type} {ss : List β} {ts : List γ} {p : β × γ} :
    p ∈ gp ss ts ↔ p.1 ∈ ss ∧ p.2 ∈ ts := by
  induction ss with
  | nil => simp [gp]
  | cons s ss ih =>
    simp only [gp, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
      · exact Or.inr ⟨h1, h2⟩

theorem gp_nodup {β γ : Type} : ∀ (ss : List β) (ts : List γ), ss.Nodup → ts.Nodup → (gp ss ts).Nodup
  | [], _, _, _ => List.nodup_nil
  | s :: ss, ts, hs, ht => by
    obtain ⟨hs1, hs2⟩ := List.nodup_cons.mp hs
    rw [gp, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => by cases e; rfl) ht, gp_nodup ss ts hs2 ht, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_gp.mp hb).1
    rw [← hab] at this; exact hs1 this

theorem length_gp {β γ : Type} (ss : List β) (ts : List γ) :
    (gp ss ts).length = ss.length * ts.length := by
  induction ss with
  | nil => simp [gp]
  | cons s ss ih => simp [gp, ih, Nat.succ_mul, Nat.add_comm]

theorem pairs_map (ss : List Vertex) {γ : Type} (ts : List γ) (g : γ → Vertex) :
    pairs ss (ts.map g) = (gp ss ts).map fun p => (p.1, g p.2) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [pairs, gp, ih]

theorem vertices_L : ∀ k : Nat, vertices (L k) = (List.range (k + 1)).map fun j => List.replicate j 0
  | 0 => by rw [L, vertices_C]; rfl
  | k + 1 => by
    rw [L, vertices, List.map_cons, List.map_nil, withIdx, withIdx, List.append_nil,
      vertices_L k]
    conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.map_map]
    rfl

theorem replicate_prefix {a b : Nat} : List.replicate a 0 <+: List.replicate b 0 ↔ a ≤ b := by
  constructor
  · intro h; simpa using h.length_le
  · intro h
    refine ⟨List.replicate (b - a) 0, ?_⟩
    rw [List.replicate_append_replicate]; congr 1; omega

/-- The order of `V(S) × V(L_k)^op` on `(vertex, height)` pairs. -/
def R2 (c d : Vertex × Nat) : Bool := decide (c.1 <+: d.1) && decide (d.2 ≤ c.2)

theorem linExtCount_L_eq (S : Tree) (k : Nat) :
    linExtCount S (L k) = ext R2 (gp (vertices S) (List.range (k + 1))) := by
  rw [linExtCount_eq_ext, cells, vertices_L, pairs_map,
    ext_map Qr (fun p : Vertex × Nat => (p.1, List.replicate p.2 0)) (fun a b h => by
      simp only [Prod.mk.injEq] at h
      have h2 := congrArg List.length h.2
      simp only [List.length_replicate] at h2
      exact Prod.ext h.1 h2) _ _ rfl]
  apply ext_congr_rel
  intro a b
  simp only [Qr, R2, replicate_prefix]

/-- **Prop. `prop:cadenasgen`(iv)**, supermultiplicativity: the paper's
`e(S, L_{m+n}) ≥ e(S, L_m) e(S, L_n)`; in Lean `L k` has `k + 1` vertices, so
the paper's `L_m, L_n, L_{m+n}` are `L m, L n, L (m + n + 1)` here (`m, n ≥ 0`). -/
theorem linExtCount_L_supermul (S : Tree) (m n : Nat) :
    linExtCount S (L m) * linExtCount S (L n) ≤ linExtCount S (L (m + n + 1)) := by
  rw [linExtCount_L_eq, linExtCount_L_eq, linExtCount_L_eq]
  let sh : Vertex × Nat → Vertex × Nat := fun p => (p.1, p.2 + (n + 1))
  have hsh : ∀ a b, sh a = sh b → a = b := fun a b h => by
    simp only [sh, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  let X := (gp (vertices S) (List.range (m + 1))).map sh
  let Y := gp (vertices S) (List.range (n + 1))
  have hX : ext R2 X = ext R2 (gp (vertices S) (List.range (m + 1))) := by
    rw [ext_map R2 sh hsh _ _ rfl]
    apply ext_congr_rel
    intro a b
    simp only [R2, sh, Nat.add_le_add_iff_right]
  have hperm : (gp (vertices S) (List.range (m + n + 1 + 1))).Perm (X ++ Y) := by
    have hndX : X.Nodup := nodup_map_of_inj hsh (gp_nodup _ _ (vertices_nodup S) List.nodup_range)
    have hndY : Y.Nodup := gp_nodup _ _ (vertices_nodup S) List.nodup_range
    apply (List.perm_ext_iff_of_nodup (gp_nodup _ _ (vertices_nodup S) List.nodup_range) ?_).mpr
    · intro p
      simp only [X, Y, sh, List.mem_append, List.mem_map, mem_gp, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hp : p.2 < n + 1
        · exact Or.inr ⟨h1, hp⟩
        · exact Or.inl ⟨(p.1, p.2 - (n + 1)), ⟨h1, by simp; omega⟩, by
            apply Prod.ext <;> simp; omega⟩
      · rintro (⟨q, ⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by simp; omega⟩
        · exact ⟨h1, by omega⟩
    · rw [List.nodup_append]
      refine ⟨hndX, hndY, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      have := (mem_gp.mp hb).2
      simp [sh, List.mem_range] at this; omega
  rw [ext_perm R2 _ _ _ rfl hperm, ← hX]
  refine ext_append_ge R2 _ X Y rfl ?_ ?_
  · intro a ha hb
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_gp.mp hb).2
    simp [sh, List.mem_range] at this; omega
  · intro y hy x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    have := (mem_gp.mp hy).2
    simp only [List.mem_range] at this
    simp only [R2, sh, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

section Abstract3
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem exists_min_measure (μ : α → Nat) : ∀ xs : List α, xs ≠ [] → ∃ a ∈ xs, ∀ b ∈ xs, μ a ≤ μ b
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun b hb => by rw [List.mem_singleton.mp hb]; exact Nat.le_refl _⟩
  | x :: y :: t, _ => by
    obtain ⟨a, ha, hmin⟩ := exists_min_measure μ (y :: t) (List.cons_ne_nil _ _)
    by_cases hx : μ x ≤ μ a
    · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with e | e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans hx (hmin b e)
    · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with e | e
      · rw [e]; omega
      · exact hmin b e

theorem le_sumList_map {f : α → Nat} {l : List α} {a : α} (ha : a ∈ l) : f a ≤ sumList (l.map f) :=
  le_sumList_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- A relation compatible with a strictly increasing measure has an extension. -/
theorem ext_pos (r : α → α → Bool) (μ : α → Nat) : ∀ (n : Nat) (xs : List α), xs.length = n →
    (∀ a ∈ xs, ∀ b ∈ xs, r a b = true → a ≠ b → μ a < μ b) → 1 ≤ ext r xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn hμ
  by_cases hx : xs = []
  · subst hx; rw [ext_nil]; exact Nat.le_refl _
  obtain ⟨a, ha, hmin⟩ := exists_min_measure μ xs hx
  have hma : isMinB r xs a = true := by
    rw [isMinB_iff]
    intro b hb hne
    cases h : r b a
    · rfl
    · have := hμ b hb a ha h hne; have := hmin b hb; omega
  rw [ext_sum r hx]
  refine Nat.le_trans ?_ (le_sumList_map (f := fun x => if isMinB r xs x = true then ext r (del x xs) else 0) ha)
  rw [ite_pos' hma]
  exact ih _ (hn ▸ length_del_lt ha) _ rfl
    (fun a' ha' b hb => hμ a' (mem_del.mp ha').1 b (mem_del.mp hb).1)

theorem sumList_map_const (c : Nat) : ∀ l : List α, sumList (l.map fun _ => c) = l.length * c
  | [] => by simp [sumList]
  | x :: l => by simp [sumList, sumList_map_const c l, Nat.succ_mul, Nat.add_comm]

/-- If elements with the same key are always comparable, at each step at most
one element per key is minimal, so `ext r xs ≤ |K|^{|xs|}`. -/
theorem ext_le_pow {γ : Type} (r : α → α → Bool) (key : α → γ) (K : List γ) :
    ∀ (n : Nat) (xs : List α), xs.length = n → xs.Nodup → (∀ a ∈ xs, key a ∈ K) →
      (∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a ≠ b → r a b = true ∨ r b a = true) →
      ext r xs ≤ K.length ^ n := by
  intro n
  induction n with
  | zero =>
    intro xs hn _ _ _
    rw [List.eq_nil_of_length_eq_zero hn, ext_nil]; exact Nat.le_refl _
  | succ n ih =>
    intro xs hn hnd hK hcmp
    have hx : xs ≠ [] := fun e => by simp [e] at hn
    rw [ext_eq, ite_neg' hx]
    have hmins : (xs.filter (isMinB r xs)).length ≤ K.length := by
      have hnd' : ((xs.filter (isMinB r xs)).map key).Nodup := by
        apply nodup_map_on
        · intro a ha b hb hab
          by_cases e : a = b
          · exact e
          exfalso
          have ha' := List.mem_filter.mp ha
          have hb' := List.mem_filter.mp hb
          rcases hcmp a ha'.1 b hb'.1 hab e with h | h
          · have := (isMinB_iff.mp hb'.2) a ha'.1 e; rw [h] at this; exact absurd this (by simp)
          · have := (isMinB_iff.mp ha'.2) b hb'.1 (Ne.symm e); rw [h] at this
            exact absurd this (by simp)
        · exact nodup_filter _ hnd
      have := hnd'.length_le_of_subset (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact hK a (List.mem_filter.mp ha).1)
      simpa using this
    calc sumList ((xs.filter (isMinB r xs)).map fun x => ext r (del x xs))
        ≤ sumList ((xs.filter (isMinB r xs)).map fun _ => K.length ^ n) := by
          apply sumList_map_le
          intro a ha
          have ha' := (List.mem_filter.mp ha).1
          exact ih _ (by have := length_del hnd ha'; omega) (del_nodup _ hnd)
            (fun b hb => hK b (mem_del.mp hb).1)
            (fun b hb c hc => hcmp b (mem_del.mp hb).1 c (mem_del.mp hc).1)
      _ = (xs.filter (isMinB r xs)).length * K.length ^ n := sumList_map_const _ _
      _ ≤ K.length * K.length ^ n := Nat.mul_le_mul_right _ hmins
      _ = K.length ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

end Abstract3

theorem linExtCount_C_pos (T : Tree) : 1 ≤ linExtCount T C := by
  rw [linExtCount_C]
  refine ext_pos pre List.length _ _ rfl ?_
  intro a _ b _ h hne
  have h' : a <+: b := by simpa [pre] using h
  have := h'.length_le
  rcases Nat.lt_or_eq_of_le this with h1 | h1
  · exact h1
  · exact absurd (h'.eq_of_length h1) hne

theorem length_vertices_L (k : Nat) : (vertices (L k)).length = k + 1 := by
  simp [vertices_L]

/-- The lower bound in **Prop. `prop:cadenasgen`(iv)** before the limit:
`e(S,C)^n ≤ e(S, L_n)` (paper's `L_n` = Lean `L (n-1)`; here `n = k + 1`). -/
theorem linExtCount_L_lower (S : Tree) (k : Nat) :
    linExtCount S C ^ (k + 1) ≤ linExtCount S (L k) := by
  have h := linExtCount_ge_rows S (L k)
  rw [length_vertices_L] at h
  have h1 := linExtCount_C_pos (L k)
  calc linExtCount S C ^ (k + 1) ≤ linExtCount (L k) C * linExtCount S C ^ (k + 1) :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ _ := h

/-- The upper bound in **Prop. `prop:cadenasgen`(iv)** before the limit:
`e(S, L_n) ≤ n_S^{n_S n}` (paper's `L_n` = Lean `L (n-1)`; here `n = k + 1`). -/
theorem linExtCount_L_upper (S : Tree) (k : Nat) :
    linExtCount S (L k) ≤ (vertices S).length ^ ((vertices S).length * (k + 1)) := by
  rw [linExtCount_L_eq]
  refine ext_le_pow R2 Prod.fst (vertices S) _ _ (by rw [length_gp, List.length_range])
    (gp_nodup _ _ (vertices_nodup S) List.nodup_range) (fun a ha => (mem_gp.mp ha).1) ?_
  intro a _ b _ hab _
  simp only [R2, hab, List.prefix_refl, decide_true, Bool.true_and, decide_eq_true_eq]
  omega

/-! ## G. Knuth's hook formula for `e(S, C)` -/

section Abstract4
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem del_append_left {y : α} {X Y : List α} (h : y ∉ X) : del y (X ++ Y) = X ++ del y Y := by
  simp only [del, List.filter_append]
  congr 1
  exact List.filter_eq_self.mpr fun x hx => by simp; intro e; subst e; exact h hx

/-- **Disjoint union**: if no relation links `X` and `Y`, the extensions of
`X ++ Y` are the shuffles of one of `X` and one of `Y`:
`e(X ⊔ Y) · |X|! · |Y|! = (|X| + |Y|)! · e(X) · e(Y)`. -/
theorem ext_append_indep (r : α → α → Bool) : ∀ (N : Nat) (X Y : List α),
    X.length + Y.length = N → X.Nodup → Y.Nodup → (∀ x ∈ X, x ∉ Y) →
    (∀ x ∈ X, ∀ y ∈ Y, r x y = false ∧ r y x = false) →
    ext r (X ++ Y) * (fact X.length * fact Y.length) =
      fact (X.length + Y.length) * (ext r X * ext r Y) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro X Y hN hX hY hdis hr
  by_cases hX0 : X = []
  · subst hX0; simp [ext_nil, fact, Nat.mul_comm]
  by_cases hY0 : Y = []
  · subst hY0; simp [ext_nil, fact, Nat.mul_comm]
  obtain ⟨p, hp⟩ : ∃ p, X.length = p + 1 := ⟨X.length - 1, by
    have := List.length_pos_iff.mpr hX0; omega⟩
  obtain ⟨q, hq⟩ : ∃ q, Y.length = q + 1 := ⟨Y.length - 1, by
    have := List.length_pos_iff.mpr hY0; omega⟩
  have hXY : X ++ Y ≠ [] := by simp [hX0]
  rw [ext_sum r hXY, List.map_append, sumList_append, Nat.add_mul, hp, hq]
  have hmX : ∀ x ∈ X, isMinB r (X ++ Y) x = isMinB r X x := by
    intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [isMinB_iff, List.mem_append]
    constructor
    · intro h z hz hne; exact h z (Or.inl hz) hne
    · intro h z hz hne
      rcases hz with hz | hz
      · exact h z hz hne
      · exact (hr x hx z hz).2
  have hmY : ∀ y ∈ Y, isMinB r (X ++ Y) y = isMinB r Y y := by
    intro y hy
    apply Bool.eq_iff_iff.mpr
    simp only [isMinB_iff, List.mem_append]
    constructor
    · intro h z hz hne; exact h z (Or.inr hz) hne
    · intro h z hz hne
      rcases hz with hz | hz
      · exact (hr z hz y hy).1
      · exact h z hz hne
  have h1 : sumList (X.map fun x => if isMinB r (X ++ Y) x = true then ext r (del x (X ++ Y)) else 0)
      * (fact (p + 1) * fact (q + 1)) = (p + 1) * fact (p + (q + 1)) * (ext r X * ext r Y) := by
    rw [← sumList_map_mul_right]
    rw [sumList_map_congr (g := fun x => (if isMinB r X x = true then ext r (del x X) else 0) *
      ((p + 1) * fact (p + (q + 1)) * ext r Y)) ?_]
    · rw [sumList_map_mul_right, ← ext_sum r hX0]; ac_rfl
    · intro x hx
      rw [hmX x hx, del_append_of_not_mem (hdis x hx)]
      by_cases hm : isMinB r X x = true
      · rw [ite_pos' hm, ite_pos' hm]
        have hl : (del x X).length = p := by have := length_del hX hx; omega
        have := ih _ (by omega) (del x X) Y rfl (del_nodup _ hX) hY
          (fun z hz => hdis z (mem_del.mp hz).1) (fun z hz w hw => hr z (mem_del.mp hz).1 w hw)
        rw [hl, hq] at this
        show ext r (del x X ++ Y) * ((p + 1) * fact p * fact (q + 1)) = _
        calc ext r (del x X ++ Y) * ((p + 1) * fact p * fact (q + 1))
            = (p + 1) * (ext r (del x X ++ Y) * (fact p * fact (q + 1))) := by ac_rfl
          _ = (p + 1) * (fact (p + (q + 1)) * (ext r (del x X) * ext r Y)) := by rw [this]
          _ = _ := by ac_rfl
      · simp [hm]
  have h2 : sumList (Y.map fun y => if isMinB r (X ++ Y) y = true then ext r (del y (X ++ Y)) else 0)
      * (fact (p + 1) * fact (q + 1)) = (q + 1) * fact (p + 1 + q) * (ext r X * ext r Y) := by
    rw [← sumList_map_mul_right]
    rw [sumList_map_congr (g := fun y => (if isMinB r Y y = true then ext r (del y Y) else 0) *
      ((q + 1) * fact (p + 1 + q) * ext r X)) ?_]
    · rw [sumList_map_mul_right, ← ext_sum r hY0]; ac_rfl
    · intro y hy
      have hyX : y ∉ X := fun h => hdis y h hy
      rw [hmY y hy, del_append_left hyX]
      by_cases hm : isMinB r Y y = true
      · rw [ite_pos' hm, ite_pos' hm]
        have hl : (del y Y).length = q := by have := length_del hY hy; omega
        have := ih _ (by omega) X (del y Y) rfl hX (del_nodup _ hY)
          (fun z hz hz' => hdis z hz (mem_del.mp hz').1) (fun z hz w hw => hr z hz w (mem_del.mp hw).1)
        rw [hl, hp] at this
        show ext r (X ++ del y Y) * (fact (p + 1) * ((q + 1) * fact q)) = _
        calc ext r (X ++ del y Y) * (fact (p + 1) * ((q + 1) * fact q))
            = (q + 1) * (ext r (X ++ del y Y) * (fact (p + 1) * fact q)) := by ac_rfl
          _ = (q + 1) * (fact (p + 1 + q) * (ext r X * ext r (del y Y))) := by rw [this]
          _ = _ := by ac_rfl
      · simp [hm]
  rw [h1, h2]
  have e1 : p + (q + 1) = p + q + 1 := by omega
  have e2 : p + 1 + q = p + q + 1 := by omega
  have e3 : p + 1 + (q + 1) = p + q + 1 + 1 := by omega
  rw [e1, e2, e3]
  show _ = (p + q + 1 + 1) * fact (p + q + 1) * _
  rw [← Nat.add_mul, ← Nat.add_mul]
  congr 2

/-- A bottom element can be removed. -/
theorem ext_cons_bot (r : α → α → Bool) {x : α} {W : List α} (hx : x ∉ W)
    (h : ∀ w ∈ W, r x w = true ∧ r w x = false) : ext r (x :: W) = ext r W := by
  rw [ext_sum r (List.cons_ne_nil _ _), List.map_cons, sumList]
  have hmx : isMinB r (x :: W) x = true := by
    rw [isMinB_iff]; intro y hy hne
    rcases List.mem_cons.mp hy with e | e
    · exact absurd e hne
    · exact (h y e).2
  have hdel : del x (x :: W) = W := by
    simp only [del, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact List.filter_eq_self.mpr fun w hw => by simp; intro e; subst e; exact hx hw
  have hrest : sumList (W.map fun y => if isMinB r (x :: W) y = true then ext r (del y (x :: W)) else 0)
      = 0 := by
    apply sumList_map_zero_on
    intro w hw
    have : isMinB r (x :: W) w = false := by
      cases hm : isMinB r (x :: W) w
      · rfl
      · have := (isMinB_iff.mp hm) x List.mem_cons_self (fun e => hx (e ▸ hw))
        rw [(h w hw).1] at this; exact absurd this (by simp)
    simp [this]
  rw [hrest, ite_pos' hmx, hdel, Nat.add_zero]

end Abstract4

def prodList' : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList' xs

theorem prodList'_append (a b : List Nat) : prodList' (a ++ b) = prodList' a * prodList' b := by
  induction a with
  | nil => simp [prodList']
  | cons x xs ih => simp [prodList', ih, Nat.mul_assoc]

theorem prodList'_map_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    prodList' (l.map f) = prodList' (l.map g) := by
  rw [List.map_congr_left h]

/-- `∏_{u ∈ U} |{v ∈ V : u ≤ v}|`: the hook lengths of `U` computed inside `V`. -/
def hooks (U V : List Vertex) : Nat := prodList' (U.map fun u => (V.filter (pre u)).length)

/-- `∏_{v ∈ V(S)} h_v` with `h_v = |{v' ∈ V(S) : v' ≥ v}|`. -/
def hookProd (S : Tree) : Nat := hooks (vertices S) (vertices S)

theorem pre_cons (i : Nat) (a b : Vertex) : pre (i :: a) (i :: b) = pre a b := by
  simp [pre, List.cons_prefix_cons]

theorem hooks_map (i : Nat) (V : List Vertex) :
    hooks (V.map (i :: ·)) (V.map (i :: ·)) = hooks V V := by
  unfold hooks
  rw [List.map_map]
  apply prodList'_map_congr
  intro v _
  simp only [Function.comp, List.filter_map, List.length_map]
  congr 2
  funext w; exact pre_cons i v w

theorem ext_pre_map (i : Nat) (V : List Vertex) : ext pre (V.map (i :: ·)) = ext pre V := by
  rw [ext_map pre (i :: ·) (fun a b h => (List.cons.inj h).2) _ _ rfl]
  apply ext_congr_rel; intro a b; exact pre_cons i a b

theorem hook_forest : ∀ (i : Nat) (Vs : List (List Vertex)),
    (∀ V ∈ Vs, V.Nodup ∧ ext pre V * hooks V V = fact V.length) →
    ext pre (withIdx i Vs) * hooks (withIdx i Vs) (withIdx i Vs) = fact (withIdx i Vs).length
  | _, [], _ => by simp [withIdx, ext_nil, hooks, prodList', fact]
  | i, V :: Vs, h => by
    have hV := h V List.mem_cons_self
    have ih := hook_forest (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW))
    have hsep := sep_withIdx (i := i) (V := V) (Vs := Vs)
    let W := V.map (i :: ·)
    let W' := withIdx (i + 1) Vs
    have hWnd : W.Nodup := nodup_map_of_inj (fun a b e => (List.cons.inj e).2) hV.1
    have hW'nd : W'.Nodup := withIdx_nodup (i + 1) Vs (fun U hU => (h U (List.mem_cons_of_mem _ hU)).1)
    rw [withIdx]
    show ext pre (W ++ W') * hooks (W ++ W') (W ++ W') = fact (W ++ W').length
    have hmult := ext_append_indep pre _ W W' rfl hWnd hW'nd
      (fun x hx hx' => (hsep x hx x hx').1 (List.prefix_refl x))
      (fun x hx y hy => ⟨by simpa [pre] using (hsep x hx y hy).2,
        by simpa [pre] using (hsep x hx y hy).1⟩)
    have hh : hooks (W ++ W') (W ++ W') = hooks W W * hooks W' W' := by
      unfold hooks
      rw [List.map_append, prodList'_append]
      congr 1
      · apply prodList'_map_congr
        intro u hu
        rw [List.filter_append, List.length_append]
        have : W'.filter (pre u) = [] := List.filter_eq_nil_iff.mpr fun w hw => by
          simpa [pre] using (hsep u hu w hw).2
        rw [this]; simp
      · apply prodList'_map_congr
        intro u hu
        rw [List.filter_append, List.length_append]
        have : W.filter (pre u) = [] := List.filter_eq_nil_iff.mpr fun w hw => by
          simpa [pre] using (hsep w hw u hu).1
        rw [this]; simp
    have hW : ext pre W * hooks W W = fact W.length := by
      rw [ext_pre_map, hooks_map, List.length_map]; exact hV.2
    rw [hh, List.length_append]
    -- cancel `ext W * ext W'`, which is positive
    have ih' : ext pre W' * hooks W' W' = fact W'.length := ih
    have hpos : 0 < ext pre W * ext pre W' := by
      apply Nat.mul_pos
      · apply Nat.pos_of_ne_zero; intro e; rw [e] at hW; have := fact_pos W.length; simp at hW; omega
      · apply Nat.pos_of_ne_zero; intro e; rw [e] at ih'; have := fact_pos W'.length; simp at ih'; omega
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ext pre (W ++ W') * (hooks W W * hooks W' W') * (ext pre W * ext pre W')
        = ext pre (W ++ W') * ((ext pre W * hooks W W) * (ext pre W' * hooks W' W')) := by ac_rfl
      _ = ext pre (W ++ W') * (fact W.length * fact W'.length) := by rw [hW, ih]
      _ = _ := hmult

theorem hook_aux : ∀ S : Tree, (vertices S).Nodup ∧
    ext pre (vertices S) * hookProd S = fact (vertices S).length
  | node cs => by
    refine ⟨vertices_nodup _, ?_⟩
    have hf := hook_forest 0 (cs.map vertices) (by
      intro V hV
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
      exact hook_aux c)
    let W := withIdx 0 (cs.map vertices)
    have hW : ∀ w ∈ W, w ≠ [] := fun w hw => ne_nil_of_mem_withIdx hw
    unfold hookProd
    rw [vertices]
    show ext pre ([] :: W) * hooks ([] :: W) ([] :: W) = fact (W.length + 1)
    rw [ext_cons_bot pre (fun h => hW [] h rfl) (fun w hw => ⟨by simp [pre],
      by simpa [pre] using hW w hw⟩)]
    have : hooks ([] :: W) ([] :: W) = (W.length + 1) * hooks W W := by
      unfold hooks
      rw [List.map_cons, prodList']
      congr 1
      · simp [pre]
      · apply prodList'_map_congr
        intro u hu
        simp [pre, hW u hu]
    rw [this, fact]
    show ext pre W * ((W.length + 1) * hooks W W) = (W.length + 1) * fact W.length
    rw [← hf]; ac_rfl
termination_by S => S.size
decreasing_by exact size_lt_of_mem hc

/-- **Prop. `prop:cadenasgen`(ii)** (Knuth's hook formula), multiplied out:
`e(S,C) · ∏_{v ∈ V(S)} h_v = n_S!`. -/
theorem hook_formula (S : Tree) : linExtCount S C * hookProd S = fact (vertices S).length := by
  rw [linExtCount_C]; exact (hook_aux S).2

/-- **Prop. `prop:cadenasgen`(ii)** as stated: `e(S,C) = n_S! / ∏_{v} h_v`. -/
theorem hook_formula_div (S : Tree) : linExtCount S C = fact (vertices S).length / hookProd S := by
  have h := hook_formula S
  have hpos : 0 < hookProd S := by
    apply Nat.pos_of_ne_zero; intro e; rw [e] at h; have := fact_pos (vertices S).length; simp at h; omega
  exact (Nat.div_eq_of_eq_mul_left hpos h.symm).symm

/-! ## H. The walk model for a star against a linear tree -/

/-! ### Walks in `ℕ^a` -/

/-- `v + e_i`. -/
def bump (v : Nat → Nat) (i : Nat) : Nat → Nat := fun j => if j = i then v j + 1 else v j

/-- The number of walks of length `ℓ` in `ℕ^a` that start at `v = (v 0, …, v (a-1))`,
end at the origin, and use the steps `e_1, …, e_a` and `-(e_1 + ⋯ + e_a)`. -/
def walkCount (a : Nat) : Nat → (Nat → Nat) → Nat
  | 0, v => if (List.range a).all (fun i => v i == 0) then 1 else 0
  | ℓ + 1, v => sumRange (fun i => walkCount a ℓ (bump v i)) a +
      if (List.range a).all (fun i => decide (1 ≤ v i)) then walkCount a ℓ (fun j => v j - 1) else 0

/-- `|Exc_a(n)|`: the walks of length `(a+1) n` in `ℕ^a` from the origin to the
origin with steps `e_1, …, e_a` and `-(e_1 + ⋯ + e_a)`. -/
def excCount (a n : Nat) : Nat := walkCount a ((a + 1) * n) (fun _ => 0)

theorem all_range_iff {a : Nat} {p : Nat → Bool} :
    (List.range a).all p = true ↔ ∀ i, i < a → p i = true := by
  simp [List.all_eq_true, List.mem_range]

theorem sumRange_bump (v : Nat → Nat) {i : Nat} : ∀ a, i < a → sumRange (bump v i) a = sumRange v a + 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, h => by
    simp only [sumRange]
    by_cases e : i = a
    · subst e
      rw [sumRange_congr i (g := v) (fun j hj => by simp [bump]; omega)]
      simp [bump]; omega
    · rw [sumRange_bump v a (by omega)]
      have : bump v i a = v a := by simp [bump]; omega
      rw [this]; omega

theorem sumRange_pred (v : Nat → Nat) : ∀ a, (∀ j, j < a → 1 ≤ v j) →
    sumRange (fun j => v j - 1) a + a = sumRange v a
  | 0, _ => rfl
  | a + 1, h => by
    simp only [sumRange]
    have := sumRange_pred v a (fun j hj => h j (by omega))
    have := h a (by omega)
    omega

theorem exists_of_sumRange_ne_zero (f : Nat → Nat) : ∀ a, sumRange f a ≠ 0 → ∃ i, i < a ∧ f i ≠ 0
  | 0, h => absurd rfl h
  | a + 1, h => by
    simp only [sumRange] at h
    by_cases e : f a = 0
    · obtain ⟨i, hi, hf⟩ := exists_of_sumRange_ne_zero f a (by omega)
      exact ⟨i, by omega, hf⟩
    · exact ⟨a, by omega, e⟩

theorem sumRange_eq_zero (f : Nat → Nat) : ∀ a, sumRange f a = 0 → ∀ i, i < a → f i = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | a + 1, h, i, hi => by
    simp only [sumRange] at h
    by_cases e : i = a
    · subst e; omega
    · exact sumRange_eq_zero f a (by omega) i (by omega)

theorem sumRange_const (c : Nat) : ∀ a, sumRange (fun _ => c) a = a * c
  | 0 => by simp [sumRange]
  | a + 1 => by simp only [sumRange, sumRange_const c a, Nat.succ_mul]

theorem sumRange_shift (f : Nat → Nat) : ∀ a, sumRange f (a + 1) = f 0 + sumRange (fun i => f (i + 1)) a
  | 0 => by simp [sumRange]
  | a + 1 => by
    rw [sumRange, sumRange_shift f a, sumRange]; omega

/-- A walk that reaches the origin never has a coordinate exceeding the number
`(ℓ + Σ v)/(a+1)` of `-(e_1+⋯+e_a)` steps it must still take. -/
theorem walkCount_ne_zero (a : Nat) : ∀ (ℓ : Nat) (v : Nat → Nat), walkCount a ℓ v ≠ 0 →
    ∀ i, i < a → (a + 1) * v i ≤ ℓ + sumRange v a := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro v h i hi
    simp only [walkCount] at h
    split at h
    · rename_i hall
      have := (all_range_iff.mp hall) i hi
      simp at this; rw [this]; simp
    · exact absurd rfl h
  | succ ℓ ih =>
    intro v h i hi
    simp only [walkCount] at h
    by_cases hs : sumRange (fun i => walkCount a ℓ (bump v i)) a = 0
    · rw [hs, Nat.zero_add] at h
      split at h
      · rename_i hall
        have hall' := all_range_iff.mp hall
        have h1 := ih _ h i hi
        have h2 := sumRange_pred v a (fun j hj => by simpa using hall' j hj)
        have h3 : 1 ≤ v i := by simpa using hall' i hi
        have h4 : a ≤ sumRange v a := by omega
        have h5 : (a + 1) * (v i - 1) + (a + 1) = (a + 1) * v i := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      · exact absurd rfl h
    · obtain ⟨k, hk, hne⟩ := exists_of_sumRange_ne_zero _ a hs
      have h1 := ih _ hne i hi
      rw [sumRange_bump v a hk] at h1
      have : v i ≤ bump v k i := by simp only [bump]; split <;> omega
      have := Nat.mul_le_mul_left (a + 1) this
      omega

/-! ### Linear extensions of `V(L_n) × V(St_a)^op` as states -/

/-- `(j, u)` stands for the cell (height `j` in `L`, vertex `u` of `St a`),
with `u = 0` the root and `u = i + 1` the `i`-th leaf; `RW c d`: `c` before `d`. -/
def RW (c d : Nat × Nat) : Bool := decide (c.1 ≤ d.1) && (decide (d.2 = c.2) || decide (d.2 = 0))

/-- The vertex of `St a` coded by `u`. -/
def stV (u : Nat) : Vertex := if u = 0 then [] else [u - 1]

theorem stV_prefix (u u' : Nat) : stV u' <+: stV u ↔ u' = u ∨ u' = 0 := by
  unfold stV
  by_cases h' : u' = 0
  · simp [h']
  · by_cases h : u = 0
    · simp [h, h']
    · simp only [h', h, ↓reduceIte, List.cons_prefix_cons, List.nil_prefix, and_true]
      constructor
      · intro e; left; omega
      · intro e; rcases e with e | e
        · rw [e]
        · exact e.elim

theorem linExtCount_L_St_eq (a m : Nat) :
    linExtCount (L m) (St a) = ext RW (gp (List.range (m + 1)) (List.range (a + 1))) := by
  let φ : Nat × Nat → Cell := fun p => (List.replicate p.1 0, stV p.2)
  have hφ : ∀ x y, φ x = φ y → x = y := by
    intro x y h
    simp only [φ, Prod.mk.injEq] at h
    have h1 := congrArg List.length h.1
    simp only [List.length_replicate] at h1
    have h2 : x.2 = y.2 := by
      have := h.2; unfold stV at this
      split at this <;> split at this <;> simp_all <;> omega
    exact Prod.ext h1 h2
  have hperm : (cells (L m) (St a)).Perm ((gp (List.range (m + 1)) (List.range (a + 1))).map φ) := by
    apply (List.perm_ext_iff_of_nodup (cells_nodup _ _)
      (nodup_map_of_inj hφ (gp_nodup _ _ List.nodup_range List.nodup_range))).mpr
    intro c
    simp only [mem_cells, vertices_L, vertices_St, List.mem_map, List.mem_range, List.mem_cons, mem_gp]
    constructor
    · rintro ⟨⟨j, hj, h1⟩, h2⟩
      rcases h2 with h2 | ⟨i, hi, h2⟩
      · exact ⟨(j, 0), ⟨hj, by omega⟩, Prod.ext h1 (by simp [φ, stV, h2])⟩
      · exact ⟨(j, i + 1), ⟨hj, by omega⟩, Prod.ext h1 (by simp [φ, stV, ← h2])⟩
    · rintro ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      simp only [φ, stV]
      split
      · left; rfl
      · right; exact ⟨u - 1, by omega, rfl⟩
  rw [linExtCount_eq_ext, ext_perm Qr _ _ _ rfl hperm, ext_map Qr φ hφ _ _ rfl]
  apply ext_congr_rel
  intro x y
  simp only [Qr, RW, φ, replicate_prefix, stV_prefix]
  simp only [Bool.decide_or]

/-- Column `u` of the cells not yet placed when `d u` of them are. -/
def col (n : Nat) (d : Nat → Nat) (u : Nat) : List (Nat × Nat) :=
  (List.range' (d u) (n - d u)).map fun j => (j, u)

/-- The cells not yet placed, columns `0, …, k-1`. -/
def cols (n : Nat) (d : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => cols n d k ++ col n d k

theorem mem_col {n : Nat} {d : Nat → Nat} {u : Nat} {c : Nat × Nat} :
    c ∈ col n d u ↔ c.2 = u ∧ d u ≤ c.1 ∧ c.1 < n := by
  simp only [col, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨c.1, ⟨h2, by omega⟩, by rw [← h1]⟩

theorem mem_cols {n : Nat} {d : Nat → Nat} {c : Nat × Nat} : ∀ {k : Nat},
    c ∈ cols n d k ↔ c.2 < k ∧ d c.2 ≤ c.1 ∧ c.1 < n
  | 0 => by simp [cols]
  | k + 1 => by
    rw [cols, List.mem_append, mem_cols, mem_col]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, h2, h3⟩
      · subst h1; exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases e : c.2 = k
      · right; subst e; exact ⟨rfl, h2, h3⟩
      · left; exact ⟨by omega, h2, h3⟩

theorem cols_nodup (n : Nat) (d : Nat → Nat) : ∀ k, (cols n d k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [cols, List.nodup_append]
    refine ⟨cols_nodup n d k, nodup_map_of_inj (fun a b h => by simpa using h) (List.nodup_range' _), ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := (mem_cols.mp hx).1
    have h2 := (mem_col.mp hy).1
    omega

/-- Place one more cell in column `w`. -/
def upd (d : Nat → Nat) (w : Nat) : Nat → Nat := fun u => if u = w then d u + 1 else d u

theorem del_cols {n : Nat} {d : Nat → Nat} {w : Nat} (hw : d w < n) :
    ∀ k, del (d w, w) (cols n d k) = cols n (upd d w) k
  | 0 => rfl
  | k + 1 => by
    rw [cols, cols, del, List.filter_append]
    show del (d w, w) (cols n d k) ++ del (d w, w) (col n d k) = _
    rw [del_cols hw k]
    congr 1
    by_cases e : k = w
    · subst e
      have h1 : n - d k = (n - (d k + 1)) + 1 := by omega
      unfold col del
      rw [h1, List.range'_succ, List.map_cons, List.filter_cons]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, upd]
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := (List.mem_range'_1.mp hj).1
      simp; omega
    · have hd : upd d w k = d k := by simp [upd, e]
      unfold col
      rw [hd]
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp; omega

theorem sumList_cols (n : Nat) (d : Nat → Nat) (F : Nat × Nat → Nat) :
    ∀ k, sumList ((cols n d k).map F) = sumRange (fun u => sumList ((col n d u).map F)) k
  | 0 => rfl
  | k + 1 => by rw [cols, List.map_append, sumList_append, sumList_cols n d F k, sumRange]

/-- In each column only the lowest remaining cell can be minimal. -/
theorem sumList_col (n : Nat) (d : Nat → Nat) (u : Nat) (F : Nat × Nat → Nat)
    (hF : ∀ j, d u < j → j < n → F (j, u) = 0) :
    sumList ((col n d u).map F) = if d u < n then F (d u, u) else 0 := by
  unfold col
  by_cases h : d u < n
  · rw [ite_pos' h]
    have h1 : n - d u = (n - (d u + 1)) + 1 := by omega
    rw [h1, List.range'_succ, List.map_cons, List.map_cons, sumList]
    rw [sumList_map_zero_on (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range'_1.mp hj
      exact hF j (by omega) (by omega))]
    simp
  · rw [ite_neg' h]
    have : n - d u = 0 := by omega
    rw [this]; rfl

/-- States `d` reachable from the empty set: the root column is never ahead. -/
def Valid (a n : Nat) (d : Nat → Nat) : Prop := d 0 ≤ n ∧ ∀ i, i < a → d 0 ≤ d (i + 1) ∧ d (i + 1) ≤ n

theorem sumRange_upd (n : Nat) (d : Nat → Nat) {w : Nat} (hw : d w < n) :
    ∀ k, w < k → sumRange (fun u => n - upd d w u) k + 1 = sumRange (fun u => n - d u) k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [sumRange]
    by_cases e : w = k
    · subst e
      rw [sumRange_congr w (g := fun u => n - d u) (fun j hj => by
        have : j ≠ w := by omega
        simp [upd, this])]
      simp [upd]; omega
    · have := sumRange_upd n d hw k (by omega)
      have h2 : upd d w k = d k := by simp [upd]; omega
      rw [h2]; omega

theorem ext_cols_walk (a n : Nat) : ∀ (ℓ : Nat) (d : Nat → Nat), Valid a n d →
    sumRange (fun u => n - d u) (a + 1) = ℓ →
    ext RW (cols n d (a + 1)) = walkCount a ℓ (fun i => d (i + 1) - d 0) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro d hd hℓ
    have hz := sumRange_eq_zero _ _ hℓ
    have hnil : cols n d (a + 1) = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
      have := mem_cols.mp hc
      have := hz c.2 this.1; omega
    rw [hnil, ext_nil, walkCount, ite_pos']
    apply all_range_iff.mpr
    intro i hi
    have h1 : n - d 0 = 0 := hz 0 (by omega)
    have h2 : n - d (i + 1) = 0 := hz (i + 1) (by omega)
    have := hd.2 i hi
    simp; omega
  | succ ℓ ih =>
    intro d hd hℓ
    let xs := cols n d (a + 1)
    let v : Nat → Nat := fun i => d (i + 1) - d 0
    have hd0 : d 0 < n := by
      apply Nat.lt_of_not_le; intro h
      have : sumRange (fun u => n - d u) (a + 1) = 0 := by
        rw [sumRange_shift]
        rw [sumRange_congr a (g := fun _ => 0) (fun i hi => by have := hd.2 i hi; show n - d (i + 1) = 0; omega)]
        rw [sumRange_const]; simp; omega
      omega
    have hx0 : (d 0, 0) ∈ xs := mem_cols.mpr ⟨by omega, Nat.le_refl _, hd0⟩
    have hne : xs ≠ [] := fun e => by rw [e] at hx0; exact absurd hx0 List.not_mem_nil
    -- the identity `ℓ + 1 + Σ v = (a + 1) (n - d 0)`
    have hid : ℓ + 1 + sumRange v a = (a + 1) * (n - d 0) := by
      rw [← hℓ, sumRange_shift, Nat.add_assoc, ← sumRange_add]
      rw [sumRange_congr a (g := fun _ => n - d 0) (fun i hi => by have := hd.2 i hi; simp [v]; omega)]
      rw [sumRange_const, Nat.succ_mul]; omega
    have hIH : ∀ w, w < a + 1 → d w < n → Valid a n (upd d w) →
        ext RW (cols n (upd d w) (a + 1)) = walkCount a ℓ (fun i => upd d w (i + 1) - upd d w 0) := by
      intro w hw hdw hv
      apply ih _ hv
      have := sumRange_upd n d hdw (a + 1) hw
      omega
    rw [ext_sum RW hne, sumList_cols, sumRange_shift, walkCount, Nat.add_comm]
    congr 1
    · -- leaves
      apply sumRange_congr
      intro i hi
      have hleaf : ∀ j, d (i + 1) < j → j < n → (fun x => if isMinB RW xs x = true then ext RW (del x xs) else 0)
          (j, i + 1) = 0 := by
        intro j hj hjn
        have : isMinB RW xs (j, i + 1) = false := by
          cases hm : isMinB RW xs (j, i + 1)
          · rfl
          · have hd1 := (hd.2 i hi).2
            have := (isMinB_iff.mp hm) (d (i + 1), i + 1) (mem_cols.mpr ⟨by omega, Nat.le_refl _, by omega⟩)
              (by simp; omega)
            simp [RW] at this; omega
        simp [this]
      rw [sumList_col n d (i + 1) _ hleaf]
      by_cases hlt : d (i + 1) < n
      · rw [ite_pos' hlt]
        have hmin : isMinB RW xs (d (i + 1), i + 1) = true := by
          rw [isMinB_iff]
          intro y hy hne
          have hy' := mem_cols.mp hy
          simp only [RW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases e : y.2 = i + 1
          · left; intro hle
            rw [e] at hy'
            apply hne; apply Prod.ext <;> simp <;> omega
          · right; simp; omega
        rw [ite_pos' hmin, del_cols hlt]
        have hv : Valid a n (upd d (i + 1)) := by
          refine ⟨by simp [upd]; omega, fun j hj => ?_⟩
          have := hd.2 j hj
          by_cases e : j = i
          · subst e; refine ⟨?_, ?_⟩ <;> simp [upd] <;> omega
          · have : j + 1 ≠ i + 1 := by omega
            refine ⟨?_, ?_⟩ <;> simp [upd, e] <;> omega
        rw [hIH (i + 1) (by omega) hlt hv]
        congr 1
        funext j
        have := hd.2 i hi
        by_cases e : j = i
        · subst e; simp [upd, bump]; omega
        · have : j + 1 ≠ i + 1 := by omega
          simp [upd, bump, e]
      · rw [ite_neg' hlt]
        symm
        apply Nat.eq_zero_of_not_pos
        intro hpos
        have h1 := walkCount_ne_zero a ℓ (bump v i) (Nat.ne_of_gt hpos) i hi
        rw [sumRange_bump v a hi] at h1
        have hdn : d (i + 1) = n := by have := (hd.2 i hi).2; omega
        have : bump v i i = n - d 0 + 1 := by simp [bump, v, hdn]
        rw [this, Nat.mul_add] at h1
        omega
    · -- the root
      have hroot : ∀ j, d 0 < j → j < n → (fun x => if isMinB RW xs x = true then ext RW (del x xs) else 0)
          (j, 0) = 0 := by
        intro j hj _
        have : isMinB RW xs (j, 0) = false := by
          cases hm : isMinB RW xs (j, 0)
          · rfl
          · have := (isMinB_iff.mp hm) (d 0, 0) hx0 (by simp; omega)
            simp [RW] at this; omega
        simp [this]
      rw [sumList_col n d 0 _ hroot, ite_pos' hd0]
      have hcond : isMinB RW xs (d 0, 0) = (List.range a).all (fun i => decide (1 ≤ v i)) := by
        apply Bool.eq_iff_iff.mpr
        rw [isMinB_iff, all_range_iff]
        constructor
        · intro h i hi
          have := hd.2 i hi
          by_cases e : d (i + 1) = d 0
          · exfalso
            have := h (d (i + 1), i + 1) (mem_cols.mpr ⟨by omega, Nat.le_refl _, by omega⟩)
              (by simp)
            simp [RW] at this; omega
          · simp [v]; omega
        · intro h y hy hne
          have hy' := mem_cols.mp hy
          simp only [RW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left; intro hle
          by_cases e : y.2 = 0
          · apply hne; apply Prod.ext <;> simp <;> rw [e] at hy' <;> omega
          · have := h (y.2 - 1) (by omega)
            simp [v] at this
            have e2 : y.2 - 1 + 1 = y.2 := by omega
            rw [e2] at this; omega
      rw [hcond]
      split
      · rename_i hc
        have hc' := all_range_iff.mp hc
        rw [del_cols hd0]
        have hv : Valid a n (upd d 0) := by
          refine ⟨by simp [upd]; omega, fun j hj => ?_⟩
          have := hd.2 j hj
          have := hc' j hj
          simp [upd, v] at this ⊢; omega
        rw [hIH 0 (by omega) hd0 hv]
        congr 1
      · rfl

/-- **Theorem `teo:caminos`**, in the orientation of the proof:
`e(L_n, St_a) = |Exc_a(n)|` (paper's `L_n` = Lean `L (n-1)`, here `n = m + 1`;
`a = 0` is allowed). -/
theorem linExtCount_L_St (a m : Nat) : linExtCount (L m) (St a) = excCount a (m + 1) := by
  rw [linExtCount_L_St_eq]
  have hperm : (gp (List.range (m + 1)) (List.range (a + 1))).Perm (cols (m + 1) (fun _ => 0) (a + 1)) := by
    apply (List.perm_ext_iff_of_nodup (gp_nodup _ _ List.nodup_range List.nodup_range)
      (cols_nodup _ _ _)).mpr
    intro c
    simp only [mem_gp, mem_cols, List.mem_range]
    omega
  rw [ext_perm RW _ _ _ rfl hperm,
    ext_cols_walk a (m + 1) _ _ ⟨by omega, fun i _ => ⟨by omega, by omega⟩⟩ rfl, excCount]
  rw [sumRange_const]
  rfl

/-- **Theorem `teo:caminos`**: `e(St_a, L_n) = e(L_n, St_a) = |Exc_a(n)|` for `n ≥ 1`
(Lean: `L m` with `n = m + 1`). -/
theorem linExtCount_St_L (a m : Nat) : linExtCount (St a) (L m) = excCount a (m + 1) := by
  rw [linExtCount_comm]; exact linExtCount_L_St a m


/-! ## I. The word model of `ShuffleGrowth` computes `e(S, L_n)`

Let `V = vertices S`, `m = |V|`, and number the vertices by their position in
`V`.  The constraint list `chainCs S` has the pairs `(a, b)` of indices `< m`
with `a ≠ b` and `V[a]` a prefix of `V[b]` (`V[a]` a strict ancestor of `V[b]`).
`linExtCount_L_word : linExtCount S (L k) = ShuffleGrowth.e (chainCs S) m (k + 1)`:
a state `x` of the word model (`x i` = letters `i` used) corresponds to the set
of cells `(V[i], j)` with `j + x i ≥ k + 1` already placed. -/

section WordLink

/-- `ShuffleGrowth.sumR` and `sumRange` are the same function. -/
theorem sumRange_eq_sumR (f : Nat → Nat) : ∀ m, sumRange f m = ShuffleGrowth.sumR f m
  | 0 => rfl
  | m + 1 => by simp only [sumRange, ShuffleGrowth.sumR, sumRange_eq_sumR f m]

theorem map_getD_range {β : Type} (d : β) : ∀ l : List β,
    (List.range l.length).map (fun i => l.getD i d) = l
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact map_getD_range d l

theorem getD_mem {β : Type} (d : β) : ∀ (l : List β) (i : Nat), i < l.length → l.getD i d ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => List.mem_cons_self
  | a :: l, i + 1, h => List.mem_cons_of_mem _ (getD_mem d l i (by simpa using h))

theorem getD_inj {β : Type} (d : β) : ∀ (l : List β), l.Nodup → ∀ i j, i < l.length →
    j < l.length → l.getD i d = l.getD j d → i = j
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, hnd, i, j, hi, hj, e => by
    obtain ⟨hnd1, hnd2⟩ := List.nodup_cons.mp hnd
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at e
        exact absurd (e ▸ getD_mem d l j (by omega)) hnd1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at e
        exact absurd (e ▸ getD_mem d l i (by omega)) hnd1
      | succ j =>
        simp only [List.getD_cons_succ] at e
        rw [getD_inj d l hnd2 i j (by omega) (by omega) e]

theorem gp_map_left {β β' γ : Type} (g : β → β') (ss : List β) (ts : List γ) :
    gp (ss.map g) ts = (gp ss ts).map fun p => (g p.1, p.2) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [gp, ih]

theorem sumList_gp {β γ : Type} (ss : List β) (ts : List γ) (g : β × γ → Nat) :
    sumList ((gp ss ts).map g) = sumList (ss.map fun s => sumList (ts.map fun t => g (s, t))) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [gp, List.map_append, sumList_append, List.map_map, ih,
      List.map_cons, sumList]; rfl

theorem sumList_range_single (a c : Nat) : ∀ n,
    sumList ((List.range n).map fun j => if j = a then c else 0) = if a < n then c else 0
  | 0 => by simp [sumList]
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumList_append, sumList_range_single a c n]
    simp only [List.map_cons, List.map_nil, sumList]
    by_cases h1 : a < n
    · simp [h1, show a < n + 1 by omega, show n ≠ a by omega]
    · by_cases h2 : a = n
      · subst h2; simp
      · simp [h1, show ¬ a < n + 1 by omega, show n ≠ a by omega]

/-- `ext` under a relabelling that is injective on the list. -/
theorem ext_map_on {α β : Type} [DecidableEq α] [DecidableEq β] (r : β → β → Bool) (f : α → β) :
    ∀ (n : Nat) (xs : List α), xs.length = n → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) →
    ext r (xs.map f) = ext (fun a b => r (f a) (f b)) xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn hf
  have hmin : ∀ x ∈ xs, isMinB r (xs.map f) (f x) = isMinB (fun a b => r (f a) (f b)) xs x := by
    intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [isMinB_iff, isMinB_iff]
    constructor
    · intro h y hy hne
      exact h (f y) (List.mem_map_of_mem hy) (fun e => hne (hf _ hy _ hx e))
    · intro h y' hy' hne
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      exact h y hy (fun e => hne (e ▸ rfl))
  have hdel : ∀ x ∈ xs, del (f x) (xs.map f) = (del x xs).map f := by
    intro x hx
    simp only [del, List.filter_map]
    congr 1
    apply List.filter_congr
    intro y hy
    simp only [Function.comp, ne_eq, decide_not]
    by_cases e : y = x
    · subst e; simp
    · have : f y ≠ f x := fun h => e (hf _ hy _ hx h)
      simp [e, this]
  rw [ext_eq, ext_eq]
  by_cases hx : xs = []
  · subst hx; rfl
  · have hx' : xs.map f ≠ [] := by simpa using hx
    rw [ite_neg' hx, ite_neg' hx', List.filter_map, List.map_map]
    rw [List.filter_congr (p := isMinB r (List.map f xs) ∘ f)
      (q := isMinB (fun a b => r (f a) (f b)) xs) (fun x hx => hmin x hx)]
    apply sumList_map_congr
    intro x hxm
    have hxm' := (List.mem_filter.mp hxm).1
    simp only [Function.comp, hdel x hxm']
    exact ih _ (hn ▸ length_del_lt hxm') _ rfl (fun a ha b hb => hf a (mem_del.mp ha).1 b
      (mem_del.mp hb).1)

/-- The vertex with index `i`. -/
def vx (S : Tree) (i : Nat) : Vertex := (vertices S).getD i []

/-- **The constraint list of `S`**: pairs of indices `(a, b)`, `a ≠ b`, with
`V[a]` an ancestor of `V[b]` (indices are positions in `vertices S`). -/
def chainCs (S : Tree) : List (Nat × Nat) :=
  (gp (List.range (vertices S).length) (List.range (vertices S).length)).filter
    fun p => decide (p.1 ≠ p.2) && decide (vx S p.1 <+: vx S p.2)

theorem mem_chainCs {S : Tree} {p : Nat × Nat} : p ∈ chainCs S ↔
    p.1 < (vertices S).length ∧ p.2 < (vertices S).length ∧ p.1 ≠ p.2 ∧ vx S p.1 <+: vx S p.2 := by
  simp only [chainCs, List.mem_filter, mem_gp, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The order of `V(S) × V(L_k)^op` on index cells `(i, j)`. -/
def RI (S : Tree) (c d : Nat × Nat) : Bool := decide (vx S c.1 <+: vx S d.1) && decide (d.2 ≤ c.2)

/-- The cells not yet placed in state `x`: `(i, j)` with `j + x i < n`. -/
def remI (S : Tree) (n : Nat) (x : Nat → Nat) : List (Nat × Nat) :=
  (gp (List.range (vertices S).length) (List.range n)).filter fun c => decide (c.2 + x c.1 < n)

theorem mem_remI {S : Tree} {n : Nat} {x : Nat → Nat} {c : Nat × Nat} :
    c ∈ remI S n x ↔ c.1 < (vertices S).length ∧ c.2 + x c.1 < n := by
  simp only [remI, List.mem_filter, mem_gp, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

theorem sumList_remI (S : Tree) (n : Nat) (x : Nat → Nat) (g : Nat × Nat → Nat) :
    sumList ((remI S n x).map g) = ShuffleGrowth.sumR (fun i => sumList ((List.range n).map
      fun j => if j + x i < n then g (i, j) else 0)) (vertices S).length := by
  rw [remI, sumList_filter_ite, sumList_gp, sumList_map_range, sumRange_eq_sumR]
  apply ShuffleGrowth.sumR_congr
  intro i _
  apply sumList_map_congr
  intro j _
  simp only [decide_eq_true_eq]

theorem vx_strict {S : Tree} {a b : Nat} (ha : a < (vertices S).length)
    (hb : b < (vertices S).length) (hab : a ≠ b) : vx S a ≠ vx S b :=
  fun e => hab (getD_inj [] _ (vertices_nodup S) a b ha hb e)

/-- The minimal remaining cells are the tops of the columns whose letter may be used. -/
theorem isMinB_remI {S : Tree} {n : Nat} {x : Nat → Nat}
    (hok : ShuffleGrowth.ok (chainCs S) x = true) {i j : Nat} (hc : (i, j) ∈ remI S n x) :
    isMinB (RI S) (remI S n x) (i, j) =
      (decide (j + 1 + x i = n) && ShuffleGrowth.ok (chainCs S) (ShuffleGrowth.upd x i)) := by
  have hc' := mem_remI.mp hc
  simp only at hc'
  have hok' := ShuffleGrowth.ok_iff.mp hok
  apply Bool.eq_iff_iff.mpr
  rw [isMinB_iff, Bool.and_eq_true, decide_eq_true_eq, ShuffleGrowth.ok_iff]
  constructor
  · intro h
    have htop : j + 1 + x i = n := by
      apply Classical.byContradiction; intro hne
      have := h (i, j + 1) (mem_remI.mpr ⟨hc'.1, by simp only; omega⟩)
        (by simp only [ne_eq, Prod.mk.injEq]; omega)
      simp [RI] at this
    refine ⟨htop, ?_⟩
    intro p hp
    have hp' := mem_chainCs.mp hp
    by_cases h2 : p.2 = i
    · have h1 : p.1 ≠ i := by omega
      rw [h2, ShuffleGrowth.upd_self, ShuffleGrowth.upd_ne h1]
      apply Classical.byContradiction; intro hlt
      have := h (p.1, j) (mem_remI.mpr ⟨hp'.1, by simp only; omega⟩)
        (by simp only [ne_eq, Prod.mk.injEq]; omega)
      simp only [RI, Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
      rcases this with h3 | h3
      · exact h3 (h2 ▸ hp'.2.2.2)
      · exact h3 (Nat.le_refl _)
    · have := hok' p hp
      rw [ShuffleGrowth.upd_ne h2]
      by_cases h1 : p.1 = i
      · rw [h1, ShuffleGrowth.upd_self]; rw [h1] at this; omega
      · rw [ShuffleGrowth.upd_ne h1]; exact this
  · rintro ⟨htop, hup⟩ ⟨a, b⟩ hy hne
    have hy' := mem_remI.mp hy
    simp only at hy'
    cases hq : RI S (a, b) (i, j)
    · rfl
    · exfalso
      simp only [RI, Bool.and_eq_true, decide_eq_true_eq] at hq
      by_cases hai : a = i
      · subst hai
        apply hne; simp only [Prod.mk.injEq, true_and]; omega
      · have hp : (a, i) ∈ chainCs S := mem_chainCs.mpr ⟨hy'.1, hc'.1, hai, hq.1⟩
        have := hup _ hp
        simp only [ShuffleGrowth.upd_self, ShuffleGrowth.upd_ne hai] at this
        omega

theorem del_remI {S : Tree} {n : Nat} {x : Nat → Nat} {i j : Nat} (htop : j + 1 + x i = n) :
    del (i, j) (remI S n x) = remI S n (ShuffleGrowth.upd x i) := by
  simp only [del, remI, List.filter_filter]
  apply List.filter_congr
  intro ⟨a, b⟩ _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.mk.injEq]
  by_cases hai : a = i
  · subst hai; rw [ShuffleGrowth.upd_self]; omega
  · rw [ShuffleGrowth.upd_ne hai]; simp [hai]

/-- The state recursion: `ext` of the remaining cells is the number of valid paths. -/
theorem ext_remI_paths (S : Tree) (n : Nat) (hn : 1 ≤ n) : ∀ (f : Nat) (x : Nat → Nat),
    (∀ i, i < (vertices S).length → x i ≤ n) → ShuffleGrowth.ok (chainCs S) x = true →
    ShuffleGrowth.dist (vertices S).length x (fun _ => n) = f →
    ext (RI S) (remI S n x) = ShuffleGrowth.paths (chainCs S) (vertices S).length f x (fun _ => n) := by
  intro f
  induction f with
  | zero =>
    intro x hle _ hd
    have heq := ShuffleGrowth.eq_of_dist_zero hd hle
    have : remI S n x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have h1 := mem_remI.mp hc
      have h2 := heq c.1 h1.1
      omega
    rw [this, ext_nil]; rfl
  | succ f ih =>
    intro x hle hok hd
    have hne : remI S n x ≠ [] := by
      intro h0
      have : ShuffleGrowth.dist (vertices S).length x (fun _ => n) = 0 := by
        unfold ShuffleGrowth.dist
        rw [ShuffleGrowth.sumR_congr _ (g := fun _ => 0) ?_, ShuffleGrowth.sumR_const, Nat.mul_zero]
        intro i hi
        show n - x i = 0
        apply Classical.byContradiction; intro hpos
        have hm : (i, n - 1 - x i) ∈ remI S n x := mem_remI.mpr ⟨hi, by simp only; omega⟩
        rw [h0] at hm; exact List.not_mem_nil hm
      omega
    rw [ext_sum _ hne, ShuffleGrowth.paths_succ, sumList_remI]
    apply ShuffleGrowth.sumR_congr
    intro i hi
    rw [sumList_map_congr (g := fun j => if j = n - 1 - x i then
      (if x i < n ∧ ShuffleGrowth.ok (chainCs S) (ShuffleGrowth.upd x i) = true then
        ShuffleGrowth.paths (chainCs S) (vertices S).length f (ShuffleGrowth.upd x i) (fun _ => n)
        else 0) else 0) ?_, sumList_range_single, ite_pos' (by omega)]
    intro j _
    by_cases hj : j + x i < n
    · have hc : (i, j) ∈ remI S n x := mem_remI.mpr ⟨hi, hj⟩
      rw [ite_pos' hj, isMinB_remI hok hc]
      by_cases htop : j + 1 + x i = n
      · have hj' : j = n - 1 - x i := by omega
        have hxi : x i < n := by omega
        rw [decide_eq_true htop, Bool.true_and, ite_pos' hj']
        by_cases hup : ShuffleGrowth.ok (chainCs S) (ShuffleGrowth.upd x i) = true
        · rw [ite_pos' hup, ite_pos' ⟨hxi, hup⟩, del_remI htop]
          refine ih _ ?_ hup ?_
          · intro i' hi'
            by_cases e : i' = i
            · subst e; rw [ShuffleGrowth.upd_self]; omega
            · rw [ShuffleGrowth.upd_ne e]; exact hle i' hi'
          · have := ShuffleGrowth.dist_upd (d := fun _ => n) hi hxi
            omega
        · simp [hup]
      · have hj' : j ≠ n - 1 - x i := by omega
        simp [htop, hj']
    · have hj' : ¬ (j = n - 1 - x i ∧ x i < n) := by omega
      rw [ite_neg' hj]
      by_cases e : j = n - 1 - x i
      · have : ¬ x i < n := fun h => hj' ⟨e, h⟩
        simp [e, this]
      · simp [e]

/-- **The word model computes `e(S, L_n)`.**  With `m = n_S` letters (the
vertices of `S`, numbered by their position in `vertices S`) and the
constraints `chainCs S` (`x b ≤ x a` whenever `V[a]` is a strict ancestor of
`V[b]`): `e(S, L_{k+1}) = e cs m (k+1)` (Lean's `L k` has `k + 1` vertices). -/
theorem linExtCount_L_word (S : Tree) (k : Nat) :
    linExtCount S (L k) = ShuffleGrowth.e (chainCs S) (vertices S).length (k + 1) := by
  have hV : (List.range (vertices S).length).map (vx S) = vertices S := map_getD_range [] _
  rw [linExtCount_L_eq]
  conv => lhs; rw [← hV]
  rw [gp_map_left, ext_map_on R2 (fun p : Nat × Nat => (vx S p.1, p.2)) _ _ rfl ?_]
  · have hR : (fun a b : Nat × Nat => R2 (vx S a.1, a.2) (vx S b.1, b.2)) = RI S := rfl
    have hfull : gp (List.range (vertices S).length) (List.range (k + 1)) =
        remI S (k + 1) (fun _ => 0) := by
      rw [remI]; symm
      apply List.filter_eq_self.mpr
      intro c hc
      have := (mem_gp.mp hc).2
      simp only [List.mem_range] at this
      simp; omega
    rw [hR, hfull]
    unfold ShuffleGrowth.e
    apply ext_remI_paths S (k + 1) (by omega)
    · intro i _; omega
    · exact ShuffleGrowth.ok_iff.mpr fun p _ => Nat.le_refl _
    · rw [ShuffleGrowth.dist_const, Nat.sub_zero]
  · intro a ha b hb e
    simp only [Prod.mk.injEq] at e
    have ha' := mem_gp.mp ha
    have hb' := mem_gp.mp hb
    simp only [List.mem_range] at ha' hb'
    exact Prod.ext (getD_inj [] _ (vertices_nodup S) _ _ ha'.1 hb'.1 e.1) e.2

/-- The depth `D_S = max_v |v|` of `S`. -/
def depthMax (S : Tree) : Nat := ((vertices S).map List.length).foldr max 0

theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, List.Mem.head _ => Nat.le_max_left _ _
  | _ :: _, List.Mem.tail _ h => Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

/-- The constraints of `chainCs S` are strictly graded by `h i = D_S - |V[i]|`. -/
theorem chainCs_graded (S : Tree) :
    (∀ p ∈ chainCs S, p.1 < (vertices S).length ∧ p.2 < (vertices S).length) ∧
    (∀ i, depthMax S - (vx S i).length ≤ depthMax S) ∧
    (∀ p ∈ chainCs S, depthMax S - (vx S p.2).length < depthMax S - (vx S p.1).length) := by
  refine ⟨fun p hp => ⟨(mem_chainCs.mp hp).1, (mem_chainCs.mp hp).2.1⟩,
    fun i => Nat.sub_le _ _, ?_⟩
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := mem_chainCs.mp hp
  have hne := vx_strict h1 h2 h3
  have hlen : (vx S p.1).length < (vx S p.2).length := by
    have := h4.length_le
    apply Nat.lt_of_le_of_ne this
    intro e; exact hne (h4.eq_of_length e)
  have hD : (vx S p.2).length ≤ depthMax S :=
    le_foldr_max (List.mem_map.mpr ⟨_, getD_mem [] _ _ h2, rfl⟩)
  omega

/-- **`γ(S) = n_S^{n_S}` for genuine maximal chains** (lower bound in integer
form, `growth.tex`, Thm. `teo:gamma`(i)+(ii); the upper bound is
`linExtCount_L_upper`): with `m = n_S` and `D = D_S` (maximal depth), for all
`k, N ≥ 1`, `m^(m k N) ≤ (m k + 1)^((m-1) N) · e(S, L_{k(N+D)})` (Lean's
`L (j - 1)` is the paper's `L_j`). -/
theorem linExtCount_L_growth (S : Tree) (k N : Nat) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (vertices S).length ^ ((vertices S).length * k * N) ≤
      ((vertices S).length * k + 1) ^ (((vertices S).length - 1) * N) *
        linExtCount S (L (k * (N + depthMax S) - 1)) := by
  obtain ⟨hcs, hD, hh⟩ := chainCs_graded S
  have hm : 1 ≤ (vertices S).length :=
    List.length_pos_of_mem (root_mem_vertices S)
  have hpos : 1 ≤ k * (N + depthMax S) := Nat.mul_pos hk (by omega)
  rw [linExtCount_L_word, Nat.sub_add_cancel hpos]
  exact ShuffleGrowth.growth_lower_pow hcs _ _ hD hh hm k N

/-- The paper's upper bound in **Prop. `prop:cadenasgen`(iv)** with the
multinomial coefficient: `e(S, L_n) (n!)^{n_S} ≤ (n_S n)!` (`n = k + 1`). -/
theorem linExtCount_L_upper_multinomial (S : Tree) (k : Nat) :
    linExtCount S (L k) * ShuffleGrowth.fact (k + 1) ^ (vertices S).length ≤
      ShuffleGrowth.fact ((vertices S).length * (k + 1)) := by
  rw [linExtCount_L_word]; exact ShuffleGrowth.e_upper_multinomial (k + 1)

end WordLink
/-! ## Checks -/

example : excCount 2 1 = 2 ∧ excCount 2 2 = 16 ∧ excCount 2 3 = 192 ∧ excCount 2 4 = 2816 := by
  native_decide
example : excCount 1 1 = 1 ∧ excCount 1 2 = 2 ∧ excCount 1 3 = 5 ∧ excCount 1 4 = 14 := by native_decide
example : excCount 3 2 = 288 ∧ linExtCount (St 3) (L 1) = 288 := by native_decide
example : linExtCount (St 2) (L 2) = 192 ∧ linExtCount (L 2) (St 2) = 192 := by native_decide
example : linExtCount (St 2) (St 2) = 1064 := by native_decide
example : hookProd (St 3) = 4 ∧ linExtCount (St 3) C = 6 := by native_decide
example : hookProd (L 3) = 24 ∧ linExtCount (L 3) C = 1 := by native_decide
example : chainCs (St 2) = [(0, 1), (0, 2)] := by native_decide
example : chainCs (node [C, L 1]) = [(0, 1), (0, 2), (0, 3), (2, 3)] := by native_decide
/-- The four-vertex tree root–leaf, root–(vertex–leaf): `e(S, L_2) = 91` both ways. -/
example : ShuffleGrowth.e (chainCs (node [C, L 1])) 4 2 = 91 ∧
    linExtCount (node [C, L 1]) (L 1) = 91 := by native_decide
example : (List.range 3).map (fun n => ShuffleGrowth.e (chainCs (St 2)) 3 (n + 1)) = [2, 16, 192] :=
  by native_decide

end Tree
end ShuffleSemantics
