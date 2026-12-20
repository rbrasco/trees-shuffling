/-!
# Rows and columns of `X × Q` are positively correlated: the full proof
(Lean 4 core, no Mathlib)

Self-contained (no imports). Formalises, for **all** finite posets `X`, `Q`, the
theorems `teo:correlacion2disc` and `teo:correlacion2` of
`latex/extensiones/extensiones.tex` (see `latex/extensiones/borradores/correlationfull_lean.tex`
for a human-readable account of where the argument differs from the paper).

**Encoding.** A poset on `{0, …, p-1}` is given by a relation `r : Nat → Nat → Bool`
(the order is the one it generates). A map `f : {0, …, p-1} → {0, …, K-1}` is a list of
length `p`; `mono r p f` says it is order-preserving; `Om r p K = Ω_P(K)` counts these
maps (values `0, …, K-1` stand for `1, …, K`); `lin r p = e(P)` counts the
order-preserving injections `{0, …, p-1} → {0, …, p-1}`, i.e. the linear extensions;
`ebar r p s = ē_s(P)` counts the order-preserving surjections onto `{0, …, s-1}`.
`X × Q` is `{0, …, nm-1}` with `(x, q) ↔ x m + q` and the relation `prodRel m rX rQ`
(same `x` and `rQ q q'`, or same `q` and `rX x x'`), which generates the product order.
Nothing requires `r` to be a partial order: the theorems hold for every relation.

**Formalised** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in `example`s):
* §0–1: finite sums `sumTo`, box sums `bsum K p F = ∑_{u ∈ [K]^p} F u`, counting by
  injections (`length_le_of_inj`), pigeonhole (`pigeon`, `surj_inj`).
* §2 **`AD_box`** (lema:AD on the distributive lattice `[K]^j`, the only one the proof
  uses): if `α(u) β(v) ≤ γ(u ∨ v) δ(u ∧ v)` then `(∑α)(∑β) ≤ (∑γ)(∑δ)`; proved from the
  two-point inequality (`two_point`), by induction on `K` for a chain (`AD_chain`) and on
  the dimension.
* §3 **`marginales`** (`N_k(a) N_k(b) ≤ N_k(a ∨ b) N_k(a ∧ b)`) and **`dominancia`**
  (`N(a,t') N(b,t) ≤ N(a,t) N(b,t')` for `a ≤ b`, `t < t'`), in counting form; `cdf_dom`
  turns the latter into ordered distribution functions.
* §4 quantiles (`quant`, `quant_mono_level`, `quant_mono_dist`, copied from
  `ShuffleCorrelation2.lean`) and **`quant_fiber`**: with `d` a multiple of `S = ∑ A`,
  exactly `d A(x)/S` levels `(ρ+1)/d` have quantile `x` (the law of the quantile map).
* §5 **`polorden`** (lema:polorden): `Ω_P(K) = ∑_{s ≤ p} ē_s(P) C(K,s)`, by the
  bijection `g ↔ (σ, h)`, `g = h ∘ σ`; **`ebar_top`**: `ē_p(P) = e(P)`; `PL_bound`:
  `e(P) (K-p)^p ≤ Ω_P(K) p!`.
* §7 **`col_step`**: one coordinate of the monotone coupling (lema:transporte for one
  column, with discrete levels and `d → ∞` via `lim_d`):
  `e(Q) ∏_q W_q ≤ m! ∑_{c : Q → [K] monotone} ∏_q w_q(c_q)` for weights `w_q`
  stochastically increasing along `Q`.
* §8 **`correlacion2disc`** (teo:correlacion2disc):
  `Ω_X(K)^m e(Q)^n ≤ Ω_{X×Q}(K) (m!)^n` for all `K`, by induction on the columns
  (`main_ind`).
* §9 **`correlacion2`** (teo:correlacion2): for `n, m ≥ 1`,
  `e(X)^m e(Q)^n (nm)! ≤ e(X×Q) (m!)^n (n!)^m`, from `correlacion2disc` and `polorden`
  through `correlacion2_of_discrete` (copied, with the rest of the `K → ∞` step, from
  `ShuffleLimits.lean`).

**Not formalised.** Lemma `lema:AD` for an arbitrary finite distributive lattice (only
`[K]^j` is needed); Lemma `lema:transporte` in the paper's form (the map `T` on `(0,1]^n`
with continuous uniform levels): it is replaced by the discrete one-column statement
`col_step` and the induction `main_ind`; the remarks `obs:correlacion2b`.
-/

set_option linter.deprecated false

namespace ShuffleCorrelationFull

/-! ## 0. Finite sums, products, indicators, lists -/

/-- `sumTo f n = ∑_{t < n} f t` (copied from `ShuffleCorrelation2.lean`). -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_congr {f g : Nat → Nat} : ∀ n, (∀ t, t < n → f t = g t) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]; rw [sumTo_congr n (fun t ht => h t (by omega)), h n (by omega)]

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ t, t < n → f t ≤ g t) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    simp only [sumTo]
    exact Nat.add_le_add (sumTo_le n (fun t ht => h t (by omega))) (h n (by omega))

theorem sumTo_lt {f g : Nat → Nat} : ∀ n, (∀ t, t < n → f t ≤ g t) → ∀ t0, t0 < n → f t0 < g t0 →
    sumTo f n < sumTo g n
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, t0, ht0, hlt => by
    simp only [sumTo]
    by_cases e : t0 = n
    · subst e
      exact Nat.add_lt_add_of_le_of_lt (sumTo_le t0 (fun t ht => h t (by omega))) hlt
    · exact Nat.add_lt_add_of_lt_of_le (sumTo_lt n (fun t ht => h t (by omega)) t0 (by omega) hlt)
        (h n (by omega))

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun t => f t + g t) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f g n]; omega

theorem sumTo_mul (f : Nat → Nat) (c : Nat) : ∀ n, sumTo f n * c = sumTo (fun t => f t * c) n
  | 0 => by simp [sumTo]
  | n + 1 => by simp only [sumTo]; rw [Nat.add_mul, sumTo_mul f c n]

theorem sumTo_zero (f : Nat → Nat) : ∀ n, (∀ t, t < n → f t = 0) → sumTo f n = 0
  | 0, _ => rfl
  | n + 1, h => by simp only [sumTo]; rw [sumTo_zero f n (fun t ht => h t (by omega)), h n (by omega)]

theorem sumTo_const (c : Nat) : ∀ n, sumTo (fun _ => c) n = n * c
  | 0 => by simp [sumTo]
  | n + 1 => by simp only [sumTo]; rw [sumTo_const c n, Nat.succ_mul]

theorem sumTo_mono_len (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : sumTo f a ≤ sumTo f b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (ih (by omega)) (by simp only [sumTo]; omega)
    · rw [h]; exact Nat.le_refl _

theorem sumTo_swap (g : Nat → Nat → Nat) (B : Nat) : ∀ A,
    sumTo (fun s => sumTo (fun t => g s t) B) A = sumTo (fun t => sumTo (fun s => g s t) A) B
  | 0 => (sumTo_zero _ B (fun _ _ => rfl)).symm
  | A + 1 => by
    simp only [sumTo]; rw [sumTo_swap g B A, ← sumTo_add]

theorem sumTo_single (H : Nat → Nat) {a : Nat} : ∀ K, a < K →
    sumTo (fun t => H t * if a = t then 1 else 0) K = H a
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    simp only [sumTo]
    by_cases e : a = K
    · subst e
      rw [sumTo_zero _ a (fun t ht => by simp [show a ≠ t by omega])]; simp
    · rw [sumTo_single H K (by omega)]; simp [e]

theorem sumTo_restrict (g : Nat → Nat) {t : Nat} : ∀ K, t ≤ K →
    sumTo (fun s => if s < t then g s else 0) K = sumTo g t
  | 0, h => by rw [Nat.le_zero.mp h]; rfl
  | K + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · simp only [sumTo]; rw [sumTo_restrict g K (by omega)]; simp [show ¬ K < t by omega]
    · subst h
      simp only [sumTo]
      rw [sumTo_congr K (g := g) (fun s hs => by simp [show s < K + 1 by omega])]
      simp

/-- Number of `ρ < d` in `[lo, hi)`. -/
theorem sumTo_interval (lo hi : Nat) : ∀ d,
    sumTo (fun ρ => if lo ≤ ρ ∧ ρ < hi then 1 else 0) d = min d hi - min d lo
  | 0 => by simp [sumTo]
  | d + 1 => by
    simp only [sumTo]; rw [sumTo_interval lo hi d]
    by_cases h : lo ≤ d ∧ d < hi
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

/-- Indicator of a decidable proposition. -/
def ind (P : Prop) [Decidable P] : Nat := if P then 1 else 0

theorem ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by unfold ind; split <;> omega
theorem ind_pos {P : Prop} [Decidable P] (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_neg {P : Prop} [Decidable P] (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; split
  · rw [if_pos (h ‹P›)]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- `prodF f m = ∏_{i < m} f i` (head first). -/
def prodF (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => f 0 * prodF (fun i => f (i + 1)) m

theorem prodF_congr : ∀ m {f g : Nat → Nat}, (∀ i, i < m → f i = g i) → prodF f m = prodF g m
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [prodF]
    rw [h 0 (by omega), prodF_congr m (f := fun i => f (i + 1)) (g := fun i => g (i + 1))
      (fun i hi => h (i + 1) (by omega))]

theorem prodF_const (c : Nat) : ∀ m, prodF (fun _ => c) m = c ^ m
  | 0 => rfl
  | m + 1 => by simp only [prodF]; rw [prodF_const c m, Nat.pow_succ, Nat.mul_comm]

theorem prodF_eq_zero : ∀ m {f : Nat → Nat} (i : Nat), i < m → f i = 0 → prodF f m = 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, f, i, hi, h0 => by
    simp only [prodF]
    cases i with
    | zero => rw [h0, Nat.zero_mul]
    | succ i => rw [prodF_eq_zero m (f := fun i => f (i + 1)) i (by omega) h0, Nat.mul_zero]

theorem prodF_pos : ∀ m {f : Nat → Nat}, (∀ i, i < m → 0 < f i) → 0 < prodF f m
  | 0, _, _ => Nat.one_pos
  | m + 1, f, h => by
    simp only [prodF]
    exact Nat.mul_pos (h 0 (by omega)) (prodF_pos m (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)))

theorem dvd_prodF : ∀ m {f : Nat → Nat} (i : Nat), i < m → f i ∣ prodF f m
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, f, i, hi => by
    simp only [prodF]
    cases i with
    | zero => exact Nat.dvd_mul_right _ _
    | succ i => exact Nat.dvd_trans (dvd_prodF m (f := fun i => f (i + 1)) i (by omega)) (Nat.dvd_mul_left _ _)

/-- `nth l i` is the `i`-th entry of `l` (`0` out of range). -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth xs i

theorem nth_append_lt : ∀ (l1 l2 : List Nat) (i : Nat), i < l1.length → nth (l1 ++ l2) i = nth l1 i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, l2, i + 1, h => nth_append_lt xs l2 i (by simp at h; omega)

theorem nth_append_len : ∀ (l1 l2 : List Nat) (i : Nat), nth (l1 ++ l2) (l1.length + i) = nth l2 i
  | [], _, i => by simp
  | _ :: xs, l2, i => by
    rw [List.length_cons, show xs.length + 1 + i = (xs.length + i) + 1 by omega]
    exact nth_append_len xs l2 i

theorem nth_mem : ∀ (l : List Nat) (i : Nat), i < l.length → nth l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, h => List.mem_cons_of_mem _ (nth_mem xs i (by simp at h; omega))

theorem mem_nth : ∀ (l : List Nat) (x : Nat), x ∈ l → ∃ i, i < l.length ∧ nth l i = x
  | [], _, h => absurd h List.not_mem_nil
  | y :: xs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, e⟩ := mem_nth xs x h
      exact ⟨i + 1, by simp; omega, e⟩

theorem ext_nth : ∀ (l1 l2 : List Nat), l1.length = l2.length →
    (∀ i, i < l1.length → nth l1 i = nth l2 i) → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hl, h => by
    have e0 := h 0 (by simp)
    simp only [nth] at e0
    rw [e0, ext_nth xs ys (by simpa using hl) (fun i hi => h (i + 1) (by simp; omega))]

theorem nth_zipWith (g : Nat → Nat → Nat) (hg : g 0 0 = 0) : ∀ (u v : List Nat), u.length = v.length →
    ∀ i, nth (List.zipWith g u v) i = g (nth u i) (nth v i)
  | [], [], _, _ => by simp [nth, hg]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, i => by
    cases i with
    | zero => rfl
    | succ i => exact nth_zipWith g hg xs ys (by simpa using h) i

/-- `tab g p = [g 0, …, g (p-1)]`. -/
def tab (g : Nat → Nat) : Nat → List Nat
  | 0 => []
  | p + 1 => g 0 :: tab (fun i => g (i + 1)) p

theorem length_tab : ∀ p (g : Nat → Nat), (tab g p).length = p
  | 0, _ => rfl
  | p + 1, g => by simp [tab, length_tab p]

theorem nth_tab : ∀ p (g : Nat → Nat) (i : Nat), i < p → nth (tab g p) i = g i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | p + 1, g, i + 1, h => nth_tab p (fun i => g (i + 1)) i (by omega)

theorem mem_tab : ∀ p (g : Nat → Nat) (x : Nat), x ∈ tab g p → ∃ i, i < p ∧ g i = x
  | 0, _, _, h => absurd h List.not_mem_nil
  | p + 1, g, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨i, hi, e⟩ := mem_tab p _ x h
      exact ⟨i + 1, by omega, e⟩

theorem tab_succ : ∀ p (g : Nat → Nat), tab g (p + 1) = tab g p ++ [g p]
  | 0, _ => rfl
  | p + 1, g => by
    show g 0 :: tab (fun i => g (i + 1)) (p + 1) = g 0 :: tab (fun i => g (i + 1)) p ++ [g (p + 1)]
    rw [tab_succ p]; rfl

theorem tab_congr : ∀ p {f g : Nat → Nat}, (∀ i, i < p → f i = g i) → tab f p = tab g p
  | 0, _, _, _ => rfl
  | p + 1, f, g, h => by
    simp only [tab]
    rw [h 0 (by omega), tab_congr p (f := fun i => f (i + 1)) (g := fun i => g (i + 1))
      (fun i hi => h (i + 1) (by omega))]

theorem tab_pairwise : ∀ p (g : Nat → Nat), (∀ i j, i < j → j < p → g i < g j) →
    (tab g p).Pairwise (· < ·)
  | 0, _, _ => List.Pairwise.nil
  | p + 1, g, h => by
    simp only [tab]
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, tab_pairwise p _ (fun i j hij hj => h _ _ (by omega) (by omega))⟩
    obtain ⟨i, hi, rfl⟩ := mem_tab p _ x hx
    exact h 0 (i + 1) (by omega) (by omega)

theorem pairwise_nth_lt : ∀ (l : List Nat), l.Pairwise (· < ·) → ∀ i j, i < j → j < l.length →
    nth l i < nth l j
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, hp, i, j, hij, hj => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact h1 _ (nth_mem xs j (by simp at hj; omega))
      | succ i => exact pairwise_nth_lt xs h2 i j (by omega) (by simp at hj; omega)

theorem pairwise_nth_le (l : List Nat) (hp : l.Pairwise (· < ·)) (i j : Nat) (hij : i ≤ j)
    (hj : j < l.length) : nth l i ≤ nth l j := by
  rcases Nat.lt_or_eq_of_le hij with h | h
  · exact Nat.le_of_lt (pairwise_nth_lt l hp i j h hj)
  · rw [h]; exact Nat.le_refl _

/-- Two strictly increasing lists with the same elements are equal. -/
theorem pairwise_eq : ∀ (h h' : List Nat), h.Pairwise (· < ·) → h'.Pairwise (· < ·) →
    (∀ x, x ∈ h → x ∈ h') → (∀ x, x ∈ h' → x ∈ h) → h = h'
  | [], [], _, _, _, _ => rfl
  | [], y :: _, _, _, _, h2 => absurd (h2 y List.mem_cons_self) List.not_mem_nil
  | x :: _, [], _, _, h1, _ => absurd (h1 x List.mem_cons_self) List.not_mem_nil
  | a :: t, b :: t', hp, hp', h1, h2 => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    obtain ⟨hb, ht'⟩ := List.pairwise_cons.mp hp'
    have hab : a = b := by
      have e1 := h1 a List.mem_cons_self
      have e2 := h2 b List.mem_cons_self
      rcases List.mem_cons.mp e1 with e1 | e1
      · exact e1
      · rcases List.mem_cons.mp e2 with e2 | e2
        · exact e2.symm
        · have := hb a e1; have := ha b e2; omega
    subst hab
    rw [pairwise_eq t t' ht ht'
      (fun x hx => by
        rcases List.mem_cons.mp (h1 x (List.mem_cons_of_mem _ hx)) with e | e
        · have := ha x hx; omega
        · exact e)
      (fun x hx => by
        rcases List.mem_cons.mp (h2 x (List.mem_cons_of_mem _ hx)) with e | e
        · have := hb x hx; omega
        · exact e)]

/-- Pigeonhole: an injective self-map of `{0, …, p-1}` is surjective. -/
theorem pigeon : ∀ p (g : Nat → Nat), (∀ i, i < p → g i < p) →
    (∀ i j, i < p → j < p → g i = g j → i = j) → ∀ s, s < p → ∃ i, i < p ∧ g i = s
  | 0, _, _, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | p + 1, g, hlt, hinj, s, hs => by
    have hlt' : ∀ i, i < p → (if g i = p then g p else g i) < p := by
      intro i hi
      by_cases e : g i = p
      · rw [if_pos e]
        have : g p ≠ p := fun e' => by have := hinj i p (by omega) (by omega) (by omega); omega
        have := hlt p (by omega); omega
      · rw [if_neg e]; have := hlt i (by omega); omega
    have hinj' : ∀ i j, i < p → j < p → (if g i = p then g p else g i) = (if g j = p then g p else g j) →
        i = j := by
      intro i j hi hj e
      by_cases ei : g i = p <;> by_cases ej : g j = p <;> simp only [ei, ej, if_true, if_false] at e
      · exact hinj i j (by omega) (by omega) (by omega)
      · have := hinj p j (by omega) (by omega) e; omega
      · have := hinj i p (by omega) (by omega) e; omega
      · exact hinj i j (by omega) (by omega) e
    by_cases hsp : s < p
    · obtain ⟨i, hi, e⟩ := pigeon p _ hlt' hinj' s hsp
      by_cases ei : g i = p
      · rw [if_pos ei] at e; exact ⟨p, by omega, e⟩
      · rw [if_neg ei] at e; exact ⟨i, by omega, e⟩
    · have hsp' : s = p := by omega
      subst hsp'
      by_cases hgp : g s = s
      · exact ⟨s, by omega, hgp⟩
      · have : g s < s := by have := hlt s (by omega); omega
        obtain ⟨i, hi, e⟩ := pigeon s _ hlt' hinj' (g s) this
        by_cases ei : g i = s
        · exact ⟨i, by omega, ei⟩
        · rw [if_neg ei] at e; have := hinj i s (by omega) (by omega) e; omega

/-! ## 1. Sums over boxes `{0, …, K-1}^p` -/

/-- `bsum K p F = ∑_{u ∈ [K]^p} F u` (lists of length `p` with entries `< K`). -/
def bsum (K : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, F => F []
  | p + 1, F => sumTo (fun t => bsum K p (fun u => F (t :: u))) K

theorem bsum_congr {K : Nat} : ∀ p {F G : List Nat → Nat},
    (∀ u, u.length = p → (∀ x ∈ u, x < K) → F u = G u) → bsum K p F = bsum K p G
  | 0, F, G, h => h [] rfl (by simp)
  | p + 1, F, G, h => by
    simp only [bsum]
    apply sumTo_congr; intro t ht
    apply bsum_congr p; intro u hu hx
    apply h (t :: u) (by simp [hu])
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ht
    · exact hx x hx'

theorem bsum_le {K : Nat} : ∀ p {F G : List Nat → Nat},
    (∀ u, u.length = p → (∀ x ∈ u, x < K) → F u ≤ G u) → bsum K p F ≤ bsum K p G
  | 0, F, G, h => h [] rfl (by simp)
  | p + 1, F, G, h => by
    simp only [bsum]
    apply sumTo_le; intro t ht
    apply bsum_le p; intro u hu hx
    apply h (t :: u) (by simp [hu])
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ht
    · exact hx x hx'

theorem bsum_mul (K : Nat) : ∀ p (F : List Nat → Nat) (c : Nat),
    bsum K p F * c = bsum K p (fun u => F u * c)
  | 0, _, _ => rfl
  | p + 1, F, c => by
    simp only [bsum]; rw [sumTo_mul]
    apply sumTo_congr; intro t _; exact bsum_mul K p _ c

theorem bsum_zero (K : Nat) : ∀ p, bsum K p (fun _ => 0) = 0
  | 0 => rfl
  | p + 1 => by simp only [bsum]; exact sumTo_zero _ K (fun t _ => bsum_zero K p)

theorem bsum_append (K : Nat) : ∀ p q (F : List Nat → Nat),
    bsum K (p + q) F = bsum K p (fun u => bsum K q (fun v => F (u ++ v)))
  | 0, q, F => by rw [Nat.zero_add]; rfl
  | p + 1, q, F => by
    rw [Nat.add_right_comm]
    simp only [bsum]
    apply sumTo_congr; intro t _
    exact bsum_append K p q _

theorem bsum_sumTo (K B : Nat) : ∀ p (g : List Nat → Nat → Nat),
    bsum K p (fun u => sumTo (fun t => g u t) B) = sumTo (fun t => bsum K p (fun u => g u t)) B
  | 0, _ => rfl
  | p + 1, g => by
    simp only [bsum]
    rw [sumTo_congr K (g := fun s => sumTo (fun t => bsum K p (fun u => g (s :: u) t)) B)
      (fun s _ => bsum_sumTo K B p _)]
    exact sumTo_swap _ B K

/-- Splitting off the last coordinate. -/
theorem bsum_last (K p : Nat) (F : List Nat → Nat) :
    bsum K (p + 1) F = sumTo (fun t => bsum K p (fun u => F (u ++ [t]))) K := by
  rw [bsum_append K p 1]
  exact bsum_sumTo K K p (fun u t => F (u ++ [t]))

/-- Restricting the entries to `< t` is summing over the smaller box. -/
theorem bsum_restrict {K t : Nat} (htK : t ≤ K) : ∀ p (F : List Nat → Nat),
    bsum K p (fun u => if (∀ x ∈ u, x < t) then F u else 0) = bsum t p F
  | 0, F => by simp [bsum]
  | p + 1, F => by
    simp only [bsum]
    rw [← sumTo_restrict _ K htK]
    apply sumTo_congr; intro s _
    by_cases hs : s < t
    · rw [if_pos hs, ← bsum_restrict htK p]
      apply bsum_congr p; intro u _ _
      simp [hs]
    · rw [if_neg hs]
      refine Eq.trans ?_ (bsum_zero K p)
      apply bsum_congr p; intro u _ _
      simp [hs]

/-! ### Boxes as lists, for counting by injections -/

def boxes (K : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | p + 1 => (List.range K).flatMap fun t => (boxes K p).map (t :: ·)

def lsum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, F => F x + lsum xs F

theorem lsum_append {α : Type} (F : α → Nat) : ∀ (l1 l2 : List α), lsum (l1 ++ l2) F = lsum l1 F + lsum l2 F
  | [], _ => by simp [lsum]
  | x :: xs, l2 => by simp only [List.cons_append, lsum]; rw [lsum_append F xs l2]; omega

theorem lsum_flatMap {α β : Type} (F : β → Nat) (f : α → List β) : ∀ (l : List α),
    lsum (l.flatMap f) F = lsum l (fun x => lsum (f x) F)
  | [] => rfl
  | x :: xs => by rw [List.flatMap_cons, lsum_append, lsum_flatMap F f xs]; rfl

theorem lsum_map {α β : Type} (F : β → Nat) (f : α → β) : ∀ (l : List α),
    lsum (l.map f) F = lsum l (fun x => F (f x))
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, lsum]; rw [lsum_map F f xs]

theorem lsum_range (g : Nat → Nat) : ∀ K, lsum (List.range K) g = sumTo g K
  | 0 => rfl
  | K + 1 => by rw [List.range_succ, lsum_append, lsum_range g K]; simp [lsum, sumTo]

theorem bsum_eq_lsum (K : Nat) : ∀ p (F : List Nat → Nat), bsum K p F = lsum (boxes K p) F
  | 0, F => by simp [bsum, boxes, lsum]
  | p + 1, F => by
    simp only [bsum, boxes]
    rw [lsum_flatMap, lsum_range]
    apply sumTo_congr; intro t _
    rw [lsum_map, bsum_eq_lsum K p]

theorem lsum_ind {α : Type} (P : α → Prop) [DecidablePred P] : ∀ (l : List α),
    lsum l (fun x => ind (P x)) = (l.filter (fun x => decide (P x))).length
  | [] => rfl
  | x :: xs => by
    simp only [lsum, List.filter_cons]
    rw [lsum_ind P xs]
    by_cases h : P x
    · simp [ind, h]; omega
    · simp [ind, h]

theorem mem_boxes {K : Nat} : ∀ {p : Nat} {v : List Nat}, v ∈ boxes K p ↔ v.length = p ∧ ∀ x ∈ v, x < K
  | 0, v => by
    simp only [boxes, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | p + 1, v => by
    simp only [boxes, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := mem_boxes.mp hw
      refine ⟨by simp [h1], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons x w =>
        exact ⟨x, h2 x List.mem_cons_self, w,
          mem_boxes.mpr ⟨by simpa using h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hf hxs⟩
    intro hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    exact hx (hf y x e ▸ hy)

theorem nodup_flatMap_of {γ δ : Type} {f : γ → List δ} : ∀ {l : List γ}, l.Nodup →
    (∀ x ∈ l, (f x).Nodup) → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) →
    (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: l, hnd, h1, h2 => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 x List.mem_cons_self,
      nodup_flatMap_of hl (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        (fun y hy z hz => h2 y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)), ?_⟩
    intro a ha b hb hab
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
    subst hab
    exact h2 x List.mem_cons_self y (List.mem_cons_of_mem _ hy) (fun e => hx (e ▸ hy)) a ha hby

theorem boxes_nodup (K : Nat) : ∀ p, (boxes K p).Nodup
  | 0 => by simp [boxes]
  | p + 1 => by
    apply nodup_flatMap_of List.nodup_range
    · intro x _
      exact nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (boxes_nodup K p)
    · intro x _ y _ hxy z hz hz'
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨w', _, e⟩ := List.mem_map.mp hz'
      exact hxy (List.cons.inj e).1.symm

/-- Pairs. -/
def pairsL {α β : Type} (A : List α) (B : List β) : List (α × β) := A.flatMap fun a => B.map fun b => (a, b)

theorem length_pairsL {α β : Type} (B : List β) : ∀ (A : List α), (pairsL A B).length = A.length * B.length
  | [] => by simp [pairsL]
  | a :: A => by
    simp only [pairsL, List.flatMap_cons, List.length_append, List.length_map] at *
    rw [show (List.flatMap (fun a => List.map (fun b => (a, b)) B) A).length = A.length * B.length
      from length_pairsL B A]
    simp [Nat.succ_mul]; omega

theorem mem_pairsL {α β : Type} {A : List α} {B : List β} {x : α × β} :
    x ∈ pairsL A B ↔ x.1 ∈ A ∧ x.2 ∈ B := by
  simp only [pairsL, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, h2, rfl⟩

theorem pairsL_nodup {α β : Type} {A : List α} {B : List β} (hA : A.Nodup) (hB : B.Nodup) :
    (pairsL A B).Nodup := by
  apply nodup_flatMap_of hA
  · intro a _; exact nodup_map_of_inj (fun x y e => (Prod.mk.inj e).2) hB
  · intro a _ a' _ hne z hz hz'
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨b', _, e⟩ := List.mem_map.mp hz'
    exact hne (Prod.mk.inj e).1.symm

/-- Counting by an injection between lists without repetitions (from `ShuffleChainBounds.lean`). -/
theorem length_le_of_inj {A B : Type} [DecidableEq B] (φ : A → B) : ∀ (L : List A) (M : List B),
    L.Nodup → (∀ x ∈ L, ∀ y ∈ L, φ x = φ y → x = y) → (∀ x ∈ L, φ x ∈ M) → L.length ≤ M.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: L, M, hnd, hinj, hsub => by
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp hnd
    have hxM := hsub x List.mem_cons_self
    have ih := length_le_of_inj φ L (M.erase (φ x)) hL
      (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => by
        have hne : φ a ≠ φ x := fun e =>
          hx (hinj a (List.mem_cons_of_mem _ ha) x List.mem_cons_self e ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr (hsub a (List.mem_cons_of_mem _ ha)))
    rw [List.length_erase_of_mem hxM] at ih
    have := List.length_pos_of_mem hxM
    simp only [List.length_cons]; omega

/-- `bsum` of an indicator, as the length of a filtered box. -/
theorem bsum_ind (K p : Nat) (P : List Nat → Prop) [DecidablePred P] :
    bsum K p (fun u => ind (P u)) = ((boxes K p).filter (fun u => decide (P u))).length := by
  rw [bsum_eq_lsum, lsum_ind]

/-! ## 2. The Ahlswede–Daykin inequality on `[K]^j` (lema:AD, for products of chains) -/

theorem tp_core (X A B C D u v E : Nat) (hA : A ≤ C) (hB : B ≤ D) (hu : u ≤ X) (hv : v ≤ X)
    (huv : u * v ≤ X * E) : X * (A + B + (u + v)) ≤ X * (C + D + (X + E)) := by
  obtain ⟨p, hp⟩ : ∃ p, X = u + p := ⟨X - u, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, X = v + q := ⟨X - v, by omega⟩
  have key : X * (u + v) + q * p = X * X + u * v := by
    have : ∀ X u v p q : Nat, X = u + p → X = v + q → X * (u + v) + q * p = X * X + u * v := by
      intro X u v p q h1 h2; subst h1; grind
    exact this X u v p q hp hq
  have h1 := Nat.mul_le_mul_left X hA
  have h2 := Nat.mul_le_mul_left X hB
  calc X * (A + B + (u + v)) = X * A + X * B + X * (u + v) := by grind
    _ ≤ X * C + X * D + (X * X + X * E) := by omega
    _ = X * (C + D + (X + E)) := by grind

/-- The four functions theorem on the two-element lattice. -/
theorem two_point {a0 a1 b0 b1 c0 c1 d0 d1 : Nat} (h00 : a0 * b0 ≤ c0 * d0) (h11 : a1 * b1 ≤ c1 * d1)
    (h01 : a0 * b1 ≤ c1 * d0) (h10 : a1 * b0 ≤ c1 * d0) :
    (a0 + a1) * (b0 + b1) ≤ (c0 + c1) * (d0 + d1) := by
  have eL : (a0 + a1) * (b0 + b1) = a0 * b0 + a1 * b1 + (a0 * b1 + a1 * b0) := by grind
  have eR : (c0 + c1) * (d0 + d1) = c0 * d0 + c1 * d1 + (c1 * d0 + c0 * d1) := by grind
  rw [eL, eR]
  rcases Nat.eq_zero_or_pos (c1 * d0) with hX | hX
  · omega
  · apply Nat.le_of_mul_le_mul_left _ hX
    apply tp_core _ _ _ _ _ _ _ _ h00 h11 h01 h10
    calc a0 * b1 * (a1 * b0) = (a0 * b0) * (a1 * b1) := by grind
      _ ≤ (c0 * d0) * (c1 * d1) := Nat.mul_le_mul h00 h11
      _ = c1 * d0 * (c0 * d1) := by grind

theorem sum_mul_le (A D : Nat → Nat) (b c : Nat) : ∀ K, (∀ s, s < K → A s * b ≤ c * D s) →
    sumTo A K * b ≤ c * sumTo D K
  | 0, _ => by simp [sumTo]
  | K + 1, h => by
    simp only [sumTo]; rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (sum_mul_le A D b c K (fun s hs => h s (by omega))) (h K (by omega))

theorem mul_sum_le (B D : Nat → Nat) (a c : Nat) : ∀ K, (∀ s, s < K → a * B s ≤ c * D s) →
    a * sumTo B K ≤ c * sumTo D K
  | 0, _ => by simp [sumTo]
  | K + 1, h => by
    simp only [sumTo]; rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (mul_sum_le B D a c K (fun s hs => h s (by omega))) (h K (by omega))

/-- The four functions theorem on the chain `{0, …, K-1}`. -/
theorem AD_chain (A B C D : Nat → Nat) (h : ∀ s t, A s * B t ≤ C (max s t) * D (min s t)) :
    ∀ K, sumTo A K * sumTo B K ≤ sumTo C K * sumTo D K
  | 0 => by simp [sumTo]
  | K + 1 => by
    simp only [sumTo]
    apply two_point (AD_chain A B C D h K)
    · have := h K K; rwa [Nat.max_self, Nat.min_self] at this
    · apply sum_mul_le; intro s hs
      have := h s K; rwa [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)] at this
    · apply mul_sum_le; intro t ht
      have := h K t; rwa [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)] at this

/-- **Ahlswede–Daykin on `[K]^j`** (the distributive lattice of the paper's proof):
if `α(u) β(v) ≤ γ(u ∨ v) δ(u ∧ v)` for all `u, v`, then
`(∑ α)(∑ β) ≤ (∑ γ)(∑ δ)`. -/
theorem AD_box (K : Nat) : ∀ (j : Nat) (α β γ δ : List Nat → Nat),
    (∀ u v, u.length = j → v.length = j →
      α u * β v ≤ γ (List.zipWith max u v) * δ (List.zipWith min u v)) →
    bsum K j α * bsum K j β ≤ bsum K j γ * bsum K j δ
  | 0, α, β, γ, δ, h => h [] [] rfl rfl
  | j + 1, α, β, γ, δ, h => by
    simp only [bsum]
    apply AD_chain
    intro s t
    apply AD_box K j
    intro u v hu hv
    exact h (s :: u) (t :: v) (by simp [hu]) (by simp [hv])

/-! ## 3. Order-preserving maps; lema:marginales and lema:dominancia -/

/-- `f` (a list of values on `{0, …, p-1}`) is order-preserving for the relation `r`
(the order is the one `r` generates). -/
def mono (r : Nat → Nat → Bool) (p : Nat) (f : List Nat) : Prop :=
  ∀ i, i < p → ∀ j, j < p → r i j = true → nth f i ≤ nth f j

instance (r : Nat → Nat → Bool) (p : Nat) (f : List Nat) : Decidable (mono r p f) := by
  unfold mono; exact inferInstance

theorem mono_zip (r : Nat → Nat → Bool) (p : Nat) (g : Nat → Nat → Nat) (hg0 : g 0 0 = 0)
    (hg : ∀ a b a' b', a ≤ a' → b ≤ b' → g a b ≤ g a' b') (u v : List Nat)
    (hl : u.length = v.length) (hu : mono r p u) (hv : mono r p v) : mono r p (List.zipWith g u v) := by
  intro i hi j hj hr
  rw [nth_zipWith g hg0 u v hl i, nth_zipWith g hg0 u v hl j]
  exact hg _ _ _ _ (hu i hi j hj hr) (hv i hi j hj hr)

/-- `Ω_P(K)`: order-preserving maps `{0, …, p-1} → {0, …, K-1}`. -/
def Om (r : Nat → Nat → Bool) (p K : Nat) : Nat := bsum K p (fun f => ind (mono r p f))

/-- `N_k(a)`: completions of the prefix `a` to an order-preserving map
`{0, …, n-1} → {0, …, K-1}`. -/
def N (r : Nat → Nat → Bool) (n K : Nat) (a : List Nat) : Nat :=
  bsum K (n - a.length) (fun w => ind (mono r n (a ++ w)))

theorem N_nil (r : Nat → Nat → Bool) (n K : Nat) : N r n K [] = Om r n K := by
  unfold N Om; rw [List.length_nil, Nat.sub_zero]; rfl

theorem N_succ (r : Nat → Nat → Bool) (n K : Nat) (a : List Nat) (h : a.length < n) :
    N r n K a = sumTo (fun t => N r n K (a ++ [t])) K := by
  unfold N
  rw [show n - a.length = (n - (a.length + 1)) + 1 by omega]
  simp only [bsum]
  apply sumTo_congr; intro t _
  have e1 : (a ++ [t]).length = a.length + 1 := by simp
  rw [e1]; apply bsum_congr; intro u _ _; rw [List.append_assoc]; rfl

theorem N_full (r : Nat → Nat → Bool) (n K : Nat) (a : List Nat) (h : a.length = n) :
    N r n K a = ind (mono r n a) := by
  unfold N; rw [h, Nat.sub_self]; simp [bsum]

/-- **lema:marginales**: `N_k` is log-supermodular. -/
theorem marginales (r : Nat → Nat → Bool) (n K : Nat) (a b : List Nat) (hab : a.length = b.length) :
    N r n K a * N r n K b ≤ N r n K (List.zipWith max a b) * N r n K (List.zipWith min a b) := by
  have l1 : (List.zipWith max a b).length = a.length := by simp [hab]
  have l2 : (List.zipWith min a b).length = a.length := by simp [hab]
  unfold N; rw [l1, l2, ← hab]
  apply AD_box
  intro u v hu hv
  have hl : (a ++ u).length = (b ++ v).length := by simp [hab, hu, hv]
  by_cases h1 : mono r n (a ++ u)
  · by_cases h2 : mono r n (b ++ v)
    · rw [ind_pos h1, ind_pos h2, ← List.zipWith_append hab, ← List.zipWith_append hab,
        ind_pos (mono_zip r n max (by rfl) (fun _ _ _ _ _ _ => by omega) _ _ hl h1 h2),
        ind_pos (mono_zip r n min (by rfl) (fun _ _ _ _ _ _ => by omega) _ _ hl h1 h2)]
      exact Nat.le_refl _
    · rw [ind_neg h2]; simp
  · rw [ind_neg h1]; simp

theorem zip_max_le : ∀ (a b : List Nat), a.length = b.length → (∀ i, i < a.length → nth a i ≤ nth b i) →
    List.zipWith max a b = b ∧ List.zipWith min a b = a
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hl, h => by
    have h0 : x ≤ y := h 0 (by simp)
    obtain ⟨e1, e2⟩ := zip_max_le xs ys (by simpa using hl) (fun i hi => h (i + 1) (by simp; omega))
    simp only [List.zipWith_cons_cons, e1, e2, Nat.max_eq_right h0, Nat.min_eq_left h0]
    simp

/-- **lema:dominancia** (TP2 form): if `a ≤ b` coordinatewise and `t < t'`, then
`N(a,t') N(b,t) ≤ N(a,t) N(b,t')`. -/
theorem dominancia (r : Nat → Nat → Bool) (n K : Nat) (a b : List Nat) (hab : a.length = b.length)
    (hle : ∀ i, i < a.length → nth a i ≤ nth b i) {t t' : Nat} (htt : t < t') :
    N r n K (a ++ [t']) * N r n K (b ++ [t]) ≤ N r n K (a ++ [t]) * N r n K (b ++ [t']) := by
  have hm := marginales r n K (a ++ [t']) (b ++ [t]) (by simp [hab])
  obtain ⟨e1, e2⟩ := zip_max_le a b hab hle
  rw [List.zipWith_append hab, List.zipWith_append hab, e1, e2] at hm
  have e3 : List.zipWith max [t'] [t] = [t'] := by simp [Nat.max_eq_left (Nat.le_of_lt htt)]
  have e4 : List.zipWith min [t'] [t] = [t] := by simp [Nat.min_eq_right (Nat.le_of_lt htt)]
  rw [e3, e4] at hm
  rw [Nat.mul_comm (N r n K (a ++ [t]))]; exact hm

/-! ## 4. Quantiles (copied from `ShuffleCorrelation2.lean`) and their fibres -/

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

/-- TP2 weights give ordered distribution functions (`cdf_dom`). -/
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

theorem firstAux_spec (p : Nat → Bool) : ∀ n t, firstAux p t n < t + n → p (firstAux p t n) = true
  | 0, t, h => by simp [firstAux] at h
  | n + 1, t, h => by
    by_cases hp : p t = true
    · simp only [firstAux, hp, ite_true]
    · have hp0 : p t = false := by simpa using hp
      simp only [firstAux, hp0, Bool.false_eq_true, ite_false] at h ⊢
      exact firstAux_spec p n (t + 1) (by omega)

/-- The least `t < K` with `r · ∑_{s<K} A ≤ d · ∑_{s≤t} A` (`K` if none): the quantile
of level `r/d` of the law with weights `A`. -/
def quant (A : Nat → Nat) (K r d : Nat) : Nat :=
  firstAux (fun t => decide (r * sumTo A K ≤ d * sumTo A (t + 1))) 0 K

theorem quant_le_of (A : Nat → Nat) (K r d t : Nat) (ht : t < K)
    (h : r * sumTo A K ≤ d * sumTo A (t + 1)) : quant A K r d ≤ t :=
  firstAux_le _ K 0 t (Nat.zero_le t) (by omega) (by simpa using h)

theorem quant_spec (A : Nat → Nat) (K r d : Nat) (h : quant A K r d < K) :
    r * sumTo A K ≤ d * sumTo A (quant A K r d + 1) := by
  have := firstAux_spec (fun t => decide (r * sumTo A K ≤ d * sumTo A (t + 1))) K 0 (by unfold quant at h; omega)
  simpa [quant] using this

theorem quant_mono_level (A : Nat → Nat) (K r r' d : Nat) (hr : r ≤ r') :
    quant A K r d ≤ quant A K r' d := by
  unfold quant
  apply firstAux_anti
  intro t _ _ ht
  have ht' : r' * sumTo A K ≤ d * sumTo A (t + 1) := by simpa using ht
  have : r * sumTo A K ≤ r' * sumTo A K := Nat.mul_le_mul_right _ hr
  simpa using Nat.le_trans this ht'

theorem quant_mono_dist (A B : Nat → Nat) (K r d : Nat) (hB : 0 < sumTo B K)
    (hdom : ∀ s, s ≤ K → sumTo B s * sumTo A K ≤ sumTo A s * sumTo B K) :
    quant A K r d ≤ quant B K r d := by
  unfold quant
  apply firstAux_anti
  intro t _ htK ht
  have hB' : r * sumTo B K ≤ d * sumTo B (t + 1) := by simpa using ht
  have hd := hdom (t + 1) (by omega)
  have e1 : r * sumTo A K * sumTo B K ≤ d * sumTo B (t + 1) * sumTo A K := by
    rw [Nat.mul_assoc, Nat.mul_comm (sumTo A K), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hB'
  have e2 : d * sumTo B (t + 1) * sumTo A K ≤ d * sumTo A (t + 1) * sumTo B K := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans e1 e2) hB
  simpa using this

theorem quant_lt (A : Nat → Nat) (K ρ d : Nat) (hρ : ρ < d) (hS : 0 < sumTo A K) :
    quant A K (ρ + 1) d < K := by
  have hK : 0 < K := by
    cases K with
    | zero => simp [sumTo] at hS
    | succ K => omega
  have := quant_le_of A K (ρ + 1) d (K - 1) (by omega)
    (by rw [show K - 1 + 1 = K by omega]; exact Nat.mul_le_mul_right _ (by omega))
  omega

/-- With `d = S e` (`S = ∑ A`), the level `(ρ+1)/d` has quantile `x` iff
`e F(x) ≤ ρ < e F(x+1)` (`F` the distribution function). -/
theorem quant_eq_iff (A : Nat → Nat) (K e x ρ : Nat) (hS : 0 < sumTo A K) (hx : x < K)
    (hρ : ρ < sumTo A K * e) :
    quant A K (ρ + 1) (sumTo A K * e) = x ↔ (e * sumTo A x ≤ ρ ∧ ρ < e * sumTo A (x + 1)) := by
  have hP : ∀ t, (ρ + 1) * sumTo A K ≤ sumTo A K * e * sumTo A (t + 1) ↔ ρ < e * sumTo A (t + 1) := by
    intro t; constructor
    · intro h
      have : (ρ + 1) * sumTo A K ≤ (e * sumTo A (t + 1)) * sumTo A K := by
        rw [Nat.mul_comm (e * _), ← Nat.mul_assoc]; exact h
      have := Nat.le_of_mul_le_mul_right this hS; omega
    · intro h
      calc (ρ + 1) * sumTo A K ≤ (e * sumTo A (t + 1)) * sumTo A K := Nat.mul_le_mul_right _ h
        _ = sumTo A K * e * sumTo A (t + 1) := by grind
  have hlt := quant_lt A K ρ _ hρ hS
  constructor
  · intro hq
    have hs := (hP _).mp (quant_spec A K _ _ hlt)
    rw [hq] at hs
    refine ⟨?_, hs⟩
    apply Nat.le_of_not_lt; intro hc
    cases x with
    | zero => simp [sumTo] at hc
    | succ y =>
      have := quant_le_of A K (ρ + 1) _ y (by omega) ((hP y).mpr hc)
      omega
  · rintro ⟨h1, h2⟩
    apply Nat.le_antisymm (quant_le_of A K (ρ + 1) _ x hx ((hP x).mpr h2))
    apply Nat.le_of_not_lt; intro hc
    have hs := (hP _).mp (quant_spec A K _ _ hlt)
    have : e * sumTo A (quant A K (ρ + 1) (sumTo A K * e) + 1) ≤ e * sumTo A x :=
      Nat.mul_le_mul_left _ (sumTo_mono_len A (by omega))
    omega

/-- **The fibres of the quantile map**: if `S = ∑ A > 0` divides `d = S e`, the level
`(ρ+1)/d`, `ρ < d`, has quantile `x` for exactly `e A(x)` values of `ρ`, i.e. a fraction
`A(x)/S`. -/
theorem quant_fiber (A : Nat → Nat) (K e x : Nat) (hS : 0 < sumTo A K) (hx : x < K) :
    sumTo (fun ρ => if quant A K (ρ + 1) (sumTo A K * e) = x then 1 else 0) (sumTo A K * e) *
      sumTo A K = sumTo A K * e * A x := by
  rw [sumTo_congr _ (g := fun ρ => if e * sumTo A x ≤ ρ ∧ ρ < e * sumTo A (x + 1) then 1 else 0)
    (fun ρ hρ => by
      have hiff := quant_eq_iff A K e x ρ hS hx hρ
      by_cases h : quant A K (ρ + 1) (sumTo A K * e) = x
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))])]
  rw [sumTo_interval]
  have h1 : e * sumTo A (x + 1) ≤ sumTo A K * e := by
    rw [Nat.mul_comm (sumTo A K)]; exact Nat.mul_le_mul_left _ (sumTo_mono_len A (by omega))
  have e1 : e * sumTo A (x + 1) = e * sumTo A x + e * A x := by simp only [sumTo]; rw [Nat.mul_add]
  rw [Nat.min_eq_right h1, Nat.min_eq_right (by omega), e1, Nat.add_sub_cancel_left]
  grind

/-! ## 5. lema:polorden and the lower bound `e(P) C(K,p) ≤ Ω_P(K)`

Copied from `ShuffleLimits.lean` (sections B, E, 7): `fact`, `choose`, and the bounds
`(K-s)^s ≤ C(K,s) s! ≤ K^s`. -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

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

theorem ind_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

/-- `injOn p f`: `f` is injective on `{0, …, p-1}`. -/
def injOn (p : Nat) (f : List Nat) : Prop := ∀ i, i < p → ∀ j, j < p → nth f i = nth f j → i = j

instance (p : Nat) (f : List Nat) : Decidable (injOn p f) := by unfold injOn; exact inferInstance

/-- **`e(P)`**: order-preserving injections `{0, …, p-1} → {0, …, p-1}`, i.e. bijections
`λ` with `λ i < λ j` whenever `r i j`, `i ≠ j`: the linear extensions of the order
generated by `r`. -/
def lin (r : Nat → Nat → Bool) (p : Nat) : Nat := bsum p p (fun f => ind (mono r p f ∧ injOn p f))

/-- Strictly increasing lists of length `p` with entries `< K`. -/
def SI (K p : Nat) : Nat := bsum K p (fun h => ind (h.Pairwise (· < ·)))

theorem hockey (p : Nat) : ∀ K, sumTo (fun t => choose t p) K = choose K (p + 1)
  | 0 => rfl
  | K + 1 => by simp only [sumTo]; rw [hockey p K, choose]; omega

theorem SI_eq : ∀ p K, SI K p = choose K p
  | 0, K => by simp [SI, bsum, ind, choose]
  | p + 1, K => by
    unfold SI; rw [bsum_last]
    rw [sumTo_congr K (g := fun t => choose t p) (fun t ht => ?_)]
    · exact hockey p K
    · rw [← SI_eq p t]; unfold SI
      rw [← bsum_restrict (Nat.le_of_lt ht)]
      apply bsum_congr; intro u _ _
      by_cases hx : ∀ x ∈ u, x < t
      · rw [if_pos hx]; apply ind_iff
        rw [List.pairwise_append]
        constructor
        · exact fun h => h.1
        · intro h; exact ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; exact hx a ha⟩
      · rw [if_neg hx, ind_neg]; intro hp; apply hx; intro x hx'
        exact (List.pairwise_append.mp hp).2.2 x hx' t (by simp)

theorem mem_filt {K p : Nat} {P : List Nat → Prop} [DecidablePred P] {u : List Nat} :
    u ∈ (boxes K p).filter (fun u => decide (P u)) ↔ (u.length = p ∧ ∀ x ∈ u, x < K) ∧ P u := by
  simp [List.mem_filter, mem_boxes]

theorem filt_nodup (K p : Nat) (P : List Nat → Prop) [DecidablePred P] :
    ((boxes K p).filter (fun u => decide (P u))).Nodup :=
  List.Pairwise.filter _ (boxes_nodup K p)

theorem nth_map (g : Nat → Nat) : ∀ (l : List Nat) (i : Nat), i < l.length → nth (l.map g) i = g (nth l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => nth_map g xs i (by simp at h; omega)

/-- **Lower bound** (`λ ↦ h ∘ λ`, `h` strictly increasing): `e(P) C(K,p) ≤ Ω_P(K)`. -/
theorem PL (r : Nat → Nat → Bool) (p K : Nat) : lin r p * SI K p ≤ Om r p K := by
  unfold lin SI Om
  rw [bsum_ind, bsum_ind, bsum_ind, ← length_pairsL]
  apply length_le_of_inj (fun x : List Nat × List Nat => x.1.map (nth x.2))
  · exact pairsL_nodup (filt_nodup _ _ _) (filt_nodup _ _ _)
  · intro x hx y hy hxy
    obtain ⟨⟨⟨hl1, hl2⟩, hl3, hl4⟩, ⟨hh1, hh2⟩, hh3⟩ := And.intro (mem_filt.mp (mem_pairsL.mp hx).1)
      (mem_filt.mp (mem_pairsL.mp hx).2)
    obtain ⟨⟨⟨hl1', hl2'⟩, hl3', hl4'⟩, ⟨hh1', hh2'⟩, hh3'⟩ := And.intro (mem_filt.mp (mem_pairsL.mp hy).1)
      (mem_filt.mp (mem_pairsL.mp hy).2)
    have hlt : ∀ i, i < p → nth x.1 i < p := fun i hi => hl2 _ (nth_mem _ _ (by omega))
    have hlt' : ∀ i, i < p → nth y.1 i < p := fun i hi => hl2' _ (nth_mem _ _ (by omega))
    have hv : ∀ i, i < p → nth x.2 (nth x.1 i) = nth y.2 (nth y.1 i) := by
      intro i hi
      have := congrArg (fun l => nth l i) hxy
      rwa [nth_map _ _ _ (by omega), nth_map _ _ _ (by omega)] at this
    have sub : ∀ (a b : List Nat × List Nat), a.1.length = p → (∀ i, i < p → nth a.1 i < p) →
        injOn p a.1 → a.2.length = p → (∀ i, i < p → nth b.1 i < p) → b.2.length = p →
        (∀ i, i < p → nth a.2 (nth a.1 i) = nth b.2 (nth b.1 i)) → ∀ z, z ∈ a.2 → z ∈ b.2 := by
      intro a b _ ha2 ha3 ha4 hb2 hb4 hab z hz
      obtain ⟨k, hk, rfl⟩ := mem_nth _ _ hz
      obtain ⟨i, hi, e⟩ := pigeon p (nth a.1) ha2 (fun i j hi hj e => ha3 i hi j hj e) k (by omega)
      rw [← e, hab i hi]; exact nth_mem _ _ (by rw [hb4]; exact hb2 i hi)
    have e2 : x.2 = y.2 := pairwise_eq _ _ hh3 hh3'
      (sub x y hl1 hlt hl4 hh1 hlt' hh1' hv) (sub y x hl1' hlt' hl4' hh1' hlt hh1 (fun i hi => (hv i hi).symm))
    have e1 : x.1 = y.1 := by
      apply ext_nth _ _ (by rw [hl1, hl1'])
      intro i hi
      rw [hl1] at hi
      have h1 := hv i hi; rw [← e2] at h1
      rcases Nat.lt_trichotomy (nth x.1 i) (nth y.1 i) with h | h | h
      · have := pairwise_nth_lt _ hh3 _ _ h (by rw [hh1]; exact hlt' i hi); omega
      · exact h
      · have := pairwise_nth_lt _ hh3 _ _ h (by rw [hh1]; exact hlt i hi); omega
    exact Prod.ext e1 e2
  · intro x hx
    obtain ⟨⟨⟨hl1, hl2⟩, hl3, _⟩, ⟨hh1, hh2⟩, hh3⟩ := And.intro (mem_filt.mp (mem_pairsL.mp hx).1)
      (mem_filt.mp (mem_pairsL.mp hx).2)
    apply mem_filt.mpr
    refine ⟨⟨by simp [hl1], fun z hz => ?_⟩, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
      exact hh2 _ (nth_mem _ _ (by rw [hh1]; exact hl2 k hk))
    · intro i hi j hj hr
      rw [nth_map _ _ _ (by omega), nth_map _ _ _ (by omega)]
      exact pairwise_nth_le _ hh3 _ _ (hl3 i hi j hj hr) (by rw [hh1]; exact hl2 _ (nth_mem _ _ (by omega)))

theorem PL_bound (r : Nat → Nat → Bool) (p K : Nat) : lin r p * (K - p) ^ p ≤ Om r p K * fact p :=
  calc lin r p * (K - p) ^ p ≤ lin r p * (choose K p * fact p) :=
        Nat.mul_le_mul_left _ (pow_le_choose_fact K p)
    _ = lin r p * SI K p * fact p := by rw [SI_eq, Nat.mul_assoc]
    _ ≤ Om r p K * fact p := Nat.mul_le_mul_right _ (PL r p K)

/-! ### lema:polorden: the exact expansion `Ω_P(K) = ∑_{s ≤ p} ē_s(P) C(K,s)` -/

/-- `σ` takes every value `< s` on `{0, …, p-1}`. -/
def surjOn (s p : Nat) (σ : List Nat) : Prop := ∀ k, k < s → ∃ i, i < p ∧ nth σ i = k

instance (s p : Nat) (σ : List Nat) : Decidable (surjOn s p σ) := by unfold surjOn; exact inferInstance

/-- `ē_s(P)`: order-preserving surjections `{0, …, p-1} → {0, …, s-1}`. -/
def ebar (r : Nat → Nat → Bool) (p s : Nat) : Nat := bsum s p (fun σ => ind (mono r p σ ∧ surjOn s p σ))

/-- A surjective self-map of `{0, …, p-1}` is injective. -/
theorem surj_inj (p : Nat) (g : Nat → Nat)
    (hs : ∀ k, k < p → ∃ i, i < p ∧ g i = k) : ∀ i j, i < p → j < p → g i = g j → i = j := by
  have hτ : ∀ k, k < p → ∃ i, i < p ∧ g i = k := hs
  let τ : Nat → Nat := fun k => if h : k < p then Classical.choose (hτ k h) else 0
  have hτ1 : ∀ k, k < p → τ k < p ∧ g (τ k) = k := fun k hk => by
    simp only [τ, dif_pos hk]; exact Classical.choose_spec (hτ k hk)
  have hτs := pigeon p τ (fun k hk => (hτ1 k hk).1)
    (fun k k' hk hk' e => by rw [← (hτ1 k hk).2, ← (hτ1 k' hk').2, e])
  intro i j hi hj e
  obtain ⟨k, hk, rfl⟩ := hτs i hi
  obtain ⟨k', hk', rfl⟩ := hτs j hj
  rw [(hτ1 k hk).2, (hτ1 k' hk').2] at e
  rw [e]

/-- The top coefficient is the number of linear extensions: `ē_p(P) = e(P)`. -/
theorem ebar_top (r : Nat → Nat → Bool) (p : Nat) : ebar r p p = lin r p := by
  unfold ebar lin; apply bsum_congr; intro σ hl hx
  have hlt : ∀ i, i < p → nth σ i < p := fun i hi => hx _ (nth_mem σ i (by omega))
  apply ind_iff; constructor
  · rintro ⟨hm, hs⟩
    exact ⟨hm, fun i hi j hj e => surj_inj p (nth σ) hs i j hi hj e⟩
  · rintro ⟨hm, hi⟩
    exact ⟨hm, fun k hk => pigeon p (nth σ) hlt (fun i j hi' hj e => hi i hi' j hj e) k hk⟩

/-- Number of values of `g` below `x`. -/
def below (g : List Nat) (x : Nat) : Nat := sumTo (fun v => ind (v ∈ g)) x

/-- The image of `g` in `{0, …, K-1}`, increasing. -/
def image (K : Nat) (g : List Nat) : List Nat := (List.range K).filter (fun v => decide (v ∈ g))

theorem length_image (K : Nat) (g : List Nat) : (image K g).length = below g K := by
  unfold image below; rw [← lsum_ind (fun v => v ∈ g), lsum_range]

theorem image_succ (K : Nat) (g : List Nat) :
    image (K + 1) g = image K g ++ (if K ∈ g then [K] else []) := by
  unfold image; rw [List.range_succ, List.filter_append]
  by_cases h : K ∈ g <;> simp [h]

theorem mem_image {K : Nat} {g : List Nat} {v : Nat} : v ∈ image K g ↔ v < K ∧ v ∈ g := by
  simp [image, List.mem_filter, List.mem_range]

theorem image_pairwise (K : Nat) (g : List Nat) : (image K g).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem below_lt (g : List Nat) {z y : Nat} (hz : z ∈ g) (hzy : z < y) : below g z < below g y := by
  have : below g (z + 1) = below g z + 1 := by simp [below, sumTo, ind, hz]
  have := sumTo_mono_len (fun v => ind (v ∈ g)) (show z + 1 ≤ y by omega)
  unfold below at *; omega

theorem nth_image_below (g : List Nat) : ∀ K z, z ∈ g → z < K → nth (image K g) (below g z) = z
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, z, hzg, hz => by
    rw [image_succ]
    by_cases hzK : z < K
    · rw [nth_append_lt _ _ _ (by rw [length_image]; exact below_lt g hzg hzK)]
      exact nth_image_below g K z hzg hzK
    · have e : z = K := by omega
      subst e
      rw [if_pos hzg, ← length_image, show (image z g).length = (image z g).length + 0 from rfl,
        nth_append_len]; rfl

theorem below_nth_image (g : List Nat) : ∀ K k, k < (image K g).length → below g (nth (image K g) k) = k
  | 0, _, h => by simp [image] at h
  | K + 1, k, hk => by
    rw [image_succ] at hk ⊢
    by_cases hK : K ∈ g
    · rw [if_pos hK] at hk ⊢
      by_cases hk' : k < (image K g).length
      · rw [nth_append_lt _ _ _ hk']; exact below_nth_image g K k hk'
      · have e : k = (image K g).length + 0 := by simp at hk; omega
        rw [e, nth_append_len]; show below g K = _; rw [← length_image]; rfl
    · rw [if_neg hK, List.append_nil] at hk ⊢; exact below_nth_image g K k hk

theorem lsum_one {α : Type} : ∀ (l : List α), lsum l (fun _ => 1) = l.length
  | [] => rfl
  | _ :: xs => by simp only [lsum, List.length_cons]; rw [lsum_one xs]; omega

/-- **Lemma `lema:polorden`**: `Ω_P(K) = ∑_{s ≤ p} ē_s(P) C(K,s)`, by `g ↔ (σ, h)`,
`g = h ∘ σ`, with `h` the increasing enumeration of the image of `g` and `σ` the
order-preserving surjection onto `{0, …, s-1}`. -/
theorem polorden (r : Nat → Nat → Bool) (p K : Nat) :
    Om r p K = sumTo (fun s => ebar r p s * choose K s) (p + 1) := by
  let Sf : Nat → List (List Nat) := fun s => (boxes s p).filter (fun σ => decide (mono r p σ ∧ surjOn s p σ))
  let Hf : Nat → List (List Nat) := fun s => (boxes K s).filter (fun h => decide (h.Pairwise (· < ·)))
  let D := (List.range (p + 1)).flatMap (fun s => pairsL (Sf s) (Hf s))
  have hmemD : ∀ x : List Nat × List Nat, x ∈ D ↔ ∃ s, s < p + 1 ∧ x.1 ∈ Sf s ∧ x.2 ∈ Hf s := by
    intro x; simp only [D, List.mem_flatMap, List.mem_range, mem_pairsL]
  have hD : D.length = sumTo (fun s => ebar r p s * choose K s) (p + 1) := by
    rw [← lsum_one, lsum_flatMap, lsum_range]
    apply sumTo_congr; intro s _
    rw [lsum_one, length_pairsL, ← SI_eq, ebar, SI, bsum_ind, bsum_ind]
  have hDnd : D.Nodup := by
    apply nodup_flatMap_of List.nodup_range
    · intro s _; exact pairsL_nodup (filt_nodup _ _ _) (filt_nodup _ _ _)
    · intro s _ s' _ hne z hz hz'
      have h1 := (mem_filt.mp (mem_pairsL.mp hz).2).1.1
      have h2 := (mem_filt.mp (mem_pairsL.mp hz').2).1.1
      exact hne (h1.symm.trans h2)
  have hOm : Om r p K = ((boxes K p).filter (fun u => decide (mono r p u))).length := by
    unfold Om; rw [bsum_ind]
  rw [hOm, ← hD]
  apply Nat.le_antisymm
  · -- `g ↦ (σ_g, image g)`
    apply length_le_of_inj (fun g => (tab (fun i => below g (nth g i)) p, image K g))
    · exact filt_nodup _ _ _
    · intro g hg g' hg' e
      obtain ⟨⟨hl, hx⟩, _⟩ := mem_filt.mp hg
      obtain ⟨⟨hl', hx'⟩, _⟩ := mem_filt.mp hg'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      apply ext_nth _ _ (by rw [hl, hl'])
      intro i hi; rw [hl] at hi
      have k1 := nth_image_below g K (nth g i) (nth_mem g i (by omega)) (hx _ (nth_mem g i (by omega)))
      have k2 := nth_image_below g' K (nth g' i) (nth_mem g' i (by omega)) (hx' _ (nth_mem g' i (by omega)))
      have k3 := congrArg (fun l => nth l i) e1
      simp only [nth_tab _ _ _ hi] at k3
      rw [← k1, ← k2, k3, e2]
    · intro g hg
      obtain ⟨⟨hl, hx⟩, hm⟩ := mem_filt.mp hg
      apply (hmemD _).mpr
      have hs : (image K g).length ≤ p := by
        rw [← hl]
        apply length_le_of_inj id _ _ (List.Pairwise.imp Nat.ne_of_lt (image_pairwise K g))
          (fun _ _ _ _ e => e) (fun v hv => (mem_image.mp hv).2)
      refine ⟨(image K g).length, by omega, ?_, ?_⟩
      · apply mem_filt.mpr
        refine ⟨⟨length_tab _ _, fun z hz => ?_⟩, ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := mem_tab _ _ _ hz
          rw [length_image]
          exact below_lt g (nth_mem g i (by omega)) (hx _ (nth_mem g i (by omega)))
        · intro i hi j hj hr
          simp only [nth_tab _ _ _ hi, nth_tab _ _ _ hj]
          exact sumTo_mono_len _ (hm i hi j hj hr)
        · intro k hk
          have hz : nth (image K g) k ∈ image K g := nth_mem _ _ hk
          obtain ⟨i, hi, he⟩ := mem_nth g _ (mem_image.mp hz).2
          refine ⟨i, by omega, ?_⟩
          rw [nth_tab _ _ _ (by omega), he]; exact below_nth_image g K k hk
      · apply mem_filt.mpr
        refine ⟨⟨rfl, fun z hz => (mem_image.mp hz).1⟩, image_pairwise K g⟩
  · -- `(σ, h) ↦ h ∘ σ`
    apply length_le_of_inj (fun x : List Nat × List Nat => x.1.map (nth x.2)) D _ hDnd
    · intro x hx y hy hxy
      obtain ⟨s, _, hxs, hxh⟩ := (hmemD x).mp hx
      obtain ⟨s', _, hys, hyh⟩ := (hmemD y).mp hy
      obtain ⟨⟨hl1, hl2⟩, _, hl4⟩ := mem_filt.mp hxs
      obtain ⟨⟨hh1, _⟩, hh3⟩ := mem_filt.mp hxh
      obtain ⟨⟨hl1', hl2'⟩, _, hl4'⟩ := mem_filt.mp hys
      obtain ⟨⟨hh1', _⟩, hh3'⟩ := mem_filt.mp hyh
      have hlt : ∀ i, i < p → nth x.1 i < s := fun i hi => hl2 _ (nth_mem _ _ (by omega))
      have hlt' : ∀ i, i < p → nth y.1 i < s' := fun i hi => hl2' _ (nth_mem _ _ (by omega))
      have hv : ∀ i, i < p → nth x.2 (nth x.1 i) = nth y.2 (nth y.1 i) := by
        intro i hi
        have := congrArg (fun l => nth l i) hxy
        rwa [nth_map _ _ _ (by omega), nth_map _ _ _ (by omega)] at this
      have sub : ∀ (a b : List Nat × List Nat) (sa sb : Nat), a.2.length = sa → surjOn sa p a.1 →
          (∀ i, i < p → nth b.1 i < sb) → b.2.length = sb →
          (∀ i, i < p → nth a.2 (nth a.1 i) = nth b.2 (nth b.1 i)) → ∀ z, z ∈ a.2 → z ∈ b.2 := by
        intro a b sa sb ha1 ha2 hb1 hb2 hab z hz
        obtain ⟨k, hk, rfl⟩ := mem_nth _ _ hz
        obtain ⟨i, hi, e⟩ := ha2 k (by omega)
        rw [← e, hab i hi]; exact nth_mem _ _ (by rw [hb2]; exact hb1 i hi)
      have e2 : x.2 = y.2 := pairwise_eq _ _ hh3 hh3'
        (sub x y s s' hh1 hl4 hlt' hh1' hv) (sub y x s' s hh1' hl4' hlt hh1 (fun i hi => (hv i hi).symm))
      have hss : s = s' := by rw [← hh1, ← hh1', e2]
      subst hss
      have e1 : x.1 = y.1 := by
        apply ext_nth _ _ (by rw [hl1, hl1'])
        intro i hi
        rw [hl1] at hi
        have h1 := hv i hi; rw [← e2] at h1
        rcases Nat.lt_trichotomy (nth x.1 i) (nth y.1 i) with h | h | h
        · have := pairwise_nth_lt _ hh3 _ _ h (by rw [hh1]; exact hlt' i hi); omega
        · exact h
        · have := pairwise_nth_lt _ hh3 _ _ h (by rw [hh1]; exact hlt i hi); omega
      exact Prod.ext e1 e2
    · intro x hx
      obtain ⟨s, _, hxs, hxh⟩ := (hmemD x).mp hx
      obtain ⟨⟨hl1, hl2⟩, hl3, _⟩ := mem_filt.mp hxs
      obtain ⟨⟨hh1, hh2⟩, hh3⟩ := mem_filt.mp hxh
      apply mem_filt.mpr
      refine ⟨⟨by simp [hl1], fun z hz => ?_⟩, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
        exact hh2 _ (nth_mem _ _ (by rw [hh1]; exact hl2 k hk))
      · intro i hi j hj hr
        rw [nth_map _ _ _ (by omega), nth_map _ _ _ (by omega)]
        exact pairwise_nth_le _ hh3 _ _ (hl3 i hi j hj hr) (by rw [hh1]; exact hl2 _ (nth_mem _ _ (by omega)))

/-! ## 6. Limits (copied from `ShuffleLimits.lean`, section 7) -/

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

/-- The limit `d → ∞` along multiples of `M`: if `U (Mc - m)^m ≤ V (Mc)^m` for all
`c ≥ 1`, then `U ≤ V`. -/
theorem lim_d (U V M m : Nat) (hM : 0 < M)
    (h : ∀ c, 1 ≤ c → U * (M * c - m) ^ m ≤ V * (M * c) ^ m) : U ≤ V := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; have := h 1 (Nat.le_refl 1); simpa using this
  · apply lead_le (n := m) (W := 0) hm
    intro L hL
    have h1 := h (L + m) (by omega)
    have h2 : M * L ≤ M * (L + m) - m := by
      have : m ≤ M * m := Nat.le_mul_of_pos_left m hM
      rw [Nat.mul_add]; omega
    have h3 : M ^ m * (U * L ^ m) ≤ M ^ m * (V * (L + m) ^ m) := by
      calc M ^ m * (U * L ^ m) = U * (M * L) ^ m := by rw [Nat.mul_pow]; ac_rfl
        _ ≤ U * (M * (L + m) - m) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 m)
        _ ≤ V * (M * (L + m)) ^ m := h1
        _ = M ^ m * (V * (L + m) ^ m) := by rw [Nat.mul_pow]; ac_rfl
    have := Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hM)
    simpa using this

/-! ## 7. The one-column step: the monotone quantile coupling

For one column (one coordinate of all rows `q ∈ Q`) with weights `w q`
stochastically increasing along `Q`, the levels `ρ_q ∈ {0, …, d-1}` (standing for
`(ρ_q+1)/d`) are pushed to `quant (w q) K (ρ_q+1) d`; monotone levels go to monotone
values (`quant_mono_level`, `quant_mono_dist`), each value `t` has `d w_q(t)/W_q`
preimages (`quant_fiber`), and `#(monotone levels) = Ω_Q(d) ≥ e(Q) C(d,m)`.
Letting `d → ∞` gives `e(Q) ∏ W_q ≤ m! ∑_{c monotone} ∏ w_q(c_q)`. -/

def mapI (φ : Nat → Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => φ 0 x :: mapI (fun q => φ (q + 1)) xs

def prodI (w : Nat → Nat → Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => w 0 x * prodI (fun q => w (q + 1)) xs

theorem nth_mapI : ∀ (φ : Nat → Nat → Nat) (l : List Nat) (i : Nat), i < l.length →
    nth (mapI φ l) i = φ i (nth l i)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, 0, _ => rfl
  | φ, _ :: xs, i + 1, h => nth_mapI (fun q => φ (q + 1)) xs i (by simp at h; omega)

theorem prodI_eq : ∀ (w : Nat → Nat → Nat) (c : List Nat),
    prodI w c = prodF (fun q => w q (nth c q)) c.length
  | _, [] => rfl
  | w, x :: xs => by
    simp only [prodI, prodF, List.length_cons]
    rw [prodI_eq (fun q => w (q + 1)) xs]; rfl

/-- `#{ρ < d : φ q ρ = t}`. -/
def cnt (φ : Nat → Nat → Nat) (d q t : Nat) : Nat := sumTo (fun ρ => if φ q ρ = t then 1 else 0) d

theorem push1 (φ : Nat → Nat) (H : Nat → Nat) (K : Nat) : ∀ d, (∀ ρ, ρ < d → φ ρ < K) →
    sumTo (fun ρ => H (φ ρ)) d = sumTo (fun t => H t * sumTo (fun ρ => if φ ρ = t then 1 else 0) d) K
  | 0, _ => (sumTo_zero _ K (fun t _ => by simp [sumTo])).symm
  | d + 1, h => by
    simp only [sumTo]
    rw [push1 φ H K d (fun ρ hρ => h ρ (by omega))]
    rw [sumTo_congr K (g := fun t => H t * sumTo (fun ρ => if φ ρ = t then 1 else 0) d +
      H t * if φ d = t then 1 else 0) (fun t _ => Nat.mul_add _ _ _), sumTo_add,
      sumTo_single H K (h d (by omega))]

/-- **Pushforward along a coordinatewise map.** -/
theorem pushforward (K d : Nat) : ∀ (m : Nat) (φ : Nat → Nat → Nat) (F : List Nat → Nat),
    (∀ q, q < m → ∀ ρ, ρ < d → φ q ρ < K) →
    bsum d m (fun ρ => F (mapI φ ρ)) = bsum K m (fun c => F c * prodI (cnt φ d) c)
  | 0, _, F, _ => by simp [bsum, mapI, prodI]
  | m + 1, φ, F, h => by
    simp only [bsum, mapI, prodI]
    rw [sumTo_congr d (g := fun ρ => bsum K m (fun c => F (φ 0 ρ :: c) *
      prodI (cnt (fun q => φ (q + 1)) d) c))
      (fun ρ _ => pushforward K d m (fun q => φ (q + 1)) (fun c => F (φ 0 ρ :: c))
        (fun q hq ρ hρ => h (q + 1) (by omega) ρ hρ))]
    rw [push1 (φ 0) (fun t => bsum K m (fun c => F (t :: c) * prodI (cnt (fun q => φ (q + 1)) d) c))
      K d (h 0 (by omega))]
    apply sumTo_congr; intro t _
    rw [bsum_mul]; apply bsum_congr; intro c _ _
    show F (t :: c) * prodI (cnt (fun q => φ (q + 1)) d) c * cnt φ d 0 t =
      F (t :: c) * (cnt φ d 0 t * prodI (cnt (fun q => φ (q + 1)) d) c)
    ac_rfl

theorem prodI_fiber (d : Nat) : ∀ (c : List Nat) (a b : Nat → Nat → Nat) (W : Nat → Nat),
    (∀ q, q < c.length → a q (nth c q) * W q = d * b q (nth c q)) →
    prodI a c * prodF W c.length = d ^ c.length * prodI b c
  | [], _, _, _, _ => by simp [prodI, prodF]
  | x :: xs, a, b, W, h => by
    simp only [prodI, prodF, List.length_cons]
    have h0 : a 0 x * W 0 = d * b 0 x := h 0 (by simp)
    have ih := prodI_fiber d xs (fun q => a (q + 1)) (fun q => b (q + 1)) (fun q => W (q + 1))
      (fun q hq => h (q + 1) (by simp; omega))
    calc a 0 x * prodI (fun q => a (q + 1)) xs * (W 0 * prodF (fun i => W (i + 1)) xs.length)
        = (a 0 x * W 0) * (prodI (fun q => a (q + 1)) xs * prodF (fun i => W (i + 1)) xs.length) := by
          ac_rfl
      _ = (d * b 0 x) * (d ^ xs.length * prodI (fun q => b (q + 1)) xs) := by rw [h0, ih]
      _ = d ^ (xs.length + 1) * (b 0 x * prodI (fun q => b (q + 1)) xs) := by
          rw [Nat.pow_succ]; ac_rfl

/-- **The one-column inequality** (the case `n = 1` of the theorem, for weights
stochastically increasing along `Q`):
`e(Q) ∏_q W_q ≤ m! ∑_{c : Q → [K] monotone} ∏_q w_q(c_q)`, `W_q = ∑_t w_q(t)`. -/
theorem col_step (rQ : Nat → Nat → Bool) (m K : Nat) (w : Nat → Nat → Nat)
    (hdom : ∀ q, q < m → ∀ q', q' < m → rQ q q' = true → ∀ s, s ≤ K →
      sumTo (w q') s * sumTo (w q) K ≤ sumTo (w q) s * sumTo (w q') K) :
    lin rQ m * prodF (fun q => sumTo (w q) K) m ≤
      fact m * bsum K m (fun c => ind (mono rQ m c) * prodI w c) := by
  by_cases h0 : ∃ q, q < m ∧ sumTo (w q) K = 0
  · obtain ⟨q, hq, hz⟩ := h0
    rw [prodF_eq_zero m q hq hz, Nat.mul_zero]; exact Nat.zero_le _
  · have hW : ∀ q, q < m → 0 < sumTo (w q) K := fun q hq =>
      Nat.pos_of_ne_zero (fun hz => h0 ⟨q, hq, hz⟩)
    have hM : 0 < prodF (fun q => sumTo (w q) K) m := prodF_pos m hW
    apply lim_d _ _ _ m hM
    intro c _
    have hdiv : ∀ q, q < m → ∃ e, prodF (fun q => sumTo (w q) K) m * c = sumTo (w q) K * e := by
      intro q hq
      obtain ⟨e, he⟩ := dvd_prodF m (f := fun q => sumTo (w q) K) q hq
      exact ⟨e * c, by rw [he, Nat.mul_assoc]⟩
    generalize prodF (fun q => sumTo (w q) K) m * c = d at hdiv ⊢
    have hφ : ∀ q, q < m → ∀ ρ, ρ < d → (fun q ρ => quant (w q) K (ρ + 1) d) q ρ < K :=
      fun q hq ρ hρ => quant_lt (w q) K ρ d hρ (hW q hq)
    -- monotone levels go to monotone columns
    have step1 : Om rQ m d ≤ bsum d m (fun ρ => ind (mono rQ m (mapI (fun q ρ => quant (w q) K (ρ + 1) d) ρ))) := by
      apply bsum_le; intro ρ hl _; apply ind_mono; intro hmono q hq q' hq' hr
      rw [nth_mapI _ _ q (by omega), nth_mapI _ _ q' (by omega)]
      calc quant (w q) K (nth ρ q + 1) d ≤ quant (w q) K (nth ρ q' + 1) d :=
            quant_mono_level _ _ _ _ _ (by have := hmono q hq q' hq' hr; omega)
        _ ≤ quant (w q') K (nth ρ q' + 1) d :=
            quant_mono_dist _ _ _ _ _ (hW q' hq') (hdom q hq q' hq' hr)
    rw [pushforward K d m _ (fun c => ind (mono rQ m c)) hφ] at step1
    -- the fibres
    have step3 : bsum K m (fun c => ind (mono rQ m c) * prodI (cnt (fun q ρ => quant (w q) K (ρ + 1) d) d) c) *
        prodF (fun q => sumTo (w q) K) m = d ^ m * bsum K m (fun c => ind (mono rQ m c) * prodI w c) := by
      rw [bsum_mul, Nat.mul_comm (d ^ m), bsum_mul]
      apply bsum_congr; intro c hl hx
      have hf := prodI_fiber d c (cnt (fun q ρ => quant (w q) K (ρ + 1) d) d) w (fun q => sumTo (w q) K)
        (fun q hq => by
          obtain ⟨e, he⟩ := hdiv q (by omega)
          unfold cnt; rw [he]
          exact quant_fiber (w q) K e (nth c q) (hW q (by omega)) (hx _ (nth_mem c q hq)))
      rw [hl] at hf
      rw [Nat.mul_assoc, hf]; ac_rfl
    have step4 := PL_bound rQ m d
    calc lin rQ m * prodF (fun q => sumTo (w q) K) m * (d - m) ^ m
        = lin rQ m * (d - m) ^ m * prodF (fun q => sumTo (w q) K) m := by ac_rfl
      _ ≤ Om rQ m d * fact m * prodF (fun q => sumTo (w q) K) m := Nat.mul_le_mul_right _ step4
      _ = fact m * (Om rQ m d * prodF (fun q => sumTo (w q) K) m) := by ac_rfl
      _ ≤ fact m * (bsum K m (fun c => ind (mono rQ m c) *
            prodI (cnt (fun q ρ => quant (w q) K (ρ + 1) d) d) c) * prodF (fun q => sumTo (w q) K) m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ step1)
      _ = fact m * bsum K m (fun c => ind (mono rQ m c) * prodI w c) * d ^ m := by rw [step3]; ac_rfl

/-! ## 8. teo:correlacion2disc

`X` is `{0, …, n-1}` with a relation `rX`, `Q` is `{0, …, m-1}` with `rQ`, and
`X × Q` is `{0, …, nm-1}` with `i = x m + q ↔ (x, q)` and the product relation
`prodRel m rX rQ` (`x = x'` and `rQ q q'`, or `q = q'` and `rX x x'`), which generates the
product order. A map `f` on `X × Q` is a list of `n` consecutive blocks of length `m`
(the columns `q ↦ f(x, q)`); `rowk m k q p` is the row `x ↦ f(x, q)` of the first `k`
blocks `p`. The proof adds one column at a time (`col_step`), with the weights
`w_q(t) = N_X(row_q ++ [t])`, which are stochastically increasing along `Q` by
`dominancia` and `cdf_dom` because the columns already placed are monotone. -/

def prodRel (m : Nat) (rX rQ : Nat → Nat → Bool) (i j : Nat) : Bool :=
  (decide (i / m = j / m) && rQ (i % m) (j % m)) || (decide (i % m = j % m) && rX (i / m) (j / m))

def rowk (m k q : Nat) (p : List Nat) : List Nat := tab (fun x => nth p (x * m + q)) k

/-- The first `k` blocks (columns) of `p` are `rQ`-monotone. -/
def colsOK (rQ : Nat → Nat → Bool) (m k : Nat) (p : List Nat) : Prop :=
  ∀ x, x < k → ∀ q, q < m → ∀ q', q' < m → rQ q q' = true → nth p (x * m + q) ≤ nth p (x * m + q')

theorem lt_block {x k m q : Nat} (hx : x < k) (hq : q < m) : x * m + q < k * m := by
  have : (x + 1) * m ≤ k * m := Nat.mul_le_mul_right _ hx
  rw [Nat.succ_mul] at this; omega

theorem rowk_succ (m k q : Nat) (p c : List Nat) (hp : p.length = k * m) (hq : q < m) :
    rowk m (k + 1) q (p ++ c) = rowk m k q p ++ [nth c q] := by
  unfold rowk; rw [tab_succ]
  rw [tab_congr k (g := fun x => nth p (x * m + q))
    (fun x hx => nth_append_lt p c _ (by rw [hp]; exact lt_block hx hq))]
  rw [show k * m + q = p.length + q by rw [hp], nth_append_len]

theorem colsOK_succ (rQ : Nat → Nat → Bool) (m k : Nat) (p c : List Nat) (hp : p.length = k * m)
    (hpk : colsOK rQ m k p) (hc : mono rQ m c) : colsOK rQ m (k + 1) (p ++ c) := by
  intro x hx q hq q' hq' hr
  by_cases hxk : x < k
  · rw [nth_append_lt _ _ _ (by rw [hp]; exact lt_block hxk hq),
      nth_append_lt _ _ _ (by rw [hp]; exact lt_block hxk hq')]
    exact hpk x hxk q hq q' hq' hr
  · have : x = k := by omega
    subst this
    rw [show x * m + q = p.length + q by rw [hp], show x * m + q' = p.length + q' by rw [hp],
      nth_append_len, nth_append_len]
    exact hc q hq q' hq' hr

/-- A map on `X × Q` is order-preserving iff its rows and its columns are. (One direction.) -/
theorem prod_mono (rX rQ : Nat → Nat → Bool) (n m : Nat) (p : List Nat)
    (hrows : ∀ q, q < m → mono rX n (rowk m n q p)) (hcols : colsOK rQ m n p) :
    mono (prodRel m rX rQ) (n * m) p := by
  intro i hi j hj hr
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hi
    · exact h
  have ei := Nat.div_add_mod' i m
  have ej := Nat.div_add_mod' j m
  have hxi : i / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have hxj : j / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hj
  have hqi := Nat.mod_lt i hm
  have hqj := Nat.mod_lt j hm
  simp only [prodRel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hcols (i / m) hxi (i % m) hqi (j % m) hqj h2
    rw [ei] at this; rw [h1, ej] at this; exact this
  · have := hrows (i % m) hqi (i / m) hxi (j / m) hxj h2
    rw [rowk, nth_tab _ _ _ hxi, nth_tab _ _ _ hxj] at this
    rw [ei] at this; rw [h1, ej] at this; exact this

/-- The induction over the columns still to be placed. -/
theorem main_ind (rX rQ : Nat → Nat → Bool) (n m K : Nat) : ∀ (j k : Nat) (p : List Nat),
    k + j = n → p.length = k * m → colsOK rQ m k p →
    lin rQ m ^ j * prodF (fun q => N rX n K (rowk m k q p)) m ≤
      fact m ^ j * bsum K (j * m) (fun f => ind (mono (prodRel m rX rQ) (n * m) (p ++ f)))
  | 0, k, p, hk, _, hc => by
    have hkn : k = n := by omega
    subst hkn
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_mul, bsum, List.append_nil]
    have hlen : ∀ q, (rowk m k q p).length = k := fun q => length_tab k _
    by_cases h : ∃ q, q < m ∧ ¬ mono rX k (rowk m k q p)
    · obtain ⟨q, hq, hn⟩ := h
      rw [prodF_eq_zero m q hq (by rw [N_full _ _ _ _ (hlen q), ind_neg hn])]; exact Nat.zero_le _
    · have hall : ∀ q, q < m → mono rX k (rowk m k q p) := fun q hq =>
        Classical.byContradiction (fun hn => h ⟨q, hq, hn⟩)
      rw [prodF_congr m (g := fun _ => 1) (fun q hq => by rw [N_full _ _ _ _ (hlen q), ind_pos (hall q hq)]),
        prodF_const, Nat.one_pow, ind_pos (prod_mono rX rQ k m p hall hc)]
      exact Nat.le_refl _
  | j + 1, k, p, hk, hp, hc => by
    have hlen : ∀ q, (rowk m k q p).length = k := fun q => length_tab k _
    have hstep := col_step rQ m K (fun q t => N rX n K (rowk m k q p ++ [t])) (by
      intro q hq q' hq' hr s hs
      apply cdf_dom _ _ _ s K hs
      intro t t' htt
      exact dominancia rX n K (rowk m k q p) (rowk m k q' p) (by rw [hlen, hlen])
        (fun x hx => by
          rw [hlen] at hx; rw [rowk, rowk, nth_tab _ _ _ hx, nth_tab _ _ _ hx]
          exact hc x hx q hq q' hq' hr) htt)
    rw [prodF_congr m (g := fun q => sumTo (fun t => N rX n K (rowk m k q p ++ [t])) K)
      (fun q _ => N_succ _ _ _ _ (by rw [hlen]; omega))]
    rw [show (j + 1) * m = m + j * m by rw [Nat.succ_mul, Nat.add_comm], bsum_append]
    have hcol : ∀ c, c.length = m → (∀ x ∈ c, x < K) →
        ind (mono rQ m c) * (lin rQ m ^ j * prodI (fun q t => N rX n K (rowk m k q p ++ [t])) c) ≤
          fact m ^ j * bsum K (j * m) (fun v => ind (mono (prodRel m rX rQ) (n * m) (p ++ (c ++ v)))) := by
      intro c hl _
      by_cases hcm : mono rQ m c
      · rw [ind_pos hcm, Nat.one_mul]
        have ih := main_ind rX rQ n m K j (k + 1) (p ++ c) (by omega)
          (by rw [List.length_append, hp, hl, Nat.succ_mul]) (colsOK_succ rQ m k p c hp hc hcm)
        rw [prodI_eq, hl, prodF_congr m (g := fun q => N rX n K (rowk m (k + 1) q (p ++ c)))
          (fun q hq => by rw [rowk_succ m k q p c hp hq])]
        simpa only [List.append_assoc] using ih
      · rw [ind_neg hcm, Nat.zero_mul]; exact Nat.zero_le _
    calc lin rQ m ^ (j + 1) * prodF (fun q => sumTo (fun t => N rX n K (rowk m k q p ++ [t])) K) m
        = lin rQ m ^ j * (lin rQ m * prodF (fun q => sumTo (fun t => N rX n K (rowk m k q p ++ [t])) K) m) := by
          rw [Nat.pow_succ]; ac_rfl
      _ ≤ lin rQ m ^ j * (fact m * bsum K m (fun c => ind (mono rQ m c) *
            prodI (fun q t => N rX n K (rowk m k q p ++ [t])) c)) := Nat.mul_le_mul_left _ hstep
      _ = fact m * bsum K m (fun c => ind (mono rQ m c) *
            (lin rQ m ^ j * prodI (fun q t => N rX n K (rowk m k q p ++ [t])) c)) := by
          rw [Nat.mul_left_comm, Nat.mul_comm (lin rQ m ^ j), bsum_mul]; congr 1; apply bsum_congr; intro c _ _; ac_rfl
      _ ≤ fact m * bsum K m (fun c => fact m ^ j *
            bsum K (j * m) (fun v => ind (mono (prodRel m rX rQ) (n * m) (p ++ (c ++ v))))) :=
          Nat.mul_le_mul_left _ (bsum_le m hcol)
      _ = fact m ^ (j + 1) * bsum K m (fun u => bsum K (j * m)
            (fun v => ind (mono (prodRel m rX rQ) (n * m) (p ++ (u ++ v))))) := by
          rw [bsum_congr m (G := fun c => bsum K (j * m)
            (fun v => ind (mono (prodRel m rX rQ) (n * m) (p ++ (c ++ v)))) * fact m ^ j)
            (fun c _ _ => Nat.mul_comm _ _), ← bsum_mul, Nat.pow_succ]; ac_rfl

/-- **Theorem `teo:correlacion2disc`**: for all relations `rX` on `{0, …, n-1}`,
`rQ` on `{0, …, m-1}` and all `K`,
`Ω_X(K)^m e(Q)^n ≤ Ω_{X×Q}(K) (m!)^n`. -/
theorem correlacion2disc (rX rQ : Nat → Nat → Bool) (n m K : Nat) :
    Om rX n K ^ m * lin rQ m ^ n ≤ Om (prodRel m rX rQ) (n * m) K * fact m ^ n := by
  have h := main_ind rX rQ n m K n 0 [] (by omega) (by simp)
    (fun x hx => absurd hx (Nat.not_lt_zero x))
  rw [prodF_congr m (g := fun _ => Om rX n K) (fun q _ => by rw [rowk, tab, N_nil]), prodF_const] at h
  rw [Nat.mul_comm (Om rX n K ^ m), Nat.mul_comm (Om _ _ _)]
  exact h

/-! ## 9. teo:correlacion2

`omegaPoly`, `sumTo_le_mul_pow`, `omegaPoly_bounds` and `correlacion2_of_discrete` are
copied from `ShuffleLimits.lean` (section 7; `sumR` there is `sumTo` here, with the same
definition). -/

/-- The polynomial `Ω(K) = ∑_{s ≤ p} c_s C(K,s)` (paper, Lemma `lema:polorden`,
with `c_s = ē_s(P)` and `c_p = e(P)`). -/
def omegaPoly (c : Nat → Nat) (p K : Nat) : Nat := sumTo (fun s => c s * choose K s) (p + 1)

theorem sumR_le_mul_pow (c : Nat → Nat) (p K : Nat) (hK : 1 ≤ K) : ∀ t, t ≤ p →
    sumTo (fun s => c s * choose K s) t * fact p ≤
      sumTo (fun s => c s * fact p) t * K ^ (p - 1)
  | 0, _ => by simp [sumTo]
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
    simp only [sumTo]
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add ih h2

/-- **`Ω_P(K)/K^p → e(P)/p!`, in ratio form** (from the expansion of Lemma
`lema:polorden`): for `K ≥ 1`,
`c_p (K-p)^p ≤ Ω(K) p! ≤ c_p K^p + C K^{p-1}` with `C = p! ∑_{s<p} c_s`. -/
theorem omegaPoly_bounds (c : Nat → Nat) (p K : Nat) (hK : 1 ≤ K) :
    c p * (K - p) ^ p ≤ omegaPoly c p K * fact p ∧
    omegaPoly c p K * fact p ≤ c p * K ^ p + sumTo (fun s => c s * fact p) p * K ^ (p - 1) := by
  constructor
  · unfold omegaPoly
    simp only [sumTo]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (pow_le_choose_fact K p)) (Nat.le_add_left _ _)
  · unfold omegaPoly
    simp only [sumTo]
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
    (C := sumTo (fun s => cP s * fact (n * m)) (n * m)) hn hm
    (fun K hK => (omegaPoly_bounds cP (n * m) K hK).2) (fun K => ?_) hdisc
  rcases Nat.eq_zero_or_pos K with h0 | h0
  · subst h0; rw [Nat.zero_sub, Nat.zero_pow hn, Nat.mul_zero]; exact Nat.zero_le _
  · exact (omegaPoly_bounds cX n K h0).1

/-- **Theorem `teo:correlacion2`**: for finite posets `X`, `Q` with `n, m ≥ 1`
elements (the orders generated by relations `rX` on `{0, …, n-1}` and `rQ` on
`{0, …, m-1}`; `X × Q` as in `prodRel`),
`e(X)^m e(Q)^n (nm)! ≤ e(X×Q) (m!)^n (n!)^m`, i.e.
`e(X×Q)/(nm)! ≥ (e(X)/n!)^m (e(Q)/m!)^n`. -/
theorem correlacion2 (rX rQ : Nat → Nat → Bool) (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    lin rX n ^ m * lin rQ m ^ n * fact (n * m) ≤
      lin (prodRel m rX rQ) (n * m) * fact m ^ n * fact n ^ m := by
  have h := correlacion2_of_discrete (ebar rX n) (ebar (prodRel m rX rQ) (n * m)) (eQ := lin rQ m) hn hm
    (fun K => by
      rw [omegaPoly, omegaPoly, ← polorden, ← polorden]
      exact correlacion2disc rX rQ n m K)
  rwa [ebar_top, ebar_top] at h

/-! ## 10. Examples -/

/-- The chain `0 < 1`. -/
def relL2 (i j : Nat) : Bool := i == 0 && j == 1
/-- The poset `N`: `0 < 2`, `1 < 2`, `1 < 3`. -/
def relN (i j : Nat) : Bool := (i == 0 && j == 2) || (i == 1 && (j == 2 || j == 3))
/-- `K_{2,2}`: `0, 1 < 2, 3`. -/
def relK22 (i j : Nat) : Bool := i < 2 && 2 ≤ j

/-- `e(L_2) = 1`, `e(N) = 5`, `e(K_{2,2}) = 4` (`ext_N`, `ext_K22` in
`ShuffleCorrelation2.lean`), `e(L_2 × L_2) = 2`. -/
example : lin relL2 2 = 1 ∧ lin relN 4 = 5 ∧ lin relK22 4 = 4 ∧ lin (prodRel 2 relL2 relL2) 4 = 2 := by
  native_decide

/-- `lema:polorden` for `N`: `ē_s(N) = 0, 1, 6, 10, 5`, and
`Ω_N(K) = C(K,1) + 6 C(K,2) + 10 C(K,3) + 5 C(K,4)` for `K ≤ 4`. -/
example : (List.range 5).map (ebar relN 4) = [0, 1, 6, 10, 5] ∧
    (List.range 5).map (Om relN 4) = [0, 1, 8, 31, 85] := by native_decide

/-- `teo:correlacion2disc` for `X = N`, `Q = L_2`, `K = 3`:
`Ω_N(3)^2 e(L_2)^4 = 961 ≤ 5232 = Ω_{N × L_2}(3) (2!)^4`. -/
example : Om relN 4 3 ^ 2 * lin relL2 2 ^ 4 = 961 ∧
    Om (prodRel 2 relN relL2) (4 * 2) 3 * fact 2 ^ 4 = 5232 := by native_decide

/-- `teo:correlacion2` for `X = N`, `Q = L_2`: `e(N × L_2) (2!)^4 (4!)^2 ≥ 5^2 · 8!`. -/
example : lin relN 4 ^ 2 * lin relL2 2 ^ 4 * fact (4 * 2) ≤
    lin (prodRel 2 relN relL2) (4 * 2) * fact 2 ^ 4 * fact 4 ^ 2 :=
  correlacion2 relN relL2 4 2 (by decide) (by decide)

end ShuffleCorrelationFull
