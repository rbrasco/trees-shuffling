import ShuffleStars2

/-!
# The product theorem for the normalized matching property (Lean 4 core, no Mathlib)

Companion to `latex/extensiones/extensiones_IV_sperner.tex`, §`sec:cubos` (paragraph "Flujos normalizados"):
`lema:flujonormal`, `teo:producto` (Harper; Hsieh–Kleitman) and `corol:productocadenas`, the input
of the cascade `teo:cascada` (`lean/ShuffleStars3.lean`, `Cubos.Cascada`).  Everything is over `ℚ`
(core `Rat`); no `sorry`, no new axioms, no `native_decide`.

*Graded posets* (`Graded α`) are presented by their levels `L_0, …, L_top` (duplicate-free lists,
nonempty exactly for `i ≤ top`, so the Whitney numbers `p_i = |L_i|` have no internal zeros), a rank
function and the covering relation; PEN and the Whitney numbers only depend on these data.
`prod P Q` is the product: level `k` is `⋃_i P_i × Q_{k-i}`, covers `(x,y) ⋖ (x',y)` and
`(x,y) ⋖ (x,y')`.

* `Graded.PENat`/`Graded.PEN`: the paper's PEN, `|N(A)|/|L_{k+1}| ≥ |A|/|L_k|` (multiplied out).
* `Graded.NFlow`/`Graded.Flows`: normalized flows (on covers, out-flow `1`, in-flow
  `|L_k|/|L_{k+1}|`).
* `Graded.pen_of_flow` (`lema:flujonormal`, ⇐): a normalized flow gives PEN.
* `prod_LC` (`teo:producto`, log-concavity): via `conv_lc`, the Cauchy–Binet identity for the
  `2×2` minor (rows `0,1`, columns `k,k+1`) of `T_r = T_p T_q`, paired as `u < u'`
  (`pair_nonneg`); `strong_of_lc` is `x_v x_w ≥ x_{v-1} x_{w+1}` (`v ≤ w`) from log-concavity.
* `prod_flows` (`teo:producto`, PEN): the paper's flow `r_k F` built from `g_i = A_i - B_i`,
  `h_i = B_i - A_{i-1}` (`gg`, `hh`; `B_i ≤ A_i` is `ineq1`, `A_{i-1} ≤ B_i` is `ineq2`) and the
  factor flows; `pflow_out`, `pflow_in` are the out-flow and in-flow computations.
* `teo_producto`: flows + LC for `P`, `Q` ⇒ flows, PEN, LC and `r_k = ∑_i p_i q_{k-i}` for `P × Q`.
* `corol_productocadenas`: `box rs = [0,r_1] × ⋯ × [0,r_a]` (vectors, `List Nat`) has flows, PEN
  and LC.  `mem_cube`, `box_cov` identify `box (replicate a r)` with `Cubos.Box r a`/`Cubos.Cov`,
  and `cube_flow` is the normalized flow `R_{e-1} → R_e` of `R = [0,3]^a` used by `teo:cascada`.

Paper only: `lema:flujonormal` (⇒) — PEN gives a normalized flow (Hall's theorem on copies), and the
injections of the lemma.  So `teo_producto` takes PEN of the factors in the normalized-flow form
(equivalent by that lemma); for products of chains this is no restriction (`chain_flows`).
-/

set_option linter.unusedSectionVars false

namespace Product

/-! ### Rational helpers -/

theorem inv_nonneg' {b : Rat} (hb : 0 ≤ b) : 0 ≤ b⁻¹ := by
  rcases Rat.le_iff_lt_or_eq.mp hb with h | h
  · exact Rat.le_of_lt (Rat.inv_pos.mpr h)
  · rw [← h]; simp

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (inv_nonneg' hb)

theorem div_le_div' {a b x y : Rat} (ha : 0 < a) (hb : 0 < b) (h : x * a ≤ y * b) :
    x / b ≤ y / a := by
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a (by grind)
  have h2 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_right h
    (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt ha)) (inv_nonneg' (Rat.le_of_lt hb)))
  rw [Rat.div_def, Rat.div_def]
  grind

@[simp] theorem rzero_add (a : Rat) : 0 + a = a := Rat.zero_add a
@[simp] theorem radd_zero (a : Rat) : a + 0 = a := Rat.add_zero a
@[simp] theorem rsub_zero (a : Rat) : a - 0 = a := by grind
@[simp] theorem rzero_mul (a : Rat) : 0 * a = 0 := Rat.zero_mul a
@[simp] theorem rmul_zero (a : Rat) : a * 0 = 0 := Rat.mul_zero a

theorem natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg

/-! ### Finite sums over lists and ranges -/

/-- `∑_{x ∈ l} f x`. -/
def lsum {α : Type _} (l : List α) (f : α → Rat) : Rat := (l.map f).sum

section Sums
variable {α β : Type _}

@[simp] theorem lsum_nil (f : α → Rat) : lsum [] f = 0 := rfl

@[simp] theorem lsum_cons (a : α) (l : List α) (f : α → Rat) :
    lsum (a :: l) f = f a + lsum l f := by
  simp [lsum]

theorem lsum_append (l m : List α) (f : α → Rat) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, lsum_cons, ih]; grind

theorem lsum_congr {l : List α} {f g : α → Rat} (h : ∀ x ∈ l, f x = g x) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem lsum_add (l : List α) (f g : α → Rat) :
    lsum l (fun x => f x + g x) = lsum l f + lsum l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_sub (l : List α) (f g : α → Rat) :
    lsum l (fun x => f x - g x) = lsum l f - lsum l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_left (l : List α) (c : Rat) (f : α → Rat) :
    lsum l (fun x => c * f x) = c * lsum l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_right (l : List α) (c : Rat) (f : α → Rat) :
    lsum l (fun x => f x * c) = lsum l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_eq_zero {l : List α} {f : α → Rat} (h : ∀ x ∈ l, f x = 0) : lsum l f = 0 := by
  rw [lsum_congr h]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum_cons, ih (fun x hx => h x (by simp [hx]))]; grind

theorem lsum_nonneg {l : List α} {f : α → Rat} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ lsum l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [lsum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    grind

theorem lsum_le {l : List α} {f g : α → Rat} (h : ∀ x ∈ l, f x ≤ g x) :
    lsum l f ≤ lsum l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [lsum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    grind

theorem lsum_flatMap (l : List α) (F : α → List β) (f : β → Rat) :
    lsum (l.flatMap F) f = lsum l (fun a => lsum (F a) f) := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => rw [List.flatMap_cons, lsum_append, ih, lsum_cons]

theorem lsum_map (l : List α) (e : α → β) (f : β → Rat) :
    lsum (l.map e) f = lsum l (fun x => f (e x)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, lsum_cons, ih]

theorem lsum_comm (l : List α) (m : List β) (F : α → β → Rat) :
    lsum l (fun x => lsum m (fun y => F x y)) = lsum m (fun y => lsum l (fun x => F x y)) := by
  induction l with
  | nil => simp only [lsum_nil]; rw [lsum_eq_zero (fun _ _ => rfl)]
  | cons a l ih => simp only [lsum_cons]; rw [ih, lsum_add]

theorem lsum_mul_lsum (l : List α) (m : List β) (f : α → Rat) (g : β → Rat) :
    lsum l f * lsum m g = lsum l (fun x => lsum m (fun y => f x * g y)) := by
  rw [← lsum_mul_right]
  exact lsum_congr (fun x _ => (lsum_mul_left m (f x) g).symm)

theorem lsum_one (l : List α) : lsum l (fun _ => 1) = (l.length : Rat) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih, List.length_cons]; grind

theorem lsum_ite_const (l : List α) (c : Prop) [Decidable c] (f : α → Rat) :
    lsum l (fun x => if c then f x else 0) = if c then lsum l f else 0 := by
  by_cases h : c
  · simp [h]
  · simp only [h, ite_false]; exact lsum_eq_zero (fun _ _ => rfl)

theorem lsum_ite_eq [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α) (g : α → Rat) :
    lsum l (fun x => if a = x then g x else 0) = if a ∈ l then g a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [lsum_cons, ih hl.2, List.mem_cons]
    by_cases hab : a = b
    · subst hab; simp [hl.1]
    · simp [hab]

theorem lsum_ite_eq' [DecidableEq α] {l : List α} (hl : l.Nodup) (a : α) (g : α → Rat) :
    lsum l (fun x => if x = a then g x else 0) = if a ∈ l then g a else 0 := by
  rw [← lsum_ite_eq hl a g]
  exact lsum_congr (fun x _ => by
    by_cases h : x = a
    · subst h; simp
    · have h' : ¬ a = x := fun e => h e.symm
      simp [h, h'])

/-- `∑_{t < n} f t`. -/
def rsum (f : Nat → Rat) (n : Nat) : Rat := lsum (List.range n) f

@[simp] theorem rsum_zero (f : Nat → Rat) : rsum f 0 = 0 := rfl

theorem rsum_succ (f : Nat → Rat) (n : Nat) : rsum f (n + 1) = rsum f n + f n := by
  simp [rsum, List.range_succ, lsum_append]

theorem rsum_succ' (f : Nat → Rat) (n : Nat) :
    rsum f (n + 1) = f 0 + rsum (fun t => f (t + 1)) n := by
  induction n with
  | zero => rw [rsum_succ]; simp
  | succ n ih => rw [rsum_succ, ih, rsum_succ]; grind

theorem rsum_split (f : Nat → Rat) (a b : Nat) :
    rsum f (a + b) = rsum f a + rsum (fun u => f (a + u)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, rsum_succ, ih, rsum_succ]; grind

theorem rsum_congr {f g : Nat → Rat} {n : Nat} (h : ∀ t, t < n → f t = g t) :
    rsum f n = rsum g n :=
  lsum_congr (fun t ht => h t (List.mem_range.mp ht))

theorem rsum_le {f g : Nat → Rat} {n : Nat} (h : ∀ t, t < n → f t ≤ g t) :
    rsum f n ≤ rsum g n :=
  lsum_le (fun t ht => h t (List.mem_range.mp ht))

theorem rsum_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ t, t < n → 0 ≤ f t) : 0 ≤ rsum f n :=
  lsum_nonneg (fun t ht => h t (List.mem_range.mp ht))

theorem rsum_add (f g : Nat → Rat) (n : Nat) :
    rsum (fun t => f t + g t) n = rsum f n + rsum g n := lsum_add _ f g

theorem rsum_sub (f g : Nat → Rat) (n : Nat) :
    rsum (fun t => f t - g t) n = rsum f n - rsum g n := lsum_sub _ f g

theorem rsum_mul (f g : Nat → Rat) (a b : Nat) :
    rsum f a * rsum g b = rsum (fun t => rsum (fun u => f t * g u) b) a :=
  lsum_mul_lsum _ _ f g

/-- extending a range sum by zero terms. -/
theorem rsum_ext {f : Nat → Rat} {n m : Nat} (hnm : n ≤ m) (h : ∀ t, n ≤ t → t < m → f t = 0) :
    rsum f m = rsum f n := by
  have e : m = n + (m - n) := by omega
  rw [e, rsum_split]
  have : rsum (fun u => f (n + u)) (m - n) = 0 :=
    lsum_eq_zero (fun u hu => h _ (by omega) (by have := List.mem_range.mp hu; omega))
  rw [this]; grind

theorem rsum_ite (v : Nat → Rat) (c n : Nat) :
    rsum (fun j => if j = c then v j else 0) n = if c < n then v c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rsum_succ, ih]
    by_cases h1 : c < n
    · have : ¬ n = c := by omega
      simp [h1, this, show c < n + 1 by omega]
    · by_cases h2 : n = c
      · subst h2; simp
      · have : ¬ c < n + 1 := by omega
        simp [h1, h2, this]

end Sums

/-! ### Log-concave sequences

Sequences are indexed by `Int` (zero outside their support).  `Strong x` is the property
`x_v x_w ≥ x_{v-1} x_{w+1}` for `v ≤ w` of the paper, written as
`x_v x_{w+1} ≤ x_{v+1} x_w` for `v < w`. -/

def Strong (x : Int → Rat) : Prop := ∀ v w : Int, v < w → x v * x (w + 1) ≤ x (v + 1) * x w

/-- A nonnegative log-concave sequence without internal zeros satisfies `Strong`. -/
theorem strong_of_lc (x : Int → Rat) (h0 : ∀ i, 0 ≤ x i)
    (hlc : ∀ i, x (i - 1) * x (i + 1) ≤ x i * x i)
    (hiv : ∀ v w t, 0 < x v → 0 < x w → v ≤ t → t ≤ w → 0 < x t) : Strong x := by
  intro v w hvw
  let y : Nat → Rat := fun j => x (v + (j : Int))
  have hy0 : ∀ j, 0 ≤ y j := fun j => h0 _
  have hylc : ∀ j : Nat, y j * y (j + 2) ≤ y (j + 1) * y (j + 1) := by
    intro j
    have h := hlc (v + ((j + 1 : Nat) : Int))
    have e1 : v + ((j + 1 : Nat) : Int) - 1 = v + (j : Int) := by omega
    have e2 : v + ((j + 1 : Nat) : Int) + 1 = v + ((j + 2 : Nat) : Int) := by omega
    rw [e1, e2] at h
    exact h
  have hyiv : ∀ d j : Nat, 0 < y 0 → 0 < y d → j ≤ d → 0 < y j := by
    intro d j h1 h2 hj
    exact hiv (v + ((0 : Nat) : Int)) (v + (d : Int)) (v + (j : Int)) h1 h2 (by omega) (by omega)
  have key : ∀ d : Nat, y 0 * y (d + 2) ≤ y 1 * y (d + 1) := by
    intro d
    induction d with
    | zero => exact hylc 0
    | succ d ih =>
      show y 0 * y (d + 3) ≤ y 1 * y (d + 2)
      have hl : y (d + 1) * y (d + 3) ≤ y (d + 2) * y (d + 2) := hylc (d + 1)
      by_cases ha : y 0 = 0
      · rw [ha]; have := Rat.mul_nonneg (hy0 1) (hy0 (d + 2)); grind
      by_cases hf : y (d + 3) = 0
      · rw [hf]; have := Rat.mul_nonneg (hy0 1) (hy0 (d + 2)); grind
      have ha' : 0 < y 0 := Rat.lt_of_le_of_ne (hy0 0) (Ne.symm ha)
      have hf' : 0 < y (d + 3) := Rat.lt_of_le_of_ne (hy0 _) (Ne.symm hf)
      have hc : 0 < y (d + 1) := hyiv (d + 3) (d + 1) ha' hf' (by omega)
      have he : 0 < y (d + 2) := hyiv (d + 3) (d + 2) ha' hf' (by omega)
      have h1 := Rat.mul_le_mul_of_nonneg_right ih
        (Rat.mul_nonneg (Rat.le_of_lt hc) (Rat.le_of_lt hf'))
      have h2 := Rat.mul_le_mul_of_nonneg_left hl
        (Rat.mul_nonneg (hy0 1) (Rat.le_of_lt hc))
      have hpos : 0 < y (d + 2) * y (d + 1) := Rat.mul_pos he hc
      apply Rat.le_of_mul_le_mul_left _ hpos
      grind
  obtain ⟨d, hd⟩ : ∃ d : Nat, w = v + ((d + 1 : Nat) : Int) := ⟨(w - v - 1).toNat, by omega⟩
  have := key d
  simp only [y] at this
  have e0 : v + ((0 : Nat) : Int) = v := by omega
  have e1 : v + ((1 : Nat) : Int) = v + 1 := by omega
  have e2 : v + ((d + 2 : Nat) : Int) = w + 1 := by omega
  have e3 : v + ((d + 1 : Nat) : Int) = w := by omega
  rw [e0, e1, e2, e3] at this
  exact this

/-- `r_k = ∑_{t < M} p_t q_{k-t}` (the convolution, when `p` is supported in `[0, M)`). -/
def conv (p q : Int → Rat) (M : Nat) (k : Int) : Rat := rsum (fun t => p t * q (k - t)) M

theorem pair_nonneg (F : Nat → Nat → Rat) (hd : ∀ u, 0 ≤ F u u)
    (hp : ∀ u u', u < u' → 0 ≤ F u u' + F u' u) :
    ∀ N, 0 ≤ rsum (fun u => rsum (fun u' => F u u') N) N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have e : rsum (fun u => rsum (fun u' => F u u') (N + 1)) (N + 1) =
        rsum (fun u => rsum (fun u' => F u u') N) N + rsum (fun u => F u N + F N u) N + F N N := by
      rw [rsum_succ]
      simp only [rsum_succ]
      simp only [rsum_add]
      grind
    rw [e]
    have := rsum_nonneg (f := fun u => F u N + F N u) (n := N) (fun u hu => hp u N hu)
    have := hd N
    grind

/-- `teo:producto`, log-concavity (Cauchy–Binet for the `2 × 2` minors of the Toeplitz matrices,
rows `0, 1`, columns `k, k+1`): the convolution of two nonnegative `Strong` sequences is
log-concave. -/
theorem conv_lc (p q : Int → Rat) (hp : Strong p) (hq : Strong q) (M : Nat)
    (hpn : ∀ i : Int, i < 0 → p i = 0)
    (hpM : ∀ t : Nat, M ≤ t → p t = 0) (k : Int) :
    conv p q M (k - 1) * conv p q M (k + 1) ≤ conv p q M k * conv p q M k := by
  have pM : p (M : Int) = 0 := hpM M (Nat.le_refl _)
  have pm1 : p (-1) = 0 := hpn (-1) (by omega)
  -- the four sums over the window `[0, M]`
  have E1 : conv p q M k = rsum (fun u => p u * q (k - u)) (M + 1) := by
    rw [rsum_succ, pM]; simp [conv]
  have E3 : conv p q M (k + 1) = rsum (fun u => p u * q (k + 1 - u)) (M + 1) := by
    rw [rsum_succ, pM]; simp [conv]
  have E2 : conv p q M k = rsum (fun u => p ((u : Int) - 1) * q (k + 1 - u)) (M + 1) := by
    rw [rsum_succ']
    simp only [show ((0 : Nat) : Int) - 1 = -1 by omega, pm1, rzero_mul, rzero_add]
    apply rsum_congr
    intro t _
    have a1 : (((t + 1 : Nat) : Int) - 1) = (t : Int) := by omega
    have a2 : k + 1 - ((t + 1 : Nat) : Int) = k - t := by omega
    rw [a1, a2]
  have E4 : conv p q M (k - 1) = rsum (fun u => p ((u : Int) - 1) * q (k - u)) (M + 1) := by
    rw [rsum_succ']
    simp only [show ((0 : Nat) : Int) - 1 = -1 by omega, pm1, rzero_mul, rzero_add]
    apply rsum_congr
    intro t _
    have a1 : (((t + 1 : Nat) : Int) - 1) = (t : Int) := by omega
    have a2 : k - ((t + 1 : Nat) : Int) = k - 1 - t := by omega
    rw [a1, a2]
  let F : Nat → Nat → Rat := fun u u' =>
    p u * p ((u' : Int) - 1) * (q (k - u) * q (k + 1 - u') - q (k + 1 - u) * q (k - u'))
  have hF : conv p q M k * conv p q M k - conv p q M (k - 1) * conv p q M (k + 1) =
      rsum (fun u => rsum (fun u' => F u u') (M + 1)) (M + 1) := by
    have : conv p q M k * conv p q M k - conv p q M (k - 1) * conv p q M (k + 1) =
        conv p q M k * conv p q M k - conv p q M (k + 1) * conv p q M (k - 1) := by grind
    rw [this]
    have P1 : conv p q M k * conv p q M k = rsum (fun u => p u * q (k - u)) (M + 1) *
        rsum (fun u => p ((u : Int) - 1) * q (k + 1 - u)) (M + 1) := by rw [← E1, ← E2]
    rw [P1, E3, E4, rsum_mul, rsum_mul, ← rsum_sub]
    apply rsum_congr; intro u _
    rw [← rsum_sub]
    apply rsum_congr; intro u' _
    simp only [F]
    grind
  have hnn : 0 ≤ rsum (fun u => rsum (fun u' => F u u') (M + 1)) (M + 1) := by
    apply pair_nonneg
    · intro u; simp only [F]; grind
    · intro u u' huu
      -- `F u u' + F u' u = (p_u p_{u'-1} - p_{u'} p_{u-1}) D` with both factors `≥ 0`
      have h1 := hp ((u : Int) - 1) ((u' : Int) - 1) (by omega)
      have b1 : (u : Int) - 1 + 1 = u := by omega
      have b2 : (u' : Int) - 1 + 1 = u' := by omega
      rw [b1, b2] at h1
      have h2 := hq (k - u') (k - u) (by omega)
      have b3 : k - (u : Int) + 1 = k + 1 - u := by omega
      have b4 : k - (u' : Int) + 1 = k + 1 - u' := by omega
      rw [b3, b4] at h2
      have hD : 0 ≤ (p u * p ((u' : Int) - 1) - p u' * p ((u : Int) - 1)) *
          (q (k - u) * q (k + 1 - u') - q (k + 1 - u) * q (k - u')) :=
        Rat.mul_nonneg (by grind) (by grind)
      simp only [F]
      grind
  grind

/-! ### The cumulative inequalities `B_i ≤ A_i` and `A_{i-1} ≤ B_i` -/

section Blocks
variable (p q : Int → Rat) (k : Nat)

/-- `α_t = p_t q_{k-t}` (unnormalized `a_t`). -/
def al (t : Nat) : Rat := p t * q ((k : Int) - t)
/-- `β_t = p_t q_{k+1-t}` (unnormalized `b_t`). -/
def be (t : Nat) : Rat := p t * q ((k : Int) + 1 - t)

variable {p q}

theorem ineq1 (hp0 : ∀ i, 0 ≤ p i) (hq : Strong q) (j W : Nat) :
    rsum (be p q k) j * rsum (fun u => al p q k (j + u)) W ≤
      rsum (al p q k) j * rsum (fun u => be p q k (j + u)) W := by
  rw [rsum_mul, rsum_mul]
  apply rsum_le; intro t ht
  apply rsum_le; intro u _
  simp only [al, be]
  have h := hq ((k : Int) - ((j + u : Nat) : Int)) ((k : Int) - t) (by omega)
  have b1 : (k : Int) - t + 1 = k + 1 - t := by omega
  have b2 : (k : Int) - ((j + u : Nat) : Int) + 1 = k + 1 - ((j + u : Nat) : Int) := by omega
  rw [b1, b2] at h
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (hp0 t) (hp0 ((j + u : Nat) : Int)))
  grind

theorem ineq2 (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i) (hp : Strong p) (i W : Nat) :
    rsum (al p q k) i * rsum (fun u => be p q k (i + 1 + u)) W ≤
      rsum (be p q k) (i + 1) * rsum (fun u => al p q k (i + u)) (W + 1) := by
  have hal : ∀ t, 0 ≤ al p q k t := fun t => Rat.mul_nonneg (hp0 _) (hq0 _)
  have hbe : ∀ t, 0 ≤ be p q k t := fun t => Rat.mul_nonneg (hp0 _) (hq0 _)
  have step1 : rsum (al p q k) i * rsum (fun u => be p q k (i + 1 + u)) W ≤
      rsum (fun t => be p q k (t + 1)) i * rsum (fun u => al p q k (i + u)) W := by
    rw [rsum_mul, rsum_mul]
    apply rsum_le; intro t ht
    apply rsum_le; intro u _
    simp only [al, be]
    have h := hp (t : Int) ((i + u : Nat) : Int) (by omega)
    have b1 : ((i + u : Nat) : Int) + 1 = ((i + 1 + u : Nat) : Int) := by omega
    have b2 : (t : Int) + 1 = ((t + 1 : Nat) : Int) := by omega
    rw [b1, b2] at h
    have c1 : (k : Int) + 1 - ((t + 1 : Nat) : Int) = k - t := by omega
    have c2 : (k : Int) + 1 - ((i + 1 + u : Nat) : Int) = k - ((i + u : Nat) : Int) := by omega
    rw [c1, c2]
    have := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg (hq0 ((k : Int) - t)) (hq0 ((k : Int) - ((i + u : Nat) : Int))))
    grind
  have s1 : rsum (fun t => be p q k (t + 1)) i ≤ rsum (be p q k) (i + 1) := by
    rw [rsum_succ']; have := hbe 0; grind
  have s2 : rsum (fun u => al p q k (i + u)) W ≤ rsum (fun u => al p q k (i + u)) (W + 1) := by
    rw [rsum_succ]; have := hal (i + W); grind
  have n1 : 0 ≤ rsum (fun t => be p q k (t + 1)) i := rsum_nonneg (fun t _ => hbe _)
  have n2 : 0 ≤ rsum (fun u => al p q k (i + u)) (W + 1) := rsum_nonneg (fun t _ => hal _)
  have m1 := Rat.mul_le_mul_of_nonneg_left s2 n1
  have m2 := Rat.mul_le_mul_of_nonneg_right s1 n2
  grind

variable (p q)

/-- `g_i = A_i - B_i` (window `[0, N)`). -/
def gg (N i : Nat) : Rat :=
  rsum (al p q k) (i + 1) / rsum (al p q k) N - rsum (be p q k) (i + 1) / rsum (be p q k) N

/-- `h_i = B_i - A_{i-1}`. -/
def hh (N i : Nat) : Rat :=
  rsum (be p q k) (i + 1) / rsum (be p q k) N - rsum (al p q k) i / rsum (al p q k) N

variable {p q}

theorem gg_nonneg (hp0 : ∀ i, 0 ≤ p i) (hq : Strong q) {N i : Nat}
    (h0 : 0 < rsum (al p q k) N) (h1 : 0 < rsum (be p q k) N) (hi : i + 1 ≤ N) :
    0 ≤ gg p q k N i := by
  obtain ⟨W, rfl⟩ : ∃ W, N = i + 1 + W := ⟨N - (i + 1), by omega⟩
  have := ineq1 k hp0 hq (i + 1) W
  have h := div_le_div' h0 h1 (x := rsum (be p q k) (i + 1)) (y := rsum (al p q k) (i + 1))
    (by rw [rsum_split (al p q k) (i + 1) W, rsum_split (be p q k) (i + 1) W]; grind)
  simp only [gg]; grind

theorem hh_nonneg (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i) (hp : Strong p) {N i : Nat}
    (h0 : 0 < rsum (al p q k) N) (h1 : 0 < rsum (be p q k) N) (hi : i + 1 ≤ N) :
    0 ≤ hh p q k N i := by
  obtain ⟨W, rfl⟩ : ∃ W, N = i + 1 + W := ⟨N - (i + 1), by omega⟩
  have := ineq2 k hp0 hq0 hp i W
  have e : i + 1 + W = i + (W + 1) := by omega
  have h := div_le_div' h1 h0 (x := rsum (al p q k) i) (y := rsum (be p q k) (i + 1))
    (by rw [rsum_split (be p q k) (i + 1) W, e, rsum_split (al p q k) i (W + 1)]; grind)
  rw [e] at h
  simp only [hh]; rw [e]; grind

theorem gg_add_hh (N i : Nat) :
    gg p q k N i + hh p q k N i = al p q k i / rsum (al p q k) N := by
  simp only [gg, hh, rsum_succ, Rat.div_def]; grind

theorem gg_add_hh_succ (N i : Nat) :
    gg p q k N i + hh p q k N (i + 1) = be p q k (i + 1) / rsum (be p q k) N := by
  simp only [gg, hh]; rw [rsum_succ (be p q k) (i + 1)]; simp only [Rat.div_def]; grind

theorem hh_zero (N : Nat) : hh p q k N 0 = be p q k 0 / rsum (be p q k) N := by
  simp only [hh, rsum_succ, rsum_zero, Rat.div_def]; grind

theorem gg_last {N : Nat} (h0 : 0 < rsum (al p q k) N) (h1 : 0 < rsum (be p q k) N) (i : Nat)
    (hi : i + 1 = N) : gg p q k N i = 0 := by
  subst hi
  simp only [gg, Rat.div_def]
  rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]; grind

end Blocks

theorem lsum_const {α : Type _} (l : List α) (c : Rat) :
    lsum l (fun _ => c) = (l.length : Rat) * c := by
  rw [← lsum_one, ← lsum_mul_right]; simp only [Rat.one_mul]

/-! ### Graded posets -/

/-- A finite graded poset, presented by its levels `L_0, …, L_top` (lists without repetitions,
nonempty exactly for `i ≤ top`), its rank function and its covering relation `cov`.  Only these
data enter the normalized matching property and the Whitney numbers. -/
structure Graded (α : Type) where
  top : Nat
  lv : Nat → List α
  rk : α → Nat
  cov : α → α → Bool
  nodup : ∀ i, (lv i).Nodup
  rk_lv : ∀ i x, x ∈ lv i → rk x = i
  pos : ∀ i, i ≤ top → lv i ≠ []
  zero : ∀ i, top < i → lv i = []

namespace Graded
variable {α : Type} (P : Graded α)

/-- the Whitney numbers `p_i = |L_i|`. -/
def W (i : Nat) : Nat := (P.lv i).length

/-- log-concave Whitney numbers, `p_i p_{i+2} ≤ p_{i+1}²` (they are positive on `[0, top]` and
zero above by the structure, so there are no internal zeros). -/
def LC : Prop := ∀ i, P.W i * P.W (i + 2) ≤ P.W (i + 1) * P.W (i + 1)

/-- the neighbourhood `N(A) ⊆ L_{k+1}` of `A ⊆ L_k`. -/
def nbhd (k : Nat) (A : List α) : List α :=
  (P.lv (k + 1)).filter (fun x => A.any (fun y => P.cov y x))

/-- the normalized matching property between `L_k` and `L_{k+1}` (the paper's definition):
`|N(A)| / |L_{k+1}| ≥ |A| / |L_k|` for all `A ⊆ L_k`. -/
def PENat (k : Nat) : Prop :=
  ∀ A : List α, A.Nodup → (∀ y ∈ A, y ∈ P.lv k) →
    A.length * P.W (k + 1) ≤ (P.nbhd k A).length * P.W k

/-- PEN: the normalized matching property for every pair of consecutive levels. -/
def PEN : Prop := ∀ k, k < P.top → P.PENat k

/-- a normalized flow from `L_k` to `L_{k+1}` (`lema:flujonormal`): a nonnegative function on the
covers with out-flow `1` at every element of `L_k` and in-flow `|L_k| / |L_{k+1}|` at every
element of `L_{k+1}`. -/
def NFlow (k : Nat) : Prop :=
  ∃ f : α → α → Rat, (∀ y x, 0 ≤ f y x) ∧ (∀ y x, f y x ≠ 0 → P.cov y x = true) ∧
    (∀ y ∈ P.lv k, lsum (P.lv (k + 1)) (f y) = 1) ∧
    (∀ x ∈ P.lv (k + 1), lsum (P.lv k) (fun y => f y x) = (P.W k : Rat) / (P.W (k + 1) : Rat))

/-- normalized flows between all pairs of consecutive levels. -/
def Flows : Prop := ∀ k, k < P.top → P.NFlow k

/-- the Whitney numbers as an `Int`-indexed rational sequence. -/
def ws (i : Int) : Rat := if i < 0 then 0 else (P.W i.toNat : Rat)

variable {P}

theorem W_pos {i : Nat} (hi : i ≤ P.top) : 0 < P.W i := by
  have := P.pos i hi
  simp only [W]
  cases h : P.lv i with
  | nil => exact absurd h this
  | cons _ _ => simp

theorem W_zero {i : Nat} (hi : P.top < i) : P.W i = 0 := by simp [W, P.zero i hi]

theorem le_top_of_mem {i : Nat} {x : α} (hx : x ∈ P.lv i) : i ≤ P.top := by
  apply Classical.byContradiction; intro h
  rw [P.zero i (by omega)] at hx; simp at hx

theorem mem_lv_iff {i j : Nat} {x : α} (hx : x ∈ P.lv i) : x ∈ P.lv j ↔ j = i := by
  constructor
  · intro hj; rw [← P.rk_lv j x hj, P.rk_lv i x hx]
  · intro h; rw [h]; exact hx

theorem ws_nat (i : Nat) : P.ws (i : Int) = (P.W i : Rat) := by
  simp only [ws, show ¬ ((i : Int) < 0) by omega, ite_false, Int.toNat_natCast]

theorem ws_neg {i : Int} (hi : i < 0) : P.ws i = 0 := by simp [ws, hi]

theorem ws_nonneg (i : Int) : 0 ≤ P.ws i := by
  unfold ws; split
  · exact Rat.le_refl
  · exact natCast_nonneg _

theorem ws_above (t : Nat) (ht : P.top + 1 ≤ t) : P.ws (t : Int) = 0 := by
  rw [ws_nat, W_zero (by omega)]; rfl

theorem ws_sub {m i : Nat} (h : i ≤ m) : P.ws ((m : Int) - i) = (P.W (m - i) : Rat) := by
  rw [show (m : Int) - i = ((m - i : Nat) : Int) by omega, ws_nat]

theorem ws_pos {i : Int} (h : 0 < P.ws i) : 0 ≤ i ∧ i.toNat ≤ P.top := by
  unfold ws at h
  split at h
  · exact absurd h (Rat.lt_irrefl)
  · refine ⟨by omega, ?_⟩
    apply Classical.byContradiction; intro h'
    rw [W_zero (by omega)] at h; exact absurd h (Rat.lt_irrefl)

theorem ws_strong (hP : P.LC) : Strong P.ws := by
  apply strong_of_lc _ ws_nonneg
  · intro i
    by_cases hi : i < 1
    · rw [ws_neg (by omega), rzero_mul]; exact Rat.mul_nonneg (ws_nonneg _) (ws_nonneg _)
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = (j : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
      rw [show (j : Int) + 1 - 1 = ((j : Nat) : Int) by omega,
        show (j : Int) + 1 + 1 = ((j + 2 : Nat) : Int) by omega,
        show (j : Int) + 1 = ((j + 1 : Nat) : Int) by omega, ws_nat, ws_nat, ws_nat,
        ← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_le_natCast]
      exact hP j
  · intro v w t hv hw hvt htw
    have h1 := ws_pos hv
    have h2 := ws_pos hw
    obtain ⟨s, rfl⟩ : ∃ s : Nat, t = (s : Int) := ⟨t.toNat, by omega⟩
    rw [ws_nat]
    exact Rat.natCast_pos.mpr (W_pos (by omega))

end Graded

/-! ### The product `P × Q` -/

section Prod
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- the block `P_i × Q_{k-i}` of level `k` of `P × Q`. -/
def blk (P : Graded α) (Q : Graded β) (k i : Nat) : List (α × β) :=
  (P.lv i).flatMap (fun x => (Q.lv (k - i)).map (fun y => (x, y)))

/-- level `k` of `P × Q`: the union of the blocks `P_i × Q_{k-i}`. -/
def plv (P : Graded α) (Q : Graded β) (k : Nat) : List (α × β) :=
  (List.range (k + 1)).flatMap (blk P Q k)

theorem mem_blk {P : Graded α} {Q : Graded β} {k i : Nat} {z : α × β} :
    z ∈ blk P Q k i ↔ z.1 ∈ P.lv i ∧ z.2 ∈ Q.lv (k - i) := by
  obtain ⟨x, y⟩ := z
  simp [blk, List.mem_flatMap]

theorem mem_plv {P : Graded α} {Q : Graded β} {k : Nat} {z : α × β} :
    z ∈ plv P Q k ↔ ∃ i, i < k + 1 ∧ z.1 ∈ P.lv i ∧ z.2 ∈ Q.lv (k - i) := by
  simp [plv, List.mem_flatMap, mem_blk]

theorem plv_nodup (P : Graded α) (Q : Graded β) (k : Nat) : (plv P Q k).Nodup := by
  unfold List.Nodup plv
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    unfold blk
    rw [List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact (Q.nodup (k - i)).imp (fun h e => h (by cases e; rfl))
    · exact (P.nodup i).imp (fun h z hz z' hz' e => by
        simp only [List.mem_map] at hz hz'
        obtain ⟨_, _, rfl⟩ := hz; obtain ⟨_, _, rfl⟩ := hz'
        cases e; exact h rfl)
  · exact (List.nodup_range).imp (fun {i i'} h z hz z' hz' e => by
      rw [mem_blk] at hz hz'
      subst e
      exact h ((P.rk_lv i _ hz.1).symm.trans (P.rk_lv i' _ hz'.1)))

theorem lsum_plv (P : Graded α) (Q : Graded β) (k : Nat) (G : α × β → Rat) :
    lsum (plv P Q k) G =
      rsum (fun i => lsum (P.lv i) (fun x => lsum (Q.lv (k - i)) (fun y => G (x, y)))) (k + 1) := by
  unfold plv rsum
  rw [lsum_flatMap]
  apply lsum_congr; intro i _
  unfold blk
  rw [lsum_flatMap]
  apply lsum_congr; intro x _
  rw [lsum_map]

/-- the product of graded posets: levels `⋃_i P_i × Q_{k-i}`, rank `rk x + rk y`, and covers
`(x,y) ⋖ (x',y)` with `x ⋖ x'` and `(x,y) ⋖ (x,y')` with `y ⋖ y'`. -/
def prod (P : Graded α) (Q : Graded β) : Graded (α × β) where
  top := P.top + Q.top
  lv := plv P Q
  rk z := P.rk z.1 + Q.rk z.2
  cov z z' := (P.cov z.1 z'.1 && decide (z.2 = z'.2)) || (decide (z.1 = z'.1) && Q.cov z.2 z'.2)
  nodup := plv_nodup P Q
  rk_lv := by
    intro k z hz
    obtain ⟨i, hi, h1, h2⟩ := mem_plv.mp hz
    rw [P.rk_lv i _ h1, Q.rk_lv _ _ h2]; omega
  pos := by
    intro k hk
    let i := min k P.top
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (P.pos i (by omega))
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (Q.pos (k - i) (by omega))
    exact List.ne_nil_of_mem (mem_plv.mpr ⟨i, by omega, hx, hy⟩ : (x, y) ∈ plv P Q k)
  zero := by
    intro k hk
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨i, hi, h1, h2⟩ := mem_plv.mp hz
    have := Graded.le_top_of_mem h1
    have := Graded.le_top_of_mem h2
    omega

/-- the Whitney numbers of `P × Q` are the convolution `r_k = ∑_i p_i q_{k-i}`. -/
theorem prod_W (P : Graded α) (Q : Graded β) (k : Nat) :
    ((prod P Q).W k : Rat) = conv P.ws Q.ws (P.top + 1) (k : Int) := by
  have e1 : ((prod P Q).W k : Rat) = rsum (fun t => P.ws t * Q.ws ((k : Int) - t)) (k + 1) := by
    show (((plv P Q k).length : Nat) : Rat) = _
    rw [← lsum_one, lsum_plv]
    apply rsum_congr; intro t ht
    rw [Graded.ws_nat, Graded.ws_sub (by omega)]
    simp only [lsum_one, lsum_const]
    rfl
  rw [e1, conv, ← rsum_ext (n := k + 1) (m := P.top + 1 + k + 1) (by omega)
    (fun t ht _ => by rw [Graded.ws_neg (P := Q) (i := (k : Int) - t) (by omega), rmul_zero]),
    ← rsum_ext (n := P.top + 1) (m := P.top + 1 + k + 1) (by omega)
    (fun t ht _ => by rw [Graded.ws_above t ht, rzero_mul])]

theorem prod_ws (P : Graded α) (Q : Graded β) (k : Int) :
    (prod P Q).ws k = conv P.ws Q.ws (P.top + 1) k := by
  by_cases hk : k < 0
  · rw [Graded.ws_neg hk]
    symm; apply lsum_eq_zero; intro t _
    rw [Graded.ws_neg (i := k - t) (by omega), rmul_zero]
  · obtain ⟨j, rfl⟩ : ∃ j : Nat, k = (j : Int) := ⟨k.toNat, by omega⟩
    rw [Graded.ws_nat, prod_W]

/-- `teo:producto`, first part: `P × Q` has log-concave Whitney numbers. -/
theorem prod_LC {P : Graded α} {Q : Graded β} (hP : P.LC) (hQ : Q.LC) : (prod P Q).LC := by
  intro i
  have h := conv_lc P.ws Q.ws (Graded.ws_strong hP) (Graded.ws_strong hQ) (P.top + 1)
    (fun _ h => Graded.ws_neg h) Graded.ws_above ((i : Int) + 1)
  rw [show (i : Int) + 1 - 1 = ((i : Nat) : Int) by omega,
    show (i : Int) + 1 + 1 = ((i + 2 : Nat) : Int) by omega,
    show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega, ← prod_W, ← prod_W, ← prod_W,
    ← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_le_natCast] at h
  exact h

end Prod

namespace Graded
variable {α : Type} [DecidableEq α]

theorem lsum_lv_ite (P : Graded α) (i : Nat) (a : α) (g : α → Rat) :
    lsum (P.lv i) (fun x => if a = x then g x else 0) = if a ∈ P.lv i then g a else 0 :=
  lsum_ite_eq (P.nodup i) a g

theorem lsum_lv_ite' (P : Graded α) (i : Nat) (a : α) (g : α → Rat) :
    lsum (P.lv i) (fun x => if x = a then g x else 0) = if a ∈ P.lv i then g a else 0 :=
  lsum_ite_eq' (P.nodup i) a g

end Graded

theorem rmul_ite (c : Rat) (p : Prop) [Decidable p] (a : Rat) :
    c * (if p then a else 0) = if p then c * a else 0 := by
  by_cases h : p <;> simp [h]

/-! ### The normalized flow of `P × Q` -/

theorem alg_out (R a g h : Rat) (hR : 0 < R) (ha : 0 < a) (hs : g + h = a / R) :
    R / a * g + R / a * h = 1 := by grind

theorem alg_in (R0 R1 a b c d g h : Rat) (_hR1 : 0 < R1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hgh : g + h = b * d / R1) :
    R0 / (a * d) * (g * (a / b)) + R0 / (b * c) * (h * (c / d)) = R0 / R1 := by
  have := Rat.mul_pos ha hd; have := Rat.mul_pos hb hc; grind

theorem alg_in_last (R0 R1 a b d g : Rat) (_hR1 : 0 < R1) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hgh : g + 0 = b * d / R1) :
    R0 / (a * d) * (g * (a / b)) + 0 = R0 / R1 := by
  have := Rat.mul_pos ha hd; grind

theorem alg_in0 (R0 R1 a c d : Rat) (hR1 : 0 < R1) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    0 + R0 / (a * c) * (a * d / R1 * (c / d)) = R0 / R1 := by
  have := Rat.mul_pos ha hc; grind

section Flow
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- a choice of normalized flows `L_i → L_{i+1}` (zero for `i ≥ top`). -/
noncomputable def flowOf (P : Graded α) (hP : P.Flows) (i : Nat) : α → α → Rat :=
  if hi : i < P.top then Classical.choose (hP i hi) else fun _ _ => 0

section
variable {P : Graded α} {hP : P.Flows}

theorem flowOf_nonneg (i : Nat) (y x : α) : 0 ≤ flowOf P hP i y x := by
  unfold flowOf; split
  · exact (Classical.choose_spec (hP i ‹_›)).1 y x
  · exact Rat.le_refl

theorem flowOf_supp (i : Nat) (y x : α) (h : flowOf P hP i y x ≠ 0) : P.cov y x = true := by
  unfold flowOf at h; split at h
  · exact (Classical.choose_spec (hP i ‹_›)).2.1 y x h
  · exact absurd rfl h

theorem flowOf_out {i : Nat} (hi : i < P.top) {y : α} (hy : y ∈ P.lv i) :
    lsum (P.lv (i + 1)) (flowOf P hP i y) = 1 := by
  unfold flowOf; rw [dite_eq_left hi]; exact (Classical.choose_spec (hP i hi)).2.2.1 y hy

theorem flowOf_in {i : Nat} (hi : i < P.top) {x : α} (hx : x ∈ P.lv (i + 1)) :
    lsum (P.lv i) (fun y => flowOf P hP i y x) = (P.W i : Rat) / (P.W (i + 1) : Rat) := by
  unfold flowOf; rw [dite_eq_left hi]; exact (Classical.choose_spec (hP i hi)).2.2.2 x hx

end

variable (P : Graded α) (Q : Graded β) (hP : P.Flows) (hQ : Q.Flows) (k : Nat)

/-- `R_0 = r_k`. -/
abbrev R0 : Rat := rsum (al P.ws Q.ws k) (P.top + 1)
/-- `R_1 = r_{k+1}`. -/
abbrev R1 : Rat := rsum (be P.ws Q.ws k) (P.top + 1)

/-- `g_i` (zero for `i > top_P`). -/
def gP (i : Nat) : Rat := if i ≤ P.top then gg P.ws Q.ws k (P.top + 1) i else 0
/-- `h_i` (zero for `i > top_P`). -/
def hQ' (i : Nat) : Rat := if i ≤ P.top then hh P.ws Q.ws k (P.top + 1) i else 0

/-- the common factor `r_k / (p_i q_{k-i})` at `(x, y) ∈ P_i × Q_{k-i}`. -/
def cc (z : α × β) : Rat := R0 P Q k / ((P.W (P.rk z.1) : Rat) * (Q.W (Q.rk z.2) : Rat))

/-- the part of the flow moving the first coordinate: `g_i f^P_i(x,x') / q_{k-i}` (times `r_k`). -/
noncomputable def pf1 (z z' : α × β) : Rat :=
  cc P Q k z * (if z.2 = z'.2 then gP P Q k (P.rk z.1) * flowOf P hP (P.rk z.1) z.1 z'.1 else 0)

/-- the part of the flow moving the second coordinate: `h_i f^Q_{k-i}(y,y') / p_i` (times `r_k`). -/
noncomputable def pf2 (z z' : α × β) : Rat :=
  cc P Q k z * (if z.1 = z'.1 then hQ' P Q k (P.rk z.1) * flowOf Q hQ (Q.rk z.2) z.2 z'.2 else 0)

/-- the normalized flow `r_k F` of the paper, from level `k` to level `k+1` of `P × Q`. -/
noncomputable def pflow (z z' : α × β) : Rat := pf1 P Q hP k z z' + pf2 P Q hQ k z z'

variable {P Q}

theorem R0_eq : R0 P Q k = ((prod P Q).W k : Rat) := (prod_W P Q k).symm

theorem R1_eq : R1 P Q k = ((prod P Q).W (k + 1) : Rat) := by
  rw [prod_W]; unfold conv; apply rsum_congr; intro t _
  simp only [be]; rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]

theorem al_val {i : Nat} (hi : i ≤ k) :
    al P.ws Q.ws k i = (P.W i : Rat) * (Q.W (k - i) : Rat) := by
  simp only [al]; rw [Graded.ws_nat, Graded.ws_sub hi]

theorem be_val {i : Nat} (hi : i ≤ k + 1) :
    be P.ws Q.ws k i = (P.W i : Rat) * (Q.W (k + 1 - i) : Rat) := by
  simp only [be]
  rw [Graded.ws_nat, show (k : Int) + 1 - i = ((k + 1 : Nat) : Int) - i by omega, Graded.ws_sub hi]

variable (hPl : P.LC) (hQl : Q.LC) {k} (hk : k < P.top + Q.top)
include hPl hQl hk

theorem R0_pos : 0 < R0 P Q k := by
  rw [R0_eq]; exact Rat.natCast_pos.mpr (Graded.W_pos (P := prod P Q) (by simp [prod]; omega))

theorem R1_pos : 0 < R1 P Q k := by
  rw [R1_eq]; exact Rat.natCast_pos.mpr (Graded.W_pos (P := prod P Q) (by simp [prod]; omega))

theorem gP_nonneg (i : Nat) : 0 ≤ gP P Q k i := by
  unfold gP; split
  · exact gg_nonneg k Graded.ws_nonneg (Graded.ws_strong hQl) (R0_pos hPl hQl hk)
      (R1_pos hPl hQl hk) (by omega)
  · exact Rat.le_refl

theorem hQ'_nonneg (i : Nat) : 0 ≤ hQ' P Q k i := by
  unfold hQ'; split
  · exact hh_nonneg k Graded.ws_nonneg Graded.ws_nonneg (Graded.ws_strong hPl) (R0_pos hPl hQl hk)
      (R1_pos hPl hQl hk) (by omega)
  · exact Rat.le_refl

theorem gP_top : gP P Q k P.top = 0 := by
  unfold gP; rw [ite_eq_left (Nat.le_refl _)]
  exact gg_last k (R0_pos hPl hQl hk) (R1_pos hPl hQl hk) _ rfl

omit hPl hQl hk in
theorem gh_sum {i : Nat} (hi : i ≤ P.top) :
    gP P Q k i + hQ' P Q k i = al P.ws Q.ws k i / R0 P Q k := by
  unfold gP hQ'; rw [ite_eq_left hi, ite_eq_left hi]; exact gg_add_hh k _ i

omit hPl hQl hk in
theorem gh_succ {i : Nat} (hi : i + 1 ≤ P.top) :
    gP P Q k i + hQ' P Q k (i + 1) = be P.ws Q.ws k (i + 1) / R1 P Q k := by
  unfold gP hQ'; rw [ite_eq_left (by omega), ite_eq_left hi]; exact gg_add_hh_succ k _ i

omit hPl hQl hk in
theorem h_zero : hQ' P Q k 0 = be P.ws Q.ws k 0 / R1 P Q k := by
  unfold hQ'; rw [ite_eq_left (Nat.zero_le _)]; exact hh_zero k _

theorem h_le_al {i : Nat} (hi : i ≤ P.top) : hQ' P Q k i ≤ al P.ws Q.ws k i / R0 P Q k := by
  rw [← gh_sum hi]; have := gP_nonneg hPl hQl hk i; grind

theorem h_le_be {i : Nat} (hi : i ≤ P.top) : hQ' P Q k i ≤ be P.ws Q.ws k i / R1 P Q k := by
  cases i with
  | zero => rw [h_zero]; exact Rat.le_refl
  | succ i => rw [← gh_succ hi]; have := gP_nonneg hPl hQl hk i; grind

omit hPl hQl hk in
theorem cc_nonneg (z : α × β) : 0 ≤ cc P Q k z :=
  div_nonneg' (rsum_nonneg (fun _ _ => Rat.mul_nonneg (Graded.ws_nonneg _) (Graded.ws_nonneg _)))
    (Rat.mul_nonneg (natCast_nonneg _) (natCast_nonneg _))

theorem pflow_out {z : α × β} (hz : z ∈ plv P Q k) :
    lsum (plv P Q (k + 1)) (pflow P Q hP hQ k z) = 1 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨i, hi, hx, hy⟩ := mem_plv.mp hz
  simp only at hx hy
  have rx := P.rk_lv i x hx
  have ry := Q.rk_lv _ y hy
  have hiP := Graded.le_top_of_mem hx
  have hiQ := Graded.le_top_of_mem hy
  have S1 : lsum (plv P Q (k + 1)) (pf1 P Q hP k (x, y)) = cc P Q k (x, y) * gP P Q k i := by
    unfold pf1
    rw [lsum_mul_left, lsum_plv]
    congr 1
    simp only [rx]
    rw [rsum_congr (g := fun j => if j = i + 1 then
        lsum (P.lv j) (fun x' => gP P Q k i * flowOf P hP i x x') else 0)]
    · rw [rsum_ite, ite_eq_left (by omega), lsum_mul_left]
      by_cases ht : i < P.top
      · rw [flowOf_out ht hx]; grind
      · have : i = P.top := by omega
        subst this; rw [gP_top hPl hQl hk, rzero_mul]
    · intro j _
      simp only [Graded.lsum_lv_ite, lsum_ite_const]
      have : y ∈ Q.lv (k + 1 - j) ↔ j = i + 1 := by rw [Graded.mem_lv_iff hy]; omega
      simp only [this]
  have S2 : lsum (plv P Q (k + 1)) (pf2 P Q hQ k (x, y)) = cc P Q k (x, y) * hQ' P Q k i := by
    unfold pf2
    rw [lsum_mul_left, lsum_plv]
    congr 1
    simp only [rx, ry]
    rw [rsum_congr (g := fun j => if j = i then
        lsum (Q.lv (k + 1 - j)) (fun y' => hQ' P Q k i * flowOf Q hQ (k - i) y y') else 0)]
    · rw [rsum_ite, ite_eq_left (by omega), lsum_mul_left]
      by_cases ht : k - i < Q.top
      · rw [show k + 1 - i = k - i + 1 by omega, flowOf_out ht hy]; grind
      · have h1 := h_le_be hPl hQl hk hiP
        have h2 := hQ'_nonneg hPl hQl hk i
        rw [be_val (k := k) (by omega), Graded.W_zero (P := Q) (i := k + 1 - i) (by omega)] at h1
        have : hQ' P Q k i = 0 := by simp at h1; grind
        rw [this, rzero_mul]
    · intro j _
      simp only [lsum_ite_const, Graded.lsum_lv_ite]
      have : x ∈ P.lv j ↔ j = i := Graded.mem_lv_iff hx
      simp only [this]
  unfold pflow
  rw [lsum_add, S1, S2]
  have hs := gh_sum (Q := Q) (k := k) hiP
  rw [al_val (k := k) (by omega)] at hs
  have ha : (0 : Rat) < P.W i := Rat.natCast_pos.mpr (Graded.W_pos hiP)
  have hb : (0 : Rat) < Q.W (k - i) := Rat.natCast_pos.mpr (Graded.W_pos hiQ)
  unfold cc
  simp only [rx, ry]
  exact alg_out _ _ _ _ (R0_pos hPl hQl hk) (Rat.mul_pos ha hb) hs

theorem pflow_in {z' : α × β} (hz' : z' ∈ plv P Q (k + 1)) :
    lsum (plv P Q k) (fun z => pflow P Q hP hQ k z z') = R0 P Q k / R1 P Q k := by
  obtain ⟨x', y'⟩ := z'
  obtain ⟨i, hi, hx', hy'⟩ := mem_plv.mp hz'
  simp only at hx' hy'
  have hiP := Graded.le_top_of_mem hx'
  have hiQ := Graded.le_top_of_mem hy'
  have T1 : lsum (plv P Q k) (fun z => pf1 P Q hP k z (x', y')) =
      rsum (fun j => if j + 1 = i then R0 P Q k / ((P.W j : Rat) * (Q.W (k - j) : Rat)) *
        (gP P Q k j * lsum (P.lv j) (fun x => flowOf P hP j x x')) else 0) (k + 1) := by
    rw [lsum_plv]; apply rsum_congr; intro j _
    rw [lsum_congr (fun x hx => lsum_congr (fun y hy => by
      show pf1 P Q hP k (x, y) (x', y') = R0 P Q k / ((P.W j : Rat) * (Q.W (k - j) : Rat)) *
        (if y = y' then gP P Q k j * flowOf P hP j x x' else 0)
      unfold pf1 cc; simp only [P.rk_lv j x hx, Q.rk_lv _ y hy]))]
    simp only [rmul_ite, Graded.lsum_lv_ite', lsum_ite_const]
    have : y' ∈ Q.lv (k - j) ↔ j + 1 = i := by rw [Graded.mem_lv_iff hy']; omega
    simp only [this, lsum_mul_left]
  have T2 : lsum (plv P Q k) (fun z => pf2 P Q hQ k z (x', y')) =
      if i < k + 1 then R0 P Q k / ((P.W i : Rat) * (Q.W (k - i) : Rat)) *
        (hQ' P Q k i * lsum (Q.lv (k - i)) (fun y => flowOf Q hQ (k - i) y y')) else 0 := by
    rw [lsum_plv, ← rsum_ite (fun j => R0 P Q k / ((P.W j : Rat) * (Q.W (k - j) : Rat)) *
        (hQ' P Q k j * lsum (Q.lv (k - j)) (fun y => flowOf Q hQ (k - j) y y')))]
    apply rsum_congr; intro j _
    rw [lsum_congr (fun x hx => lsum_congr (fun y hy => by
      show pf2 P Q hQ k (x, y) (x', y') = R0 P Q k / ((P.W j : Rat) * (Q.W (k - j) : Rat)) *
        (if x = x' then hQ' P Q k j * flowOf Q hQ (k - j) y y' else 0)
      unfold pf2 cc; simp only [P.rk_lv j x hx, Q.rk_lv _ y hy]))]
    simp only [rmul_ite, lsum_ite_const, Graded.lsum_lv_ite']
    have : x' ∈ P.lv j ↔ j = i := Graded.mem_lv_iff hx'
    simp only [this, lsum_mul_left]
  unfold pflow
  rw [lsum_add, T1, T2]
  have hR0 := R0_pos hPl hQl hk
  have hR1 := R1_pos hPl hQl hk
  have hPi : (0 : Rat) < P.W i := Rat.natCast_pos.mpr (Graded.W_pos hiP)
  have hQi : (0 : Rat) < Q.W (k + 1 - i) := Rat.natCast_pos.mpr (Graded.W_pos hiQ)
  cases i with
  | zero =>
    have z : rsum (fun j => if j + 1 = 0 then R0 P Q k / ((P.W j : Rat) * (Q.W (k - j) : Rat)) *
        (gP P Q k j * lsum (P.lv j) (fun x => flowOf P hP j x x')) else 0) (k + 1) = 0 :=
      lsum_eq_zero (fun j _ => by simp)
    rw [z, ite_eq_left (by omega)]
    have hk' : k - 0 < Q.top := by omega
    rw [flowOf_in hk' (by simpa using hy'), h_zero, be_val (k := k) (by omega)]
    simp only [Nat.sub_zero] at *
    exact alg_in0 _ _ _ _ _ hR1 hPi (Rat.natCast_pos.mpr (Graded.W_pos (by omega))) hQi
  | succ i =>
    rw [rsum_congr (g := fun j => if j = i then R0 P Q k / ((P.W j : Rat) * (Q.W (k - j) : Rat)) *
        (gP P Q k j * lsum (P.lv j) (fun x => flowOf P hP j x x')) else 0)
        (fun j _ => by
          by_cases h : j = i
          · subst h; simp
          · simp [h])]
    rw [rsum_ite, ite_eq_left (by omega), flowOf_in (by omega) hx']
    have hPi' : (0 : Rat) < P.W i := Rat.natCast_pos.mpr (Graded.W_pos (by omega))
    have hgh := gh_succ (Q := Q) (k := k) hiP
    rw [be_val (k := k) (by omega)] at hgh
    by_cases hik : i + 1 < k + 1
    · rw [ite_eq_left hik, flowOf_in (by omega)
        (by rw [show k - (i + 1) + 1 = k + 1 - (i + 1) by omega]; exact hy')]
      have hQi' : (0 : Rat) < Q.W (k - (i + 1)) := Rat.natCast_pos.mpr (Graded.W_pos (by omega))
      rw [show k - i = k + 1 - (i + 1) by omega, show k - (i + 1) + 1 = k + 1 - (i + 1) by omega]
      exact alg_in _ _ _ _ _ _ _ _ hR1 hPi' hPi hQi' hQi hgh
    · rw [ite_eq_right hik]
      have h1 := h_le_al hPl hQl hk hiP
      have h2 := hQ'_nonneg hPl hQl hk (i + 1)
      have e0 : al P.ws Q.ws k (i + 1) = 0 := by
        simp only [al]; rw [Graded.ws_neg (P := Q) (by omega), rmul_zero]
      rw [e0, Rat.div_def, rzero_mul] at h1
      have h0 : hQ' P Q k (i + 1) = 0 := by grind
      rw [h0] at hgh
      rw [show k - i = k + 1 - (i + 1) by omega]
      exact alg_in_last _ _ _ _ _ _ hR1 hPi' hPi hQi hgh

end Flow

/-! ### `teo:producto` -/

section Main
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- `teo:producto`, normalized flows: if `P` and `Q` have normalized flows between consecutive
levels and log-concave Whitney numbers, so does `P × Q` (the flow `r_k F` of the paper). -/
theorem prod_flows {P : Graded α} {Q : Graded β} (hP : P.Flows) (hQ : Q.Flows) (hPl : P.LC)
    (hQl : Q.LC) : (prod P Q).Flows := by
  intro k hk
  have hk' : k < P.top + Q.top := hk
  refine ⟨pflow P Q hP hQ k, ?_, ?_, ?_, ?_⟩
  · intro z z'
    unfold pflow pf1 pf2
    have c0 := cc_nonneg (P := P) (Q := Q) (k := k) z
    have n1 : 0 ≤ (if z.2 = z'.2 then gP P Q k (P.rk z.1) * flowOf P hP (P.rk z.1) z.1 z'.1
        else 0) := by
      split
      · exact Rat.mul_nonneg (gP_nonneg hPl hQl hk' _) (flowOf_nonneg _ _ _)
      · exact Rat.le_refl
    have n2 : 0 ≤ (if z.1 = z'.1 then hQ' P Q k (P.rk z.1) * flowOf Q hQ (Q.rk z.2) z.2 z'.2
        else 0) := by
      split
      · exact Rat.mul_nonneg (hQ'_nonneg hPl hQl hk' _) (flowOf_nonneg _ _ _)
      · exact Rat.le_refl
    have := Rat.mul_nonneg c0 n1
    have := Rat.mul_nonneg c0 n2
    grind
  · intro z z' h
    show ((P.cov z.1 z'.1 && decide (z.2 = z'.2)) || (decide (z.1 = z'.1) && Q.cov z.2 z'.2)) = true
    unfold pflow pf1 pf2 at h
    by_cases e2 : z.2 = z'.2 ∧ flowOf P hP (P.rk z.1) z.1 z'.1 ≠ 0
    · simp [flowOf_supp _ _ _ e2.2, e2.1]
    by_cases e1 : z.1 = z'.1 ∧ flowOf Q hQ (Q.rk z.2) z.2 z'.2 ≠ 0
    · simp [flowOf_supp _ _ _ e1.2, e1.1]
    exfalso; apply h
    have a1 : (if z.2 = z'.2 then gP P Q k (P.rk z.1) * flowOf P hP (P.rk z.1) z.1 z'.1
        else 0) = 0 := by
      split
      · have : flowOf P hP (P.rk z.1) z.1 z'.1 = 0 :=
          Classical.byContradiction (fun hne => e2 ⟨‹_›, hne⟩)
        rw [this, rmul_zero]
      · rfl
    have a2 : (if z.1 = z'.1 then hQ' P Q k (P.rk z.1) * flowOf Q hQ (Q.rk z.2) z.2 z'.2
        else 0) = 0 := by
      split
      · have : flowOf Q hQ (Q.rk z.2) z.2 z'.2 = 0 :=
          Classical.byContradiction (fun hne => e1 ⟨‹_›, hne⟩)
        rw [this, rmul_zero]
      · rfl
    rw [a1, a2, rmul_zero, radd_zero]
  · intro z hz
    exact pflow_out hP hQ hPl hQl hk' hz
  · intro z hz
    show lsum (plv P Q k) _ = _
    rw [pflow_in hP hQ hPl hQl hk' hz, R0_eq, R1_eq]

end Main

/-! ### `lema:flujonormal` (a normalized flow gives the normalized matching property) -/

section Hall
variable {α : Type}

theorem lsum_filter_split (l : List α) (p : α → Bool) (g : α → Rat) :
    lsum l g = lsum (l.filter p) g + lsum (l.filter (fun x => !p x)) g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.not_false, lsum_cons, ite_true]
      simp only [Bool.false_eq_true, ite_false]; rw [ih]; grind
    · simp only [List.filter_cons, h, Bool.not_true, lsum_cons, ite_true]
      simp only [Bool.false_eq_true, ite_false]; rw [ih]; grind

theorem lsum_ind [DecidableEq α] {A L : List α} (hA : A.Nodup) (hL : L.Nodup)
    (hAL : ∀ y ∈ A, y ∈ L) (g : α → Rat) :
    lsum L (fun x => if x ∈ A then g x else 0) = lsum A g := by
  induction A with
  | nil => simp only [List.not_mem_nil, ite_false]; exact lsum_eq_zero (fun _ _ => rfl)
  | cons a A ih =>
    rw [List.nodup_cons] at hA
    have e : lsum L (fun x => if x ∈ a :: A then g x else 0) =
        lsum L (fun x => (if x = a then g x else 0) + (if x ∈ A then g x else 0)) := by
      apply lsum_congr; intro x _
      by_cases h1 : x = a
      · subst h1; simp [hA.1]
      · simp [h1]
    rw [e, lsum_add, lsum_ite_eq' hL, ite_eq_left (hAL a (by simp)),
      ih hA.2 (fun y hy => hAL y (by simp [hy])), lsum_cons]

theorem lsum_sub_le [DecidableEq α] {A L : List α} (hA : A.Nodup) (hL : L.Nodup)
    (hAL : ∀ y ∈ A, y ∈ L) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) : lsum A g ≤ lsum L g := by
  rw [← lsum_ind hA hL hAL g]
  apply lsum_le; intro x _
  split
  · exact Rat.le_refl
  · exact hg x

namespace Graded
variable [DecidableEq α] {P : Graded α}

/-- `lema:flujonormal` (⇐): a normalized flow between `L_k` and `L_{k+1}` gives
`|N(A)| / |L_{k+1}| ≥ |A| / |L_k|` for every `A ⊆ L_k`. -/
theorem pen_of_flow {k : Nat} (h : P.NFlow k) : P.PENat k := by
  obtain ⟨f, f0, fs, fo, fi⟩ := h
  intro A hA hAs
  by_cases hW : P.W (k + 1) = 0
  · rw [hW, Nat.mul_zero]; exact Nat.zero_le _
  have hW' : (0 : Rat) < P.W (k + 1) := Rat.natCast_pos.mpr (by omega)
  let p : α → Bool := fun x => A.any (fun y => P.cov y x)
  -- `|A| = ∑_{y ∈ A} ∑_{x ∈ N(A)} f y x`
  have e1 : (A.length : Rat) = lsum A (fun y => lsum (P.nbhd k A) (f y)) := by
    rw [← lsum_one]
    apply lsum_congr; intro y hy
    rw [← fo y (hAs y hy), lsum_filter_split _ p]
    have : lsum ((P.lv (k + 1)).filter (fun x => !p x)) (f y) = 0 := by
      apply lsum_eq_zero; intro x hx
      rw [List.mem_filter] at hx
      apply Classical.byContradiction; intro hne
      have hc := fs y x hne
      have : p x = true := List.any_eq_true.mpr ⟨y, hy, hc⟩
      rw [this] at hx; simp at hx
    rw [this, radd_zero]; rfl
  -- `≤ ∑_{x ∈ N(A)} ∑_{y ∈ L_k} f y x = |N(A)| p_k / p_{k+1}`
  have e2 : lsum A (fun y => lsum (P.nbhd k A) (f y)) ≤
      ((P.nbhd k A).length : Rat) * ((P.W k : Rat) / (P.W (k + 1) : Rat)) := by
    rw [lsum_comm, ← lsum_const]
    apply lsum_le; intro x hx
    have hx' : x ∈ P.lv (k + 1) := (List.mem_filter.mp hx).1
    rw [← fi x hx']
    exact lsum_sub_le hA (P.nodup k) hAs (fun y => f0 y x)
  have e3 : (A.length : Rat) * P.W (k + 1) ≤ ((P.nbhd k A).length : Rat) * P.W k := by
    have e12 : (A.length : Rat) ≤
        ((P.nbhd k A).length : Rat) * ((P.W k : Rat) / (P.W (k + 1) : Rat)) := by
      rw [e1]; exact e2
    have := Rat.mul_le_mul_of_nonneg_right e12 (Rat.le_of_lt hW')
    have hi : (P.W (k + 1) : Rat) * (P.W (k + 1) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    rw [Rat.div_def] at this
    grind
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_le_natCast] at e3
  exact e3

theorem pen_of_flows (h : P.Flows) : P.PEN := fun k hk => pen_of_flow (h k hk)

end Graded
end Hall

/-- **`teo:producto`** (Harper; Hsieh–Kleitman).  If the graded posets `P` and `Q` have
normalized flows between consecutive levels (equivalently, by `lema:flujonormal`, the normalized
matching property PEN) and log-concave Whitney numbers without internal zeros, then `P × Q` has
normalized flows, hence PEN, and log-concave Whitney numbers `r_k = ∑_i p_i q_{k-i}`. -/
theorem teo_producto {α β : Type} [DecidableEq α] [DecidableEq β] {P : Graded α} {Q : Graded β}
    (hP : P.Flows) (hQ : Q.Flows) (hPl : P.LC) (hQl : Q.LC) :
    (prod P Q).Flows ∧ (prod P Q).PEN ∧ (prod P Q).LC ∧
      ∀ k, ((prod P Q).W k : Rat) =
        rsum (fun i => (P.W i : Rat) * (Q.W (k - i) : Rat)) (k + 1) := by
  refine ⟨prod_flows hP hQ hPl hQl, Graded.pen_of_flows (prod_flows hP hQ hPl hQl),
    prod_LC hPl hQl, fun k => ?_⟩
  show (((plv P Q k).length : Nat) : Rat) = _
  rw [← lsum_one, lsum_plv]
  apply rsum_congr; intro t _
  simp only [lsum_one, lsum_const]
  rfl

/-! ### Chains, transport along an injection, and products of chains (`corol:productocadenas`) -/

/-- the chain `[0, r]`. -/
def chain (r : Nat) : Graded Nat where
  top := r
  lv i := if i ≤ r then [i] else []
  rk i := i
  cov a b := b == a + 1
  nodup i := by split <;> simp
  rk_lv i x h := by split at h <;> simp_all
  pos i h := by simp [h]
  zero i h := by simp; omega

theorem chain_W (r i : Nat) : (chain r).W i = if i ≤ r then 1 else 0 := by
  simp only [Graded.W, chain]; split <;> rfl

theorem chain_LC (r : Nat) : (chain r).LC := by
  intro i; simp only [chain_W]
  split <;> split <;> split <;> omega

theorem chain_flows (r : Nat) : (chain r).Flows := by
  intro k hk
  have hk' : k < r := hk
  refine ⟨fun y x => if x = y + 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro y x
    show 0 ≤ (if x = y + 1 then (1 : Rat) else 0)
    split
    · exact Rat.le_of_lt (by decide)
    · exact Rat.le_refl
  · intro y x h
    show (x == y + 1) = true
    by_cases e : x = y + 1
    · simp [e]
    · simp [e] at h
  · intro y hy
    have : y = k := by simp [chain, show k ≤ r by omega] at hy; exact hy
    subst this
    simp [chain, show y + 1 ≤ r by omega, lsum]
  · intro x hx
    have : x = k + 1 := by simp [chain, show k + 1 ≤ r by omega] at hx; exact hx
    subst this
    rw [chain_W, chain_W, ite_eq_left (by omega), ite_eq_left (by omega)]
    simp [chain, show k ≤ r by omega, lsum]
    grind

namespace Graded
variable {α γ : Type}

/-- transport of a graded poset along an injection `e` with left inverse `d`. -/
def transport (P : Graded α) (e : α → γ) (d : γ → α) (hde : ∀ x, d (e x) = x) : Graded γ where
  top := P.top
  lv i := (P.lv i).map e
  rk z := P.rk (d z)
  cov a b := P.cov (d a) (d b)
  nodup i := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact (P.nodup i).imp (fun h he => h (by have := congrArg d he; rwa [hde, hde] at this))
  rk_lv i z h := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    rw [hde]; exact P.rk_lv i x hx
  pos i h := by
    have := P.pos i h
    intro h'; exact this (List.map_eq_nil_iff.mp h')
  zero i h := by simp [P.zero i h]

variable {P : Graded α} {e : α → γ} {d : γ → α} {hde : ∀ x, d (e x) = x}

theorem transport_W (i : Nat) : (P.transport e d hde).W i = P.W i := by
  simp [W, transport]

theorem transport_LC (h : P.LC) : (P.transport e d hde).LC := by
  intro i; simp only [transport_W]; exact h i

theorem transport_flows (h : P.Flows) : (P.transport e d hde).Flows := by
  intro k hk
  obtain ⟨f, f0, fs, fo, fi⟩ := h k hk
  refine ⟨fun a b => f (d a) (d b), fun a b => f0 _ _, fun a b hne => fs _ _ hne, ?_, ?_⟩
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
    show lsum ((P.lv (k + 1)).map e) _ = 1
    rw [lsum_map]; simp only [hde]; exact fo y0 hy0
  · intro x hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    show lsum ((P.lv k).map e) _ = _
    rw [lsum_map, transport_W, transport_W]; simp only [hde]; exact fi x0 hx0

end Graded

/-- the one-point poset `{[]}` (the empty product). -/
def point : Graded (List Nat) where
  top := 0
  lv i := if i = 0 then [[]] else []
  rk _ := 0
  cov _ _ := false
  nodup i := by split <;> simp
  rk_lv i x h := by split at h <;> simp_all
  pos i h := by simp [show i = 0 by omega]
  zero i h := by simp; omega

/-- the product of chains `[0, r_1] × ⋯ × [0, r_a]`, as vectors `(x_1, …, x_a)`. -/
def box : List Nat → Graded (List Nat)
  | [] => point
  | r :: rs => (prod (chain r) (box rs)).transport (fun z => z.1 :: z.2)
      (fun l => (l.headD 0, l.tail)) (fun _ => rfl)

theorem box_top : ∀ rs : List Nat, (box rs).top = rs.sum
  | [] => rfl
  | r :: rs => by
    show r + (box rs).top = _
    rw [box_top rs, List.sum_cons]

/-- **`corol:productocadenas`**: every product of chains `[0, r_1] × ⋯ × [0, r_a]` has normalized
flows between consecutive levels, hence PEN, and log-concave Whitney numbers. -/
theorem corol_productocadenas : ∀ rs : List Nat,
    (box rs).Flows ∧ (box rs).PEN ∧ (box rs).LC
  | [] => by
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
      ?_⟩
    intro i
    show (point.lv i).length * (point.lv (i + 2)).length ≤
      (point.lv (i + 1)).length * (point.lv (i + 1)).length
    simp [point]
  | r :: rs => by
    obtain ⟨h1, _, h3⟩ := corol_productocadenas rs
    have hf : (box (r :: rs)).Flows :=
      Graded.transport_flows (prod_flows (chain_flows r) h1 (chain_LC r) h3)
    exact ⟨hf, Graded.pen_of_flows hf, Graded.transport_LC (prod_LC (chain_LC r) h3)⟩

/-! ### The cube `[0,3]^a` of the cascade (`teo:cascada`) -/

/-- `x ∈ [0, r_1] × ⋯ × [0, r_a]`. -/
def inBox : List Nat → List Nat → Prop
  | [], [] => True
  | r :: rs, c :: x => c ≤ r ∧ inBox rs x
  | _, _ => False

theorem mem_box : ∀ (rs : List Nat) (d : Nat) (x : List Nat),
    x ∈ (box rs).lv d ↔ inBox rs x ∧ x.sum = d
  | [], d, x => by
    show x ∈ (if d = 0 then [[]] else []) ↔ _
    cases x with
    | nil => by_cases h : d = 0 <;> simp [h, inBox] <;> omega
    | cons c x => by_cases h : d = 0 <;> simp [h, inBox]
  | r :: rs, d, x => by
    show x ∈ (plv (chain r) (box rs) d).map (fun z => z.1 :: z.2) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨c, v⟩, hz, rfl⟩
      obtain ⟨i, hi, h1, h2⟩ := mem_plv.mp hz
      dsimp only at h1 h2 ⊢
      simp only [chain] at h1
      split at h1
      · simp only [List.mem_singleton] at h1
        subst h1
        rw [mem_box rs] at h2
        refine ⟨⟨by omega, h2.1⟩, ?_⟩
        rw [List.sum_cons, h2.2]; omega
      · simp at h1
    · intro ⟨hb, hs⟩
      cases x with
      | nil => exact absurd hb (by simp [inBox])
      | cons c v =>
        obtain ⟨hc, hv⟩ := hb
        rw [List.sum_cons] at hs
        refine ⟨(c, v), mem_plv.mpr ⟨c, by omega, ?_, ?_⟩, rfl⟩
        · simp [chain, hc]
        · rw [mem_box rs]; show inBox rs v ∧ v.sum = d - c; exact ⟨hv, by omega⟩

theorem inBox_replicate (r : Nat) : ∀ (a : Nat) (x : List Nat),
    inBox (List.replicate a r) x ↔ Cubos.Box r a x
  | 0, [] => by simp [inBox, Cubos.Box]
  | 0, c :: x => by simp [inBox, Cubos.Box]
  | a + 1, [] => by simp [inBox, Cubos.Box, List.replicate_succ]
  | a + 1, c :: x => by
    rw [List.replicate_succ, Cubos.box_cons]
    show c ≤ r ∧ inBox (List.replicate a r) x ↔ _
    rw [inBox_replicate r a x]

/-- the levels of `box (replicate a r)` are the levels `{x ∈ [0,r]^a : |x| = d}` of `Cubos`. -/
theorem mem_cube (r a d : Nat) (x : List Nat) :
    x ∈ (box (List.replicate a r)).lv d ↔ Cubos.Box r a x ∧ x.sum = d := by
  rw [mem_box, inBox_replicate]

/-- the covers of `box rs`, between vectors of the box, are those of `Cubos.Cov`. -/
theorem box_cov : ∀ (rs x y : List Nat), inBox rs x → inBox rs y →
    (box rs).cov x y = true → Cubos.Cov x y
  | [], _, _, _, _, h => by simp [box, point] at h
  | r :: rs, c :: x, c' :: y, ⟨_, hx⟩, ⟨_, hy⟩, h => by
    change ((c' == c + 1 && decide (x = y)) || (decide (c = c') && (box rs).cov x y)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact Cubos.Cov.head c x
    · subst h1; exact Cubos.Cov.tail c (box_cov rs x y hx hy h2)
  | _ :: _, [], _, h, _, _ => absurd h (by simp [inBox])
  | _ :: _, _ :: _, [], _, h, _ => absurd h (by simp [inBox])

open Classical in
/-- the normalized flow of `[0, r_1] × ⋯ × [0, r_a]` from level `d` to level `d+1`, supported on
the covers `Cubos.Cov`: out-flow `1` and in-flow `c_d / c_{d+1}`. -/
theorem box_flow (rs : List Nat) (d : Nat) (hd : d < rs.sum) :
    ∃ g : List Nat → List Nat → Rat, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≠ 0 → Cubos.Cov x y) ∧
      (∀ x ∈ (box rs).lv d, lsum ((box rs).lv (d + 1)) (g x) = 1) ∧
      (∀ y ∈ (box rs).lv (d + 1), lsum ((box rs).lv d) (fun x => g x y) =
        ((box rs).W d : Rat) / ((box rs).W (d + 1) : Rat)) := by
  obtain ⟨f, f0, fs, fo, fi⟩ := (corol_productocadenas rs).1 d (by rw [box_top]; exact hd)
  refine ⟨fun x y => if inBox rs x ∧ inBox rs y then f x y else 0, ?_, ?_, ?_, ?_⟩
  · intro x y; dsimp only; split
    · exact f0 x y
    · exact Rat.le_refl
  · intro x y h
    dsimp only at h
    split at h
    · rename_i hh; exact box_cov rs x y hh.1 hh.2 (fs x y h)
    · exact absurd rfl h
  · intro x hx
    rw [← fo x hx]
    apply lsum_congr; intro y hy
    dsimp only
    rw [ite_eq_left ⟨((mem_box rs d x).mp hx).1, ((mem_box rs (d + 1) y).mp hy).1⟩]
  · intro y hy
    rw [← fi y hy]
    apply lsum_congr; intro x hx
    dsimp only
    rw [ite_eq_left ⟨((mem_box rs d x).mp hx).1, ((mem_box rs (d + 1) y).mp hy).1⟩]

/-- the input of the cascade (`teo:cascada`): a normalized flow `g` of `R = [0,3]^a` from
`R_{e-1}` to `R_e` along the covers, with out-flow `1` and in-flow `c_{e-1} / c_e`. -/
theorem cube_flow (a e : Nat) (he1 : 1 ≤ e) (he : e ≤ 3 * a) :
    ∃ g : List Nat → List Nat → Rat, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≠ 0 → Cubos.Cov x y) ∧
      (∀ x, Cubos.Box 3 a x → x.sum = e - 1 →
        lsum ((box (List.replicate a 3)).lv e) (g x) = 1) ∧
      (∀ y, Cubos.Box 3 a y → y.sum = e →
        lsum ((box (List.replicate a 3)).lv (e - 1)) (fun x => g x y) =
          ((box (List.replicate a 3)).W (e - 1) : Rat) /
            ((box (List.replicate a 3)).W e : Rat)) := by
  have hs : ∀ a, (List.replicate a 3).sum = 3 * a := by
    intro a; induction a with
    | zero => rfl
    | succ a ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
  obtain ⟨g, g0, gs, go, gi⟩ := box_flow (List.replicate a 3) (e - 1) (by rw [hs]; omega)
  have he' : e - 1 + 1 = e := by omega
  rw [he'] at go gi
  exact ⟨g, g0, gs, fun x hx hs' => go x ((mem_cube 3 a _ x).mpr ⟨hx, hs'⟩),
    fun y hy hs' => gi y ((mem_cube 3 a _ y).mpr ⟨hy, hs'⟩)⟩

end Product

namespace Product
/-- sanity check: the Whitney numbers of `[0,3]^2` are `1,2,3,4,3,2,1`. -/
example : (List.range 7).map (box [3, 3]).W = [1, 2, 3, 4, 3, 2, 1] := by decide
end Product
