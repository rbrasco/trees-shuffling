import ShuffleStars3

/-!
# `(L_m, St_a)` for `m ≥ 4`: layers, strata and the assembly (Lean 4 core, no Mathlib)

Companion to `wip/round17/lm/lm.tex` (`lema:capas`, `teo:induccion`, `teo:desplazamiento`,
`teo:L4todo`) and `scripts/shuffle_stars6.py`.

`M_{m,a} = {(r,x) : x ∈ [0,r]^a, r ≤ m}` (rank `r + |x|`) is the lattice of `(L_m, St_a)`
(`lema:coordestrellas`).  Here:

* `OM m a k`: an order-matching `N_k → N_{k+1}` of `M_{m,a}` (injective, along covers);
* `DT m a k`: the two-top-layer statement `D_m(a, k-m+1)`: an injection of the elements of the
  layers `m-1, m` of rank `k` into rank `k+1`, along covers, whose images in the layer `m-1`
  contain a coordinate `m-1`;
* `copy_low` (`lema:capas`): `DT m a k → OM m a k` (copy every layer `r ≤ m-2` into `r+1`);
* `extend`: an order-matching of `M_{m,a}` plus an injection of the layer `m+1` give one of
  `M_{m+1,a}` (`teo:induccion`, levels below `K(m,a)`);
* `assembly` (`teo:induccion`): order-matchings of `M_{m,a}` below `K(m,a) = m + ⌊ma/2⌋`, the
  classical injections of `[0,m+1]^a` below its middle and `DT (m+1)` on the band give
  order-matchings of `M_{m+1,a}` below `K(m+1,a)`; `ordmatch_L4` is the case `m = 3`;
* the strata facts of the displacement cascade (`teo:desplazamiento`) for an arbitrary top value
  `t` (the paper's `m`, or `m-1` on `Q = [0,m-1]^a`): `sum_le_top2`, `sum_le_top3` (the level
  bounds for `n_{m-2}` and `n_{m-3}`), `lowers_strata_gen`, `count_lowers_drop_gen`,
  `owner_eq_gen`, `top_up_gen`, and the in-degree bound of a raise (`raisesAt`, `lowersAt`,
  `mem_lowersAt_of_raise`, `length_lowersAt`);
* the criterion `corol:criterio4` for `81 ≤ a ≤ 419` on the whole band (`native_decide`, in an
  `example`), its failure at `(80, 160)`, and the polynomial step `37(a-5)(a-17) ≥ 14400 a`
  (`a ≥ 411`) of `lema:analitica4`.

The cascade itself (fractional flows, Hall) and the analytic lemma stay on paper, as in
`ShuffleStars3`; the normalized flow of `[0,m]^a` is the product theorem (`ShuffleProduct`).
-/

namespace Cubos
namespace LmSt

open Cascada

/-! ### The lattice `M_{m,a}` -/

/-- `(r, x) ∈ M_{m,a}`. -/
def ElM (m a : Nat) (p : Nat × List Nat) : Prop := p.1 ≤ m ∧ Box p.1 a p.2

/-- rank `r + |x|`. -/
def rkM (p : Nat × List Nat) : Nat := p.1 + p.2.sum

/-- covers of `M_{m,a}`: inside a layer, or the copy `(r,x) ⋖ (r+1,x)`. -/
def EdgeM (m : Nat) (p q : Nat × List Nat) : Prop :=
  (q.1 = p.1 ∧ Cov p.2 q.2) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 ∧ p.1 < m)

/-- an order-matching `N_k → N_{k+1}` of `M_{m,a}`. -/
def OM (m a k : Nat) : Prop :=
  ∃ f : Nat × List Nat → Nat × List Nat,
    (∀ p, ElM m a p → rkM p = k → ElM m a (f p) ∧ rkM (f p) = k + 1 ∧ EdgeM m p (f p)) ∧
    (∀ p q, ElM m a p → rkM p = k → ElM m a q → rkM q = k → f p = f q → p = q)

/-- the two-top-layer statement at rank `k` (paper: `D_m(a, k-m+1)`). -/
def DT (m a k : Nat) : Prop :=
  ∃ f : Nat × List Nat → Nat × List Nat,
    (∀ p, ElM m a p → m - 1 ≤ p.1 → rkM p = k →
      ElM m a (f p) ∧ rkM (f p) = k + 1 ∧ EdgeM m p (f p) ∧ ((f p).1 = m - 1 → m - 1 ∈ (f p).2)) ∧
    (∀ p q, ElM m a p → m - 1 ≤ p.1 → rkM p = k → ElM m a q → m - 1 ≤ q.1 → rkM q = k →
      f p = f q → p = q)

theorem box_mono {r s a : Nat} {x : List Nat} (h : Box r a x) (hrs : r ≤ s) : Box s a x :=
  ⟨h.1, fun v hv => Nat.le_trans (h.2 v hv) hrs⟩

theorem edge_layer {m : Nat} {p q : Nat × List Nat} (h : EdgeM m p q) : p.1 ≤ q.1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega

theorem edge_mono {m : Nat} {p q : Nat × List Nat} (h : EdgeM m p q) : EdgeM (m + 1) p q := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, by omega⟩

/-- `lema:capas`: copy the layers `r ≤ m-2`, use `DT` on the layers `m-1, m`. -/
theorem copy_low (m a k : Nat) (h : DT m a k) : OM m a k := by
  obtain ⟨f, hf, hi⟩ := h
  refine ⟨fun p => if p.1 + 1 < m then (p.1 + 1, p.2) else f p, ?_, ?_⟩
  · rintro ⟨r, x⟩ hp hr
    by_cases hlow : r + 1 < m
    · simp only [hlow, ↓reduceIte]
      refine ⟨⟨by simp; omega, box_mono hp.2 (by omega)⟩, ?_, Or.inr ⟨rfl, rfl, by simp; omega⟩⟩
      simp [rkM] at hr ⊢; omega
    · simp only [hlow, ↓reduceIte]
      obtain ⟨h1, h2, h3, _⟩ := hf (r, x) hp (by simp; omega) hr
      exact ⟨h1, h2, h3⟩
  · rintro ⟨r, x⟩ ⟨s, y⟩ hp hpr hq hqr heq
    by_cases hr : r + 1 < m <;> by_cases hs : s + 1 < m <;> simp only [hr, hs, ↓reduceIte] at heq
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, rfl⟩ := heq
      have : r = s := by omega
      subst this; rfl
    · -- `(r+1, x) = f (s, y)` with `r ≤ m-2`: the image would lie in the layer `m-1` and contain
      -- a coordinate `m-1`, impossible in `[0,r]^a`
      obtain ⟨_, _, he, hmem⟩ := hf (s, y) hq (by simp; omega) hqr
      have hl := edge_layer he
      rw [← heq] at hl hmem
      simp at hl hmem
      have := hp.2.2 (m - 1) (hmem (by omega))
      simp at this; omega
    · obtain ⟨_, _, he, hmem⟩ := hf (r, x) hp (by simp; omega) hpr
      have hl := edge_layer he
      rw [heq] at hl hmem
      simp at hl hmem
      have := hq.2.2 (m - 1) (hmem (by omega))
      simp at this; omega
    · exact hi _ _ hp (by simp; omega) hpr hq (by simp; omega) hqr heq

/-- the levels below `K(m,a)`: an order-matching of `M_{m,a}` and an injection of the new layer
`m+1` (when it meets the rank `k`) give an order-matching of `M_{m+1,a}`. -/
theorem extend (m a k : Nat) (h : OM m a k) (hR : k < m + 1 ∨ Inj (m + 1) a (k - (m + 1))) :
    OM (m + 1) a k := by
  obtain ⟨f, hf, hi⟩ := h
  -- the injection of the top layer (trivial if that layer does not meet the rank `k`)
  have hR' : ∃ g : List Nat → List Nat,
      (∀ x, Box (m + 1) a x → x.sum + (m + 1) = k → Box (m + 1) a (g x) ∧ Cov x (g x)) ∧
      (∀ x y, Box (m + 1) a x → x.sum + (m + 1) = k → Box (m + 1) a y → y.sum + (m + 1) = k →
        g x = g y → x = y) := by
    rcases hR with hk | ⟨g, hg, hgi⟩
    · exact ⟨id, fun x _ hx => by omega, fun x _ _ hx => by omega⟩
    · exact ⟨g, fun x hb hx => hg x hb (by omega),
        fun x y hx hxs hy hys => hgi x y hx (by omega) hy (by omega)⟩
  obtain ⟨g, hg, hgi⟩ := hR'
  refine ⟨fun p => if p.1 ≤ m then f p else (m + 1, g p.2), ?_, ?_⟩
  · rintro ⟨r, x⟩ hp hr
    by_cases hlow : r ≤ m
    · simp only [hlow, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := hf (r, x) ⟨hlow, hp.2⟩ hr
      exact ⟨⟨by have := h1.1; omega, h1.2⟩, h2, edge_mono h3⟩
    · simp only [hlow, ↓reduceIte]
      have hr1 : r = m + 1 := by have := hp.1; simp at this; omega
      subst hr1
      have hs : x.sum + (m + 1) = k := by simp [rkM] at hr; omega
      obtain ⟨hb, hc⟩ := hg x hp.2 hs
      refine ⟨⟨Nat.le_refl _, hb⟩, ?_, Or.inl ⟨rfl, hc⟩⟩
      simp [rkM, hc.sum]; omega
  · rintro ⟨r, x⟩ ⟨s, y⟩ hp hpr hq hqr heq
    by_cases hr : r ≤ m <;> by_cases hs : s ≤ m <;> simp only [hr, hs, ↓reduceIte] at heq
    · exact hi _ _ ⟨hr, hp.2⟩ hpr ⟨hs, hq.2⟩ hqr heq
    · have := (hf (r, x) ⟨hr, hp.2⟩ hpr).1.1
      rw [heq] at this; simp at this; omega
    · have := (hf (s, y) ⟨hs, hq.2⟩ hqr).1.1
      rw [← heq] at this; simp at this; omega
    · have hr1 : r = m + 1 := by have := hp.1; simp at this; omega
      have hs1 : s = m + 1 := by have := hq.1; simp at this; omega
      subst hr1; subst hs1
      simp only [Prod.mk.injEq, true_and] at heq ⊢
      exact hgi x y hp.2 (by simp [rkM] at hpr; omega) hq.2 (by simp [rkM] at hqr; omega) heq

theorem two_mul_div (n : Nat) : 2 * (n / 2) ≤ n := by omega

/-- `teo:induccion`: from `M_{m,a}` (order-matchings below `K(m,a) = m + ⌊ma/2⌋`), the classical
injections of `[0,m+1]^a` below its middle and the two-top-layer statement on the band
`K(m,a) ≤ k < K(m+1,a)`, order-matchings of `M_{m+1,a}` below `K(m+1,a)`. -/
theorem assembly (m a : Nat)
    (prev : ∀ k, k < m + m * a / 2 → OM m a k)
    (hR : ∀ d, 2 * d < (m + 1) * a → Inj (m + 1) a d)
    (top : ∀ k, m + m * a / 2 ≤ k → k < (m + 1) + (m + 1) * a / 2 → DT (m + 1) a k) :
    ∀ k, k < (m + 1) + (m + 1) * a / 2 → OM (m + 1) a k := by
  intro k hk
  by_cases hlo : k < m + m * a / 2
  · refine extend m a k (prev k hlo) ?_
    by_cases hk1 : k < m + 1
    · exact Or.inl hk1
    · refine Or.inr (hR _ ?_)
      have h1 := two_mul_div (m * a)
      have h2 : (m + 1) * a = m * a + a := Nat.succ_mul m a
      have ha : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h; simp at hlo; omega
        · exact h
      omega
  · exact copy_low (m + 1) a k (top k (by omega) hk)

/-- Order-matchings only (below `K`); the upper half and Stanley's criterion are in the paper.
`teo:L4todo`, Lean part: `(L₃, St_a)` below `K(3,a)` (`teo:L3todo`), the injections of
`[0,4]^a` below its middle and `D_4` on the band give order-matchings of `M_{4,a}` below
`K(4,a) = 2a + 4`.  (Above `K` the layers suffice, `lema:mitadsuperior`.) -/
theorem ordmatch_L4 (a : Nat)
    (L3 : ∀ k, k < 3 + 3 * a / 2 → OM 3 a k)
    (hR : ∀ d, 2 * d < 4 * a → Inj 4 a d)
    (band : ∀ e, 3 * a / 2 ≤ e → e ≤ 2 * a → DT 4 a (e + 3)) :
    ∀ k, k < 2 * a + 4 → OM 4 a k := by
  have h := assembly 3 a L3 hR (fun k h1 h2 => by
    have := band (k - 3) (by omega) (by omega)
    rwa [show k - 3 + 3 = k by omega] at this)
  intro k hk
  exact h k (by omega)

/-! ### Strata for an arbitrary top value `t` -/

/-- `|x| ≤ (t-2)·a + n_{t-1} + 2 n_t` on `[0,t]^a` (the bound for `n_{m-2}` with `t = m-1`). -/
theorem sum_le_top2 {t : Nat} (ht : 2 ≤ t) : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ t) →
    x.sum + 2 * x.length ≤ t * x.length + x.count (t - 1) + 2 * x.count t
  | [], _ => by simp
  | c :: x, h => by
    have hc : c ≤ t := h c (by simp)
    have ih := sum_le_top2 ht (x := x) (fun v hv => h v (by simp [hv]))
    simp only [List.sum_cons, List.length_cons, List.count_cons, Nat.mul_succ]
    by_cases h1 : c = t
    · subst h1
      have : (c == c - 1) = false := by simp; omega
      simp [this]; omega
    · by_cases h2 : c = t - 1
      · subst h2
        have : (t - 1 == t) = false := by simp; omega
        simp [this]; omega
      · have e1 : (c == t - 1) = false := by simp; omega
        have e2 : (c == t) = false := by simp; omega
        simp [e1, e2]; omega

/-- `|x| ≤ (t-3)·a + n_{t-2} + 2 n_{t-1} + 3 n_t` on `[0,t]^a` (the bound for `n_{m-3}`). -/
theorem sum_le_top3 {t : Nat} (ht : 3 ≤ t) : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ t) →
    x.sum + 3 * x.length ≤ t * x.length + x.count (t - 2) + 2 * x.count (t - 1) + 3 * x.count t
  | [], _ => by simp
  | c :: x, h => by
    have hc : c ≤ t := h c (by simp)
    have ih := sum_le_top3 ht (x := x) (fun v hv => h v (by simp [hv]))
    simp only [List.sum_cons, List.length_cons, List.count_cons, Nat.mul_succ]
    rcases (by omega : c = t ∨ c = t - 1 ∨ c = t - 2 ∨ c + 3 ≤ t) with h1 | h1 | h1 | h1
    · subst h1
      have e1 : (c == c - 1) = false := by simp; omega
      have e2 : (c == c - 2) = false := by simp; omega
      simp [e1, e2]; omega
    · subst h1
      have e1 : (t - 1 == t) = false := by simp; omega
      have e2 : (t - 1 == t - 2) = false := by simp; omega
      simp [e1, e2]; omega
    · subst h1
      have e1 : (t - 2 == t) = false := by simp; omega
      have e2 : (t - 2 == t - 1) = false := by simp; omega
      simp [e1, e2]; omega
    · have e1 : (c == t) = false := by simp; omega
      have e2 : (c == t - 1) = false := by simp; omega
      have e3 : (c == t - 2) = false := by simp; omega
      simp [e1, e2, e3]; omega

/-- the lower bound for `n_{t-1}` used for the low sources (`t = m-1`). -/
theorem second_ge {t a d : Nat} {x : List Nat} (ht : 2 ≤ t) (hb : Box t a x) (hs : x.sum = d) :
    d + 2 * a ≤ t * a + x.count (t - 1) + 2 * x.count t := by
  have := sum_le_top2 ht hb.2
  rw [hb.1, hs] at this
  exact this

/-- every lower cover keeps the number of coordinates `t` or loses one. -/
theorem lowers_strata_gen (t : Nat) : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ t) → ∀ y ∈ lowers x,
    y.count t = x.count t ∨ y.count t + 1 = x.count t
  | [], _, y, hy => by simp [lowers] at hy
  | c :: x, h, y, hy => by
    have hc : c ≤ t := h c (by simp)
    have ih := lowers_strata_gen t (x := x) (fun v hv => h v (by simp [hv]))
    simp only [lowers, List.mem_append, List.mem_map] at hy
    rcases hy with hy | ⟨z, hz, rfl⟩
    · by_cases h0 : 0 < c
      · simp [h0] at hy
        subst hy
        simp only [List.count_cons]
        by_cases hct : c = t
        · subst hct
          have : (c - 1 == c) = false := by simp; omega
          simp [this]
        · have e1 : (c - 1 == t) = false := by simp; omega
          have e2 : (c == t) = false := by simp; omega
          simp [e1, e2]
      · simp [h0] at hy
    · rcases ih z hz with h1 | h1 <;> simp only [List.count_cons] <;> omega

/-- a vector with `k` coordinates `t` (`t ≥ 1`) has exactly `k` lower covers with `k-1`. -/
theorem count_lowers_drop_gen {t : Nat} (ht : 1 ≤ t) : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ t) →
    ((lowers x).filter (fun y => y.count t + 1 == x.count t)).length = x.count t
  | [], _ => by simp [lowers]
  | c :: x, h => by
    have hc : c ≤ t := h c (by simp)
    have ih := count_lowers_drop_gen ht (x := x) (fun v hv => h v (by simp [hv]))
    have hmap : ((lowers x).map (c :: ·)).filter (fun y => y.count t + 1 == (c :: x).count t)
        = ((lowers x).filter (fun y => y.count t + 1 == x.count t)).map (c :: ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro y _
      simp only [Function.comp, List.count_cons]
      by_cases h3 : c = t <;> simp [h3] <;> omega
    simp only [lowers, List.filter_append, List.length_append, hmap, List.length_map, ih]
    by_cases h0 : 0 < c
    · by_cases hct : c = t
      · subst hct
        have : (c - 1 == c) = false := by simp; omega
        simp [h0, List.count_cons, this]; omega
      · have e1 : (c - 1 == t) = false := by simp; omega
        have e2 : (c == t) = false := by simp; omega
        simp [h0, List.count_cons, e1, e2]
    · have hc0 : c = 0 := by omega
      subst hc0
      have e2 : (0 == t) = false := by simp; omega
      simp [List.count_cons, e2]

/-- the owner of a vector with one coordinate `t`: that coordinate lowered to `t-1`. -/
def ownerG (t : Nat) (x : List Nat) : List Nat := x.map (fun v => if v = t then t - 1 else v)

theorem ownerG_of_free {t : Nat} : ∀ {x : List Nat}, x.count t = 0 → ownerG t x = x
  | [], _ => rfl
  | c :: x, h => by
    simp only [List.count_cons] at h
    have hc : c ≠ t := by intro hc; subst hc; simp at h
    have hx : x.count t = 0 := by
      by_cases hct : (c == t) = true
      · simp at hct; exact absurd hct hc
      · simp at hct; simp [hct] at h; exact h
    simp [ownerG, hc]
    exact ownerG_of_free hx

/-- a `t`-free lower cover of a vector containing `t` is its owner (stars are disjoint). -/
theorem owner_eq_gen {t : Nat} (ht : 1 ≤ t) {x y : List Nat} (h : Cov y x) (hy : y.count t = 0)
    (hx : t ∈ x) : y = ownerG t x := by
  induction h with
  | head v xs =>
    simp only [List.count_cons] at hy
    have hv : v ≠ t := by intro hv; subst hv; simp at hy
    have hxs : xs.count t = 0 := by
      by_cases hvt : (v == t) = true
      · simp at hvt; exact absurd hvt hv
      · simp at hvt; simp [hvt] at hy; exact hy
    have h3 : v + 1 = t := by
      rcases List.mem_cons.mp hx with h | h
      · omega
      · exact absurd (List.count_pos_iff.mpr h) (by omega)
    have := ownerG_of_free hxs
    simp only [ownerG] at this ⊢
    simp [this, h3]
    omega
  | @tail v xs ys h' ih =>
    simp only [List.count_cons] at hy
    have hv : v ≠ t := by intro hv; subst hv; simp at hy
    have hys : xs.count t = 0 := by
      by_cases hvt : (v == t) = true
      · simp at hvt; exact absurd hvt hv
      · simp at hvt; simp [hvt] at hy; exact hy
    have hx' : t ∈ ys := by
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h.symm hv
      · exact h
    simp [ownerG, hv]
    exact ih hys hx'

/-- vectors with a coordinate `t` form an up-set of `[0,t]^a`. -/
theorem top_up_gen {t : Nat} : ∀ {x y : List Nat}, Cov x y → (∀ v ∈ y, v ≤ t) → t ∈ x → t ∈ y
  | _, _, .head v xs, hb, h3 => by
    rcases List.mem_cons.mp h3 with h | h
    · have := hb (v + 1) (by simp); omega
    · exact List.mem_cons_of_mem _ h
  | _, _, .tail v h', hb, h3 => by
    rcases List.mem_cons.mp h3 with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (top_up_gen h' (fun w hw => hb w (by simp [hw])) h)

/-! ### Raising one value: out-degree and in-degree -/

/-- raise one coordinate equal to `v` (all choices). -/
def raisesAt (v : Nat) : List Nat → List (List Nat)
  | [] => []
  | c :: x => (if c = v then [(v + 1) :: x] else []) ++ (raisesAt v x).map (c :: ·)

/-- lower one coordinate equal to `w` (all choices). -/
def lowersAt (w : Nat) : List Nat → List (List Nat)
  | [] => []
  | c :: x => (if c = w then [(w - 1) :: x] else []) ++ (lowersAt w x).map (c :: ·)

/-- out-degree: a vector has exactly `n_v` raises of a coordinate `v`. -/
theorem length_raisesAt (v : Nat) : ∀ x : List Nat, (raisesAt v x).length = x.count v
  | [] => rfl
  | c :: x => by
    simp only [raisesAt, List.length_append, List.length_map, length_raisesAt v x, List.count_cons]
    by_cases h : c = v <;> simp [h] <;> omega

/-- in-degree: a vector has exactly `n_w` lowerings of a coordinate `w`. -/
theorem length_lowersAt (w : Nat) : ∀ x : List Nat, (lowersAt w x).length = x.count w
  | [] => rfl
  | c :: x => by
    simp only [lowersAt, List.length_append, List.length_map, length_lowersAt w x, List.count_cons]
    by_cases h : c = w <;> simp [h] <;> omega

theorem cov_of_raisesAt {v : Nat} : ∀ {x z : List Nat}, z ∈ raisesAt v x → Cov x z
  | [], z, h => by simp [raisesAt] at h
  | c :: x, z, h => by
    simp only [raisesAt, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨w, hw, rfl⟩
    · by_cases hc : c = v
      · subst hc; simp at h; subst h; exact Cov.head c x
      · simp [hc] at h
    · exact Cov.tail c (cov_of_raisesAt hw)

/-- if `z` is a raise of a coordinate `v` of `y`, then `y` is a lowering of a coordinate `v+1`
of `z`: the sources sending to `z` along such raises are at most `n_{v+1}(z)`. -/
theorem mem_lowersAt_of_raise {v : Nat} : ∀ {y z : List Nat}, z ∈ raisesAt v y →
    y ∈ lowersAt (v + 1) z
  | [], z, h => by simp [raisesAt] at h
  | c :: y, z, h => by
    simp only [raisesAt, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨w, hw, rfl⟩
    · by_cases hc : c = v
      · subst hc; simp at h; subst h; simp [lowersAt]
      · simp [hc] at h
    · simp only [lowersAt, List.mem_append, List.mem_map]
      exact Or.inr ⟨c :: y |>.tail, by simpa using mem_lowersAt_of_raise hw, rfl⟩

/-! ### The criterion for `m = 4` (computation) and the polynomial step -/

/-- multiply a coefficient array by `1 + q + q² + q³ + q⁴`. -/
def mul5 (c : Array Nat) : Array Nat :=
  Array.ofFn (n := c.size + 4) fun i =>
    (List.range 5).foldl (fun s j => if j ≤ i.val ∧ i.val - j < c.size then s + c[i.val - j]! else s) 0

/-- `corol:criterio4`: `N = ⌊(e-a)/3⌋ ≥ 3` and `(c_e - c_{e-1}) N (N-2) ≥ 2 c_e`. -/
def crit4 (c : Array Nat) (a e : Nat) : Bool :=
  let N := (e - a) / 3
  3 ≤ N && 2 * c[e]! + c[e - 1]! * (N * (N - 2)) ≤ c[e]! * (N * (N - 2))

/-- the criterion on the whole band `⌊3a/2⌋ ≤ e ≤ 2a`. -/
def bandOK (c : Array Nat) (a : Nat) : Bool :=
  (List.range (2 * a + 1 - 3 * a / 2)).all fun i => crit4 c a (3 * a / 2 + i)

/-- walk `a = a₀+1, …, a₀+n` carrying the rank numbers of `[0,4]^a`; check from `a ≥ lo`. -/
def walk (lo : Nat) : Nat → Array Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, c, a => let c' := mul5 c; (decide (a + 1 < lo) || bandOK c' (a + 1)) && walk lo n c' (a + 1)

def cubeRow : Nat → Array Nat
  | 0 => #[1]
  | a + 1 => mul5 (cubeRow a)

example : (cubeRow 2).toList = [1, 2, 3, 4, 5, 4, 3, 2, 1] := by decide

/-- the criterion holds on the whole band for `81 ≤ a ≤ 419`. -/
example : walk 81 419 #[1] 0 = true := by native_decide

/-- and fails at `(a, e) = (80, 160)` (the last failure, cf. the script). -/
example : crit4 (cubeRow 80) 80 160 = false := by native_decide

/-- the uniform step of `lema:analitica4`: `37(a-5)(a-17) ≥ 14400 a` for `a ≥ 411`. -/
theorem uniform_step (a : Nat) (ha : 411 ≤ a) : 14400 * a ≤ 37 * ((a - 5) * (a - 17)) := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 411 := ⟨a - 411, by omega⟩
  have h1 : t + 411 - 5 = t + 406 := by omega
  have h2 : t + 411 - 17 = t + 394 := by omega
  rw [h1, h2]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

end LmSt
end Cubos
