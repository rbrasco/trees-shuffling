import ShuffleStars7

/-!
# `(L_6, St_a)` for every `a`: cuts for the two top layers (Lean 4 core, no Mathlib)

Companion to `wip/round19/m6/m6.tex` (`lema:cortesm`, `corol:cortes6`, `corol:desplaz6`,
`corol:criterio6todo`, `teo:L6todo`) and `scripts/shuffle_stars8.py`.  Namespace `Cubos.LmSt`,
notation of `ShuffleStars6` (`ElM`, `EdgeM`, `OM`, `DT`).

* `DT_cut` (`lema:cortesm`, any `m ≥ 3`): cutting by the first coordinate `c`, `DT m (a+1) k`
  follows from `DT m a (k-c)` (`c ≤ m-2`), the free statement `DTf m a (k-m+1)` (no condition on
  the layer `m-1`) and an injection of `[0,m]^a` at level `k-2m`;
* `slices6` (`corol:cortes6`): the arithmetic of the non-superior values of the band of `6`;
* `ordmatch_L6` (`teo:L6todo`, Lean part): order-matchings of `M_{5,a}` below `K(5,a)`, the
  injections of `[0,6]^a` below its middle and `D_6` on the band give those of `M_{6,a}` below
  `K(6,a) = 3a + 6`;
* `cover6`, `ell3_six` (`corol:criterio6todo`, `corol:desplaz6`): the covering polynomial and the
  bound `ℓ_3 ≥ 5N+4`;
* with `native_decide`, only inside an `example`: `a s ≥ 0.115` at `e = 3a` for `300 ≤ a ≤ 400`.

The cascade, the weighted displacement and the analytic lemma stay on paper.
-/

namespace Cubos
namespace LmSt

open Cascada

/-! ### Cuts (`lema:cortesm`) -/

/-- the free two-top-layer statement: `DT` without the condition on the layer `m-1`. -/
def DTf (m a k : Nat) : Prop :=
  ∃ f : Nat × List Nat → Nat × List Nat,
    (∀ p, ElM m a p → m - 1 ≤ p.1 → rkM p = k → ElM m a (f p) ∧ rkM (f p) = k + 1 ∧ EdgeM m p (f p)) ∧
    (∀ p q, ElM m a p → m - 1 ≤ p.1 → rkM p = k → ElM m a q → m - 1 ≤ q.1 → rkM q = k →
      f p = f q → p = q)

/-- what a slice map must do: rank `j`, and the condition on the layer `m-1` if `strong`. -/
def SliceOK (m a j : Nat) (strong : Prop) (F : Nat × List Nat → Nat × List Nat) : Prop :=
  (∀ p, ElM m a p → m - 1 ≤ p.1 → rkM p = j → ElM m a (F p) ∧ rkM (F p) = j + 1 ∧
    EdgeM m p (F p) ∧ (strong → (F p).1 = m - 1 → m - 1 ∈ (F p).2)) ∧
  (∀ p q, ElM m a p → m - 1 ≤ p.1 → rkM p = j → ElM m a q → m - 1 ≤ q.1 → rkM q = j →
    F p = F q → p = q)

/-- the assembled map: slice `c ≤ m-1` by `F c`, slice `c = m` by `G` in the layer `m`. -/
def cutMap (m : Nat) (F : Nat → Nat × List Nat → Nat × List Nat) (G : List Nat → List Nat) :
    Nat × List Nat → Nat × List Nat
  | (r, c :: x) => if c ≤ m - 1 then ((F c (r, x)).1, c :: (F c (r, x)).2) else (m, c :: G x)
  | p => p

theorem cutMap_head (m : Nat) (F : Nat → Nat × List Nat → Nat × List Nat) (G : List Nat → List Nat)
    (r c : Nat) (x : List Nat) : ∃ z, cutMap m F G (r, c :: x) = ((cutMap m F G (r, c :: x)).1, c :: z) := by
  by_cases h : c ≤ m - 1
  · exact ⟨(F c (r, x)).2, by simp [cutMap, h]⟩
  · exact ⟨G x, by simp [cutMap, h]⟩

theorem elM_cons {m a r c : Nat} {x : List Nat} :
    ElM m (a + 1) (r, c :: x) ↔ c ≤ r ∧ ElM m a (r, x) := by
  simp only [ElM, box_cons]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩

theorem DT_cut (m a k : Nat) (hm : 3 ≤ m)
    (hs : ∀ c, c ≤ m - 2 → c ≤ k → DT m a (k - c))
    (hf : m - 1 ≤ k → DTf m a (k - (m - 1)))
    (hg : 2 * m ≤ k → Inj m a (k - 2 * m)) : DT m (a + 1) k := by
  have hF : ∀ c, ∃ F, c ≤ m - 1 → c ≤ k → SliceOK m a (k - c) (c ≤ m - 2) F := by
    intro c
    by_cases h2 : c ≤ m - 2
    · by_cases hk : c ≤ k
      · obtain ⟨F, h1, h3⟩ := hs c h2 hk
        exact ⟨F, fun _ _ => ⟨fun p a b d => let ⟨u, v, w, z⟩ := h1 p a b d; ⟨u, v, w, fun _ => z⟩, h3⟩⟩
      · exact ⟨id, fun _ h => absurd h hk⟩
    · by_cases hk : m - 1 ≤ k
      · obtain ⟨F, h1, h3⟩ := hf hk
        refine ⟨F, fun hc _ => ?_⟩
        have : c = m - 1 := by omega
        subst this
        exact ⟨fun p a b d => let ⟨u, v, w⟩ := h1 p a b d; ⟨u, v, w, fun h => absurd h h2⟩, h3⟩
      · exact ⟨id, fun hc h => absurd h (by omega)⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice hF
  have hG : ∃ G : List Nat → List Nat, 2 * m ≤ k →
      (∀ x, Box m a x → x.sum = k - 2 * m → Box m a (G x) ∧ Cov x (G x)) ∧
      (∀ x y, Box m a x → x.sum = k - 2 * m → Box m a y → y.sum = k - 2 * m → G x = G y → x = y) := by
    by_cases hk : 2 * m ≤ k
    · obtain ⟨G, h1, h2⟩ := hg hk; exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h => absurd h hk⟩
  obtain ⟨G, hG⟩ := hG
  refine ⟨cutMap m F G, ?_, ?_⟩
  · rintro ⟨r, _ | ⟨c, x⟩⟩ hel hl hrk
    · exact absurd hel.2.1 (by simp)
    obtain ⟨hc, hel'⟩ := elM_cons.1 hel
    simp only [rkM, List.sum_cons] at hrk
    by_cases hcm : c ≤ m - 1
    · obtain ⟨e1, e2, e3, e4⟩ := (hF c hcm (by omega)).1 (r, x) hel' hl (by simp [rkM]; omega)
      have hl' := edge_layer e3
      simp only [cutMap, hcm, ↓reduceIte]
      refine ⟨elM_cons.2 ⟨by simp at hl'; omega, e1⟩, ?_, ?_, ?_⟩
      · simp only [rkM, List.sum_cons] at e2 ⊢; omega
      · rcases e3 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, Cov.tail c h2⟩
        · exact Or.inr ⟨h1, by simp [h2], h3⟩
      · intro h
        by_cases h2 : c ≤ m - 2
        · exact List.mem_cons_of_mem _ (e4 h2 h)
        · simp; omega
    · have hc1 : c = m := by simp [ElM] at hel; omega
      have hr1 : r = m := by simp [ElM] at hel; omega
      subst hc1 hr1
      obtain ⟨gb, gc⟩ := (hG (by omega)).1 x hel'.2 (by omega)
      simp only [cutMap, hcm, ↓reduceIte]
      refine ⟨elM_cons.2 ⟨Nat.le_refl _, Nat.le_refl _, gb⟩, ?_, Or.inl ⟨rfl, Cov.tail _ gc⟩,
        fun h => absurd h (by omega)⟩
      simp only [rkM, List.sum_cons, gc.sum]; omega
  · rintro ⟨r, _ | ⟨c, x⟩⟩ ⟨r2, _ | ⟨d, y⟩⟩ hp hpl hpr hq hql hqr heq
    · exact absurd hp.2.1 (by simp)
    · exact absurd hp.2.1 (by simp)
    · exact absurd hq.2.1 (by simp)
    obtain ⟨hc, hp'⟩ := elM_cons.1 hp
    obtain ⟨hd, hq'⟩ := elM_cons.1 hq
    simp only [rkM, List.sum_cons] at hpr hqr
    have hcd : c = d := by
      obtain ⟨w, hw⟩ := cutMap_head m F G r c x
      obtain ⟨w', hw'⟩ := cutMap_head m F G r2 d y
      rw [hw, hw'] at heq
      simp at heq
      exact heq.2.1
    subst hcd
    by_cases hcm : c ≤ m - 1
    · simp only [cutMap, hcm, ↓reduceIte] at heq
      have hFe : F c (r, x) = F c (r2, y) := by
        simp at heq; exact Prod.ext heq.1 heq.2
      have := (hF c hcm (by omega)).2 (r, x) (r2, y) hp' hpl (by simp [rkM]; omega) hq' hql
        (by simp [rkM]; omega) hFe
      simp at this
      simp [this.1, this.2]
    · have h1 : r = m := by simp [ElM] at hp; omega
      have h2 : r2 = m := by simp [ElM] at hq; omega
      subst h1 h2
      simp only [cutMap, hcm, ↓reduceIte] at heq
      have hGe : G x = G y := by simpa using heq
      have := (hG (by omega)).2 x y hp'.2 (by omega) hq'.2 (by omega) hGe
      simp [this]

/-- `DT → DTf`. -/
theorem DTf_of_DT {m a k : Nat} (h : DT m a k) : DTf m a k :=
  let ⟨f, h1, h2⟩ := h
  ⟨f, fun p a b c => let ⟨u, v, w, _⟩ := h1 p a b c; ⟨u, v, w⟩, h2⟩

/-- `corol:cortes6`, arithmetic: for `⌊5(a-1)/2⌋ + 4 ≤ e ≤ 3a - 3` the slices `c ≤ 4` lie in the
band of `a-1`, the slice `5` is in the band or below the middle of `[0,5]^{a-1}`, and the top slice
is below the middle of `[0,6]^{a-1}`. -/
theorem slices6 (a e : Nat) (h1' : 5 * (a - 1) / 2 + 4 ≤ e) (h2 : e + 3 ≤ 3 * a) :
    (∀ c, c ≤ 4 → 5 * (a - 1) / 2 ≤ e - c ∧ e - c ≤ 3 * (a - 1)) ∧
    (2 * (e - 5) < 5 * (a - 1) ∨ (5 * (a - 1) / 2 ≤ e - 5 ∧ e - 5 ≤ 3 * (a - 1))) ∧
    2 * (e - 7) < 6 * (a - 1) := by
  refine ⟨fun c hc => ⟨by omega, by omega⟩, by omega, by omega⟩

/-! ### Assembly for `m = 6` -/

/-- `teo:L6todo`, Lean part. -/
theorem ordmatch_L6 (a : Nat)
    (L5 : ∀ k, k < 5 + 5 * a / 2 → OM 5 a k)
    (hR : ∀ d, 2 * d < 6 * a → Inj 6 a d)
    (band : ∀ e, 5 * a / 2 ≤ e → e ≤ 3 * a → DT 6 a (e + 5)) :
    ∀ k, k < 6 + 3 * a → OM 6 a k := by
  have h := assembly 5 a L5 hR (fun k h1 h2 => by
    have := band (k - 5) (by omega) (by omega)
    rwa [show k - 5 + 5 = k by omega] at this)
  intro k hk
  exact h k (by omega)

/-! ### The arithmetic of `corol:desplaz6` and `corol:criterio6todo` -/

/-- `ℓ_3(n) = e + 1 - 2a - 4N - 3n ≥ 5N + 4` for `n ≤ N - 1`, `a ≥ 24N`, `e ≥ ⌊5a/2⌋`. -/
theorem ell3_six (a e N n : Nat) (ha : 24 * N ≤ a) (he : 5 * a / 2 ≤ e) (hn : n + 1 ≤ N) :
    5 * N + 4 + (2 * a + 4 * N + 3 * n) ≤ e + 1 := by
  omega

/-- the covering polynomial: `576000 (N+1) ≤ 23 (N-8)(N-6)(N(N-3)(N-4) - 6)` for `N ≥ 19`. -/
theorem cover6 (N : Nat) (hN : 19 ≤ N) :
    576000 * (N + 1) ≤ 23 * ((N - 8) * (N - 6) * (N * (N - 3) * (N - 4) - 6)) := by
  have h1 : 143 ≤ (N - 8) * (N - 6) := Nat.le_trans (by omega : 143 ≤ 11 * 13) (Nat.mul_le_mul (by omega) (by omega))
  have h2 : 240 ≤ (N - 3) * (N - 4) := Nat.le_trans (by omega : 240 ≤ 16 * 15) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : N * 240 ≤ N * ((N - 3) * (N - 4)) := Nat.mul_le_mul_left _ h2
  have h4 : N * (N - 3) * (N - 4) = N * ((N - 3) * (N - 4)) := Nat.mul_assoc _ _ _
  have h5 : 143 * (240 * N - 6) ≤ (N - 8) * (N - 6) * (N * (N - 3) * (N - 4) - 6) :=
    Nat.mul_le_mul h1 (by omega)
  omega

/-! ### Computed check (`native_decide`, only in an `example`) -/

/-- one more factor `1 + q + … + q^6`. -/
def mul7 (c : Array Nat) : Array Nat :=
  (Array.range (c.size + 6)).map fun k =>
    (List.range 7).foldl (fun acc j => if j ≤ k ∧ k - j < c.size then acc + c[k - j]! else acc) 0

/-- the slack test at `e = 3a`: `1000 a (c_{3a} - c_{3a-1}) ≥ 115 c_{3a}`. -/
def slack6OK (c : Array Nat) (a : Nat) : Bool :=
  1000 * a * (c[3 * a]! - c[3 * a - 1]!) ≥ 115 * c[3 * a]!

def walk6 (lo : Nat) : Nat → Array Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, c, a =>
    let c' := mul7 c
    (decide (a + 1 < lo) || slack6OK c' (a + 1)) && walk6 lo fuel c' (a + 1)

example : mul7 (mul7 #[1]) = #[1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1] := by native_decide

/-- `lema:analitica6`, computed range: `a s ≥ 0.115` at `e = 3a` for `300 ≤ a ≤ 400`. -/
example : walk6 300 400 #[1] 0 = true := by native_decide

end LmSt
end Cubos
