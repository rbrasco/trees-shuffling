import ShuffleStars6

/-!
# `(L_5, St_a)` for every `a`, and the two top layers for `m ≥ 7` (Lean 4 core, no Mathlib)

Companion to `wip/round18/m5/m5.tex` (`teo:cascadalarga`, `lema:familias`, `corol:criterio5todo`,
`teo:L5todo`, `prop:m7`) and `scripts/shuffle_stars7.py`.  Namespace `Cubos.LmSt`, notation of
`ShuffleStars6` (`ElM`, `EdgeM`, `OM`, `DT`).

* `ordmatch_L5` (`teo:L5todo`, Lean part): the order-matchings of `M_{4,a}` below `K(4,a)`, the
  classical injections of `[0,5]^a` below its middle and `D_5` on the band give order-matchings
  of `M_{5,a}` below `K(5,a) = 5 + ⌊5a/2⌋` (an instance of `assembly`);
* `not_DT_low` (`prop:m7`): if `y ∈ [0,m-4]^a` has rank `m + |y| = k`, the two-top-layer
  statement `DT m a k` fails: the `a+1` sources `(m,y)`, `(m-1,y+e_j)` only reach the `a`
  targets `(m,y+e_j)`; `not_DT_seven`: `D_7(a,3a+1)` fails for every `a` (the bottom of the
  band of `7`), so `conj:Dm` fails for `m = 7` wherever `N_K` is a largest level;
* `cover_poly` (`corol:criterio5todo`): `57600 (N+1) ≤ 31 N (N-3)(N-4)(N-6)` for `N ≥ 17`, the
  covering `12N ≤ a ≤ F(N)` with `N = ⌊a/12⌋`; `disp_q`, `disp_top` (the displacement bounds
  of the same corollary, cleared of denominators);
* with `native_decide`, only inside `example`s: the exact slack `a (c_e - c_{e-1}) ≥ 0.155 c_e`
  at `e = ⌊5a/2⌋` of `[0,5]^a` for `200 ≤ a ≤ 400` (`lema:analitica5`, computed range).

The long cascade (fractional flows, the monotone iteration, Hall) and the analytic lemma stay on
paper, as in `ShuffleStars3` and `ShuffleStars6`.
-/

namespace Cubos
namespace LmSt

open Cascada

/-! ### Assembly for `m = 5` -/

/-- `teo:L5todo`, Lean part: order-matchings of `M_{5,a}` below `K(5,a) = 5 + ⌊5a/2⌋` from those
of `M_{4,a}` below `K(4,a) = 2a + 4`, the injections of `[0,5]^a` below its middle and
`D_5(a,e)` on the band `2a ≤ e ≤ ⌊5a/2⌋` (rank `k = e + 4`). -/
theorem ordmatch_L5 (a : Nat)
    (L4 : ∀ k, k < 4 + 4 * a / 2 → OM 4 a k)
    (hR : ∀ d, 2 * d < 5 * a → Inj 5 a d)
    (band : ∀ e, 2 * a ≤ e → e ≤ 5 * a / 2 → DT 5 a (e + 4)) :
    ∀ k, k < 5 + 5 * a / 2 → OM 5 a k := by
  have h4 : 4 * a / 2 = 2 * a := by omega
  have h := assembly 4 a L4 hR (fun k h1 h2 => by
    have := band (k - 4) (by omega) (by omega)
    rwa [show k - 4 + 4 = k by omega] at this)
  intro k hk
  exact h k (by omega)

/-! ### The upper covers of a vector -/

/-- all vectors covering `x` (raise one coordinate). -/
def upsL : List Nat → List (List Nat)
  | [] => []
  | v :: xs => ((v + 1) :: xs) :: (upsL xs).map (v :: ·)

theorem length_upsL : ∀ x : List Nat, (upsL x).length = x.length
  | [] => rfl
  | v :: xs => by simp [upsL, length_upsL xs]

theorem mem_upsL_of_cov : ∀ {x z : List Nat}, Cov x z → z ∈ upsL x
  | _, _, Cov.head v xs => by simp [upsL]
  | _, _, Cov.tail v h => by
      simp only [upsL, List.mem_cons, List.mem_map]
      exact Or.inr ⟨_, mem_upsL_of_cov h, rfl⟩

theorem cov_of_mem_upsL : ∀ {x z : List Nat}, z ∈ upsL x → Cov x z
  | [], _, h => by simp [upsL] at h
  | v :: xs, z, h => by
      simp only [upsL, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨w, hw, rfl⟩
      · exact Cov.head v xs
      · exact Cov.tail v (cov_of_mem_upsL hw)

/-- a list without duplicates mapped by a function injective on it has no duplicates. -/
theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, hl, hf => by
      rw [List.nodup_cons] at hl
      simp only [List.map_cons]
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_on f hl.2 (fun u hu w hw h => hf u (by simp [hu]) w (by simp [hw]) h)⟩
      simp only [List.mem_map, not_exists, not_and]
      intro w hw h
      have := hf w (by simp [hw]) x (by simp) h
      subst this
      exact hl.1 hw

theorem nodup_upsL : ∀ x : List Nat, (upsL x).Nodup
  | [] => List.nodup_nil
  | v :: xs => by
      simp only [upsL]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_map, not_exists, not_and]
        intro w _ h
        simp only [List.cons.injEq] at h
        omega
      · exact nodup_map_on _ (nodup_upsL xs) (fun u _ w _ h => by simpa using h)

/-- covers raise the maximum by at most one. -/
theorem le_of_cov {b : Nat} : ∀ {x z : List Nat}, Cov x z → (∀ v ∈ x, v ≤ b) → ∀ v ∈ z, v ≤ b + 1
  | _, _, Cov.head v xs, hx => by
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · have := hx v (by simp); omega
      · have := hx w (by simp [hw]); omega
  | _, _, Cov.tail v h, hx => by
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · have := hx w (by simp); omega
      · exact le_of_cov h (fun u hu => hx u (by simp [hu])) w hw

/-! ### `m ≥ 7`: the two top layers do not suffice (`prop:m7`) -/

/-- If `y ∈ [0,m-4]^a` and `m + |y| = k`, then `DT m a k` fails: the `a + 1` sources `(m, y)`
and `(m-1, z)`, `z ⋗ y`, have only the `a` neighbours `(m, z)` in the graph of `D_m`. -/
theorem not_DT_low (m a k : Nat) (y : List Nat) (hm : 4 ≤ m) (hy : Box (m - 4) a y)
    (hk : m + y.sum = k) : ¬ DT m a k := by
  rintro ⟨f, hf, hi⟩
  -- the sources
  let S : List (Nat × List Nat) := (m, y) :: (upsL y).map (fun z => (m - 1, z))
  have hzbox : ∀ z ∈ upsL y, Box (m - 1) a z ∧ (∀ v ∈ z, v ≤ m - 3) ∧ z.sum = y.sum + 1 := by
    intro z hz
    have hc := cov_of_mem_upsL hz
    have hb := le_of_cov hc hy.2
    refine ⟨⟨by rw [hc.length]; exact hy.1, fun v hv => by have := hb v hv; omega⟩,
      fun v hv => by have := hb v hv; omega, hc.sum⟩
  have hSel : ∀ p ∈ S, ElM m a p ∧ m - 1 ≤ p.1 ∧ rkM p = k := by
    intro p hp
    simp only [S, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨z, hz, rfl⟩
    · exact ⟨⟨Nat.le_refl _, hy.1, fun v hv => by have := hy.2 v hv; omega⟩,
        by simp, by simp [rkM]; omega⟩
    · obtain ⟨hb, _, hs⟩ := hzbox z hz
      exact ⟨⟨by simp, hb⟩, Nat.le_refl _, by simp [rkM]; omega⟩
  -- the images lie in `T = {(m, z) : z ⋗ y}`
  let T : List (Nat × List Nat) := (upsL y).map (fun z => (m, z))
  have hsub : S.map f ⊆ T := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨hel, hlay, hrk⟩ := hSel p hp
    obtain ⟨_, _, hedge, hmem⟩ := hf p hel hlay hrk
    simp only [S, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨z, hz, rfl⟩
    · rcases hedge with ⟨h1, h2⟩ | ⟨_, _, h3⟩
      · simp only [T, List.mem_map]
        exact ⟨(f (m, y)).2, mem_upsL_of_cov h2, by apply Prod.ext <;> simp [h1]⟩
      · simp at h3
    · rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · -- inside the layer `m-1`: the image would need a coordinate `m-1`
        have hm1 := hmem (by simp at h1; exact h1)
        have := le_of_cov h2 (hzbox z hz).2.1 _ hm1
        omega
      · simp only [T, List.mem_map]
        refine ⟨z, hz, ?_⟩
        simp at h1 h2
        apply Prod.ext
        · simp; omega
        · simp [h2]
  -- `S` has no duplicates and `f` is injective on it
  have hSnd : S.Nodup := by
    simp only [S]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_on _ (nodup_upsL y) (fun u _ w _ h => by simpa using h)⟩
    simp only [List.mem_map, not_exists, not_and]
    intro z _ h
    simp only [Prod.mk.injEq] at h
    omega
  have hnd : (S.map f).Nodup := nodup_map_on f hSnd (fun p hp q hq h => by
    obtain ⟨h1, h2, h3⟩ := hSel p hp
    obtain ⟨h4, h5, h6⟩ := hSel q hq
    exact hi p q h1 h2 h3 h4 h5 h6 h)
  have hlen := hnd.length_le_of_subset hsub
  simp [S, T, length_upsL, hy.1] at hlen
  omega

theorem sum_replicate (n v : Nat) : (List.replicate n v).sum = n * v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

/-- `D_7(a, 3a+1)` (rank `k = 3a + 7`, the bottom of the band of `7`) fails for every `a`:
`y = (3, …, 3)`. -/
theorem not_DT_seven (a : Nat) : ¬ DT 7 a (3 * a + 7) := by
  refine not_DT_low 7 a _ (List.replicate a 3) (by omega)
    ⟨by simp, fun v hv => by simp [List.mem_replicate] at hv; omega⟩ ?_
  rw [sum_replicate]; omega

/-! ### The arithmetic of `corol:criterio5todo` -/

/-- the covering polynomial: `F(N) = 31 N (N-3)(N-4)(N-6)/4800 ≥ 12 (N+1)` for `N ≥ 17`. -/
theorem cover_poly (N : Nat) (hN : 17 ≤ N) :
    57600 * (N + 1) ≤ 31 * N * ((N - 3) * (N - 4) * (N - 6)) := by
  have h1 : 14 * 13 ≤ (N - 3) * (N - 4) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2002 ≤ (N - 3) * (N - 4) * (N - 6) :=
    Nat.le_trans (by omega : 2002 ≤ 14 * 13 * 11) (Nat.mul_le_mul h1 (by omega))
  have h3 : 31 * N * 2002 ≤ 31 * N * ((N - 3) * (N - 4) * (N - 6)) := Nat.mul_le_mul_left _ h2
  omega

/-- `a < 12 (N+1)` with `N = ⌊a/12⌋`, hence `4800 a ≤ 31 N (N-3)(N-4)(N-6)` for `a ≥ 204`. -/
theorem cover_a (a : Nat) (ha : 204 ≤ a) :
    4800 * a ≤ 31 * (a / 12) * ((a / 12 - 3) * (a / 12 - 4) * (a / 12 - 6)) := by
  have := cover_poly (a / 12) (by omega)
  omega

/-- the displacement bound for `1 ≤ q ≤ N-1` (cleared of denominators): with `a ≥ 12N`,
`ℓ_3 ≥ a - 7N + 4 ≥ 5N + 4` and `ν = 2N`, `q/(2N) + 2N/ℓ_3 ≤ 9/10`. -/
theorem disp_q (N q l3 : Nat) (hq : q < N) (hl : 5 * N + 4 ≤ l3) :
    10 * (q * l3) + 40 * (N * N) ≤ 18 * (N * l3) := by
  have h1 : (q + 1) * l3 ≤ N * l3 := Nat.mul_le_mul_right _ (by omega)
  have h2 : N * (5 * N + 4) ≤ N * l3 := Nat.mul_le_mul_left _ hl
  have e1 : (q + 1) * l3 = q * l3 + l3 := Nat.succ_mul q l3
  have e2 : N * (5 * N + 4) = 5 * (N * N) + 4 * N := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm N 4]
  omega

/-- the load bound at `(4, x')` (`q ≤ N+1`, `a ≥ 12N`): `(N+1)(9/10)/(a-N) + 9/10 ≤ 99/100`,
i.e. `90 (N+1) ≤ 9 (a - N)`. -/
theorem disp_top (N a : Nat) (hN : 10 ≤ N) (ha : 12 * N ≤ a) : 10 * (N + 1) ≤ a - N := by
  omega

/-! ### Computed checks (`native_decide`, only in `example`s) -/

/-- one more factor `1 + q + … + q^5`. -/
def mul6 (c : Array Nat) : Array Nat :=
  let n := c.size + 5
  (Array.range n).map fun k =>
    (List.range 6).foldl (fun acc j => if j ≤ k ∧ k - j < c.size then acc + c[k - j]! else acc) 0

/-- the exact slack test at `e = ⌊5a/2⌋`: `1000 a (c_e - c_{e-1}) ≥ 155 c_e`. -/
def slackOK (c : Array Nat) (a : Nat) : Bool :=
  let e := 5 * a / 2
  1000 * a * (c[e]! - c[e - 1]!) ≥ 155 * c[e]!

/-- run the slack test for `a = lo, …, hi`, starting from the row `c` of `a0`. -/
def walk5 (lo : Nat) : Nat → Array Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, c, a =>
    let c' := mul6 c
    (decide (a + 1 < lo) || slackOK c' (a + 1)) && walk5 lo fuel c' (a + 1)

example : mul6 (mul6 #[1]) = #[1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1] := by native_decide

/-- `lema:analitica5`, computed range: `a s ≥ 0.155` at `e = ⌊5a/2⌋` for `200 ≤ a ≤ 400`. -/
example : walk5 200 400 #[1] 0 = true := by native_decide

end LmSt
end Cubos
