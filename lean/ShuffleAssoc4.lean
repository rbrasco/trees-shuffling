import Shuffle.Assoc

/-!
# The class `(S, C_p, C_p)`: the coefficients of the extreme sizes (Lean 4 core, no Mathlib)

Companion of `extensiones_V_asociatividad.tex`, §sec:tam, and `scripts/shuffle_assoc4.py`.
For `n = p`, `P_L = x^c Ψ_S`, `P_R = 2 x^c Φ_S`; the coefficients of the extreme sizes follow
the recursions of `lema:tamgrados` on data `(m, κ, φ, ψ)` (`m = μ(A)` resp. `ν(A)`, the min/max of
`g(E) = Σ_{v∈E} (a_v - p)` over ideals `E`; `κ` the number of extremal ideals; `φ`, `ψ` the
coefficients of `x^{(p+1)m}` in `Φ_A`, `Ψ_A`). With `s = a - p + Σ_j m(A_j)`, `K = ∏κ_j`:
* `low`: `s > 0 ↦ (0,1,1,2)`; `s < 0 ↦ (s, K, ∏φ_j, ∏ψ_j)`;
  `s = 0 ↦ (0, 1+K, (1+K)^p + ∏φ_j, (1+K)^p + (1+K) + ∏ψ_j)`;
* `top`: the same with `s > 0` and `s < 0` exchanged.

Proved, for every open tree and `p ≥ 2`: `tam_key` (`lema:tamelem`,
`(1+K)^p + 2K^p ≤ 2^p K^p + 2`); `low_inv` (`prop:tambajo`: `μ ≤ 0`, `κ ≥ 1`, `φ ≥ κ^p`,
`ψ ≥ 2φ`); `top_inv` (`prop:tamalto`: also `ψ ≥ 2^{p+1}φ` if `ν ≥ 1`).

Not formalised: that the recursions compute the size polynomials (`lema:tamgrados`), the zero
sets, `lema:tamunario`, the passage to triple shuffles. `native_decide` only in `example`s.
-/

namespace Tree
namespace PTree
namespace Tam

/-- Leading data `(m, κ, φ, ψ)`. -/
structure Lead where
  m : Int
  k : Nat
  f : Nat
  s : Nat
deriving Repr, DecidableEq

def sumZ : List Int → Int
  | [] => 0
  | x :: xs => x + sumZ xs

/-- The data of a tree whose only extremal ideal is the empty one. -/
def base : Lead := ⟨0, 1, 1, 2⟩

/-- The data when both the empty ideal and ideals containing the root are extremal. -/
def merge (p K F P : Nat) : Lead := ⟨0, 1 + K, (1 + K) ^ p + F, (1 + K) ^ p + (1 + K) + P⟩

def sval (p : Nat) (l : List Lead) : Int := (l.length : Int) - (p : Int) + sumZ (l.map Lead.m)

def stepLow (p : Nat) (l : List Lead) : Lead :=
  if 0 < sval p l then base
  else if sval p l < 0 then
    ⟨sval p l, prodList (l.map Lead.k), prodList (l.map Lead.f), prodList (l.map Lead.s)⟩
  else merge p (prodList (l.map Lead.k)) (prodList (l.map Lead.f)) (prodList (l.map Lead.s))

def stepTop (p : Nat) (l : List Lead) : Lead :=
  if sval p l < 0 then base
  else if 0 < sval p l then
    ⟨sval p l, prodList (l.map Lead.k), prodList (l.map Lead.f), prodList (l.map Lead.s)⟩
  else merge p (prodList (l.map Lead.k)) (prodList (l.map Lead.f)) (prodList (l.map Lead.s))

/-- Data of the smallest size: `(μ, κ, φ, ψ)`. -/
def low (p : Nat) : PTree → Lead
  | leaf => base
  | node cs => stepLow p (cs.map (low p))

/-- Data of the largest size: `(ν, κ', φ', ψ')`. -/
def top (p : Nat) : PTree → Lead
  | leaf => base
  | node cs => stepTop p (cs.map (top p))

/-! ## The elementary inequality -/

theorem two_le_two_pow (n : Nat) (h : 1 ≤ n) : 2 ≤ 2 ^ n := by
  simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) h

/-- `(1+K)^p + 2 K^p ≤ 2^p K^p + 2` for `p ≥ 2`, `K ≥ 1` (Lemma `lema:tamelem`). -/
theorem tam_key (K : Nat) (hK : 1 ≤ K) : ∀ p, 2 ≤ p → (1 + K) ^ p + 2 * K ^ p ≤ 2 ^ p * K ^ p + 2
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
    obtain ⟨u, rfl⟩ : ∃ u, K = 1 + u := ⟨K - 1, by omega⟩
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul,
      Nat.mul_one, Nat.one_mul]
    have : 0 ≤ u * u := Nat.zero_le _
    omega
  | p + 3, _ => by
    have ih := Nat.mul_le_mul_right (1 + K) (tam_key K hK (p + 2) (by omega))
    have hKp : 1 ≤ K ^ (p + 2) := Nat.pow_pos hK
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ (p + 2) = 2 + d :=
      ⟨2 ^ (p + 2) - 2, by have := two_le_two_pow (p + 2) (by omega); omega⟩
    rw [hd] at ih
    rw [Nat.pow_succ (1 + K), Nat.pow_succ K, Nat.pow_succ 2, hd]
    generalize (1 + K) ^ (p + 2) = X at *
    generalize K ^ (p + 2) = Y at *
    have := Nat.le_mul_of_pos_right (d * Y) hK
    have := Nat.mul_le_mul_right K hKp
    grind

/-- `(1+K)^p ≤ 2^p K^p` for `K ≥ 1`. -/
theorem one_add_pow_le (K p : Nat) (hK : 1 ≤ K) : (1 + K) ^ p ≤ 2 ^ p * K ^ p := by
  rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) p

/-! ## List lemmas -/

theorem prod_k_pos : ∀ l : List Lead, (∀ r ∈ l, 1 ≤ r.k) → 1 ≤ prodList (l.map Lead.k)
  | [], _ => by simp [prodList]
  | r :: l, h => by
    simp only [List.map_cons, prodList]
    have := prod_k_pos l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h r (List.mem_cons_self ..)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem prod_pow (p : Nat) : ∀ l : List Lead, (∀ r ∈ l, r.k ^ p ≤ r.f) →
    (prodList (l.map Lead.k)) ^ p ≤ prodList (l.map Lead.f)
  | [], _ => by simp [prodList]
  | r :: l, h => by
    simp only [List.map_cons, prodList]
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (h r (List.mem_cons_self ..))
      (prod_pow p l (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem prod_two : ∀ l : List Lead, (∀ r ∈ l, 2 * r.f ≤ r.s) →
    2 ^ l.length * prodList (l.map Lead.f) ≤ prodList (l.map Lead.s)
  | [], _ => by simp [prodList]
  | r :: l, h => by
    have := Nat.mul_le_mul (h r (List.mem_cons_self ..))
      (prod_two l (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    simp only [List.map_cons, prodList, List.length_cons, Nat.pow_succ]; grind

theorem prod_le : ∀ l : List Lead, (∀ r ∈ l, 2 * r.f ≤ r.s) →
    prodList (l.map Lead.f) ≤ prodList (l.map Lead.s) := fun l h =>
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (prod_two l h)

theorem prod_big (c : Nat) : ∀ l : List Lead, (∀ r ∈ l, 2 * r.f ≤ r.s) →
    (∃ r ∈ l, c * r.f ≤ r.s) → c * prodList (l.map Lead.f) ≤ prodList (l.map Lead.s)
  | [], _, ⟨_, hr, _⟩ => by simp at hr
  | r :: l, h, ⟨x, hx, hc⟩ => by
    simp only [List.map_cons, prodList]
    have h' : ∀ y ∈ l, 2 * y.f ≤ y.s := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul hc (prod_le l h')
    · have ih := prod_big c l h' ⟨x, hx', hc⟩
      have hr : r.f ≤ r.s := by have := h r (List.mem_cons_self ..); omega
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul hr ih

theorem sum_nonpos : ∀ l : List Lead, (∀ r ∈ l, r.m ≤ 0) → sumZ (l.map Lead.m) ≤ 0
  | [], _ => by simp [sumZ]
  | r :: l, h => by
    simp only [List.map_cons, sumZ]
    have := sum_nonpos l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h r (List.mem_cons_self ..)
    omega

theorem sum_nonneg : ∀ l : List Lead, (∀ r ∈ l, 0 ≤ r.m) → 0 ≤ sumZ (l.map Lead.m)
  | [], _ => by simp [sumZ]
  | r :: l, h => by
    simp only [List.map_cons, sumZ]
    have := sum_nonneg l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h r (List.mem_cons_self ..)
    omega

theorem exists_pos : ∀ l : List Lead, 0 < sumZ (l.map Lead.m) → ∃ r ∈ l, 1 ≤ r.m
  | [], h => by simp [sumZ] at h
  | r :: l, h => by
    simp only [List.map_cons, sumZ] at h
    by_cases hr : 1 ≤ r.m
    · exact ⟨r, List.mem_cons_self .., hr⟩
    · obtain ⟨x, hx, h1⟩ := exists_pos l (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, h1⟩

/-! ## The merge step -/

theorem merge_ok (p K F P : Nat) (hp : 2 ≤ p) (hK : 1 ≤ K) (hF : K ^ p ≤ F) (hP : 2 ^ p * F ≤ P) :
    2 * ((1 + K) ^ p + F) ≤ (1 + K) ^ p + (1 + K) + P := by
  have key := tam_key K hK p hp
  have hZ : 2 ≤ 2 ^ p := two_le_two_pow p (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, F = K ^ p + e := ⟨F - K ^ p, by omega⟩
  have h1 : 2 ^ p * (K ^ p + e) = 2 ^ p * K ^ p + 2 ^ p * e := Nat.mul_add _ _ _
  have h2 : 2 * e ≤ 2 ^ p * e := Nat.mul_le_mul_right _ hZ
  omega

/-! ## The invariants -/

def InvLow (p : Nat) (r : Lead) : Prop := r.m ≤ 0 ∧ 1 ≤ r.k ∧ r.k ^ p ≤ r.f ∧ 2 * r.f ≤ r.s

def InvTop (p : Nat) (r : Lead) : Prop :=
  0 ≤ r.m ∧ 1 ≤ r.k ∧ r.k ^ p ≤ r.f ∧ 2 * r.f ≤ r.s ∧ (1 ≤ r.m → 2 ^ (p + 1) * r.f ≤ r.s)

theorem base_low (p : Nat) : InvLow p base := by simp [InvLow, base]

theorem base_top (p : Nat) : InvTop p base := by simp [InvTop, base]

theorem stepLow_inv (p : Nat) (hp : 2 ≤ p) (l : List Lead) (hne : l ≠ [])
    (hl : ∀ r ∈ l, InvLow p r) : InvLow p (stepLow p l) := by
  have hk := prod_k_pos l (fun r hr => (hl r hr).2.1)
  have hf := prod_pow p l (fun r hr => (hl r hr).2.2.1)
  have hs := prod_two l (fun r hr => (hl r hr).2.2.2)
  have hm := sum_nonpos l (fun r hr => (hl r hr).1)
  have hlen : 1 ≤ l.length := by cases l <;> simp_all
  unfold stepLow
  split
  · exact base_low p
  · split
    · rename_i hneg
      exact ⟨Int.le_of_lt hneg, hk, hf,
        Nat.le_trans (Nat.mul_le_mul_right _ (two_le_two_pow _ hlen)) hs⟩
    · -- s = 0, so length ≥ p
      have hge : p ≤ l.length := by unfold sval at *; omega
      exact ⟨Int.le_refl 0, by simp [merge], by simp [merge], merge_ok p _ _ _ hp hk hf
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hge)) hs)⟩

theorem stepTop_inv (p : Nat) (hp : 2 ≤ p) (l : List Lead) (_hne : l ≠ [])
    (hl : ∀ r ∈ l, InvTop p r) : InvTop p (stepTop p l) := by
  have hk := prod_k_pos l (fun r hr => (hl r hr).2.1)
  have hf := prod_pow p l (fun r hr => (hl r hr).2.2.1)
  have h2 : ∀ r ∈ l, 2 * r.f ≤ r.s := fun r hr => (hl r hr).2.2.2.1
  have hs := prod_two l h2
  have hm := sum_nonneg l (fun r hr => (hl r hr).1)
  -- if some child has ν ≥ 1, the product gains 2^(p+1)
  have hbig : 0 < sumZ (l.map Lead.m) →
      2 ^ (p + 1) * prodList (l.map Lead.f) ≤ prodList (l.map Lead.s) := fun hpos => by
    obtain ⟨r, hr, h1⟩ := exists_pos l hpos
    exact prod_big _ l h2 ⟨r, hr, (hl r hr).2.2.2.2 h1⟩
  have hp1 : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2p : 2 ≤ 2 ^ (p + 1) := two_le_two_pow _ (by omega)
  unfold stepTop
  split
  · exact base_top p
  · split
    · rename_i hpos
      -- s' > 0: either a child has ν ≥ 1, or the root has at least p+1 inputs
      have hP : 2 ^ (p + 1) * prodList (l.map Lead.f) ≤ prodList (l.map Lead.s) := by
        by_cases hsum : 0 < sumZ (l.map Lead.m)
        · exact hbig hsum
        · have hge : p + 1 ≤ l.length := by unfold sval at hpos; omega
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hge)) hs
      exact ⟨Int.le_of_lt hpos, hk, hf, Nat.le_trans (Nat.mul_le_mul_right _ h2p) hP, fun _ => hP⟩
    · have hs0 : sval p l = 0 := by omega
      have hP : 2 ^ p * prodList (l.map Lead.f) ≤ prodList (l.map Lead.s) := by
        by_cases hsum : 0 < sumZ (l.map Lead.m)
        · exact Nat.le_trans (Nat.mul_le_mul_right _ hp1) (hbig hsum)
        · have hge : p ≤ l.length := by unfold sval at hs0; omega
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hge)) hs
      exact ⟨Int.le_refl 0, by simp [merge], by simp [merge], merge_ok p _ _ _ hp hk hf hP,
        fun h => by simp [merge] at h⟩

/-- **Proposition `prop:tambajo` (inequalities).** For every open tree and `p ≥ 2`,
`μ ≤ 0`, `κ ≥ 1`, `φ ≥ κ^p` and `ψ ≥ 2φ`. -/
theorem low_inv (p : Nat) (hp : 2 ≤ p) : ∀ A : PTree, IsOpen A → InvLow p (low p A)
  | leaf, _ => by simp only [low]; exact base_low p
  | node cs, h => by
    have ⟨hne, hcs⟩ := IsOpen_node h
    simp only [low]
    refine stepLow_inv p hp _ (by simpa using hne) fun r hr => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact low_inv p hp c (hcs c hc)
termination_by A => A.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- **Proposition `prop:tamalto` (inequalities).** For every open tree and `p ≥ 2`,
`ν ≥ 0`, `κ' ≥ 1`, `φ' ≥ κ'^p`, `ψ' ≥ 2φ'`, and `ψ' ≥ 2^{p+1} φ'` when `ν ≥ 1`. -/
theorem top_inv (p : Nat) (hp : 2 ≤ p) : ∀ A : PTree, IsOpen A → InvTop p (top p A)
  | leaf, _ => by simp only [top]; exact base_top p
  | node cs, h => by
    have ⟨hne, hcs⟩ := IsOpen_node h
    simp only [top]
    refine stepTop_inv p hp _ (by simpa using hne) fun r hr => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact top_inv p hp c (hcs c hc)
termination_by A => A.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- The coefficient of the smallest size in `P_L - P_R` is `≥ 0`. -/
theorem delta_low_nonneg (p : Nat) (hp : 2 ≤ p) (A : PTree) (h : IsOpen A) :
    2 * (low p A).f ≤ (low p A).s := (low_inv p hp A h).2.2.2

/-- The coefficient of the largest size in `P_L - P_R` is `≥ 0`. -/
theorem delta_top_nonneg (p : Nat) (hp : 2 ≤ p) (A : PTree) (h : IsOpen A) :
    2 * (top p A).f ≤ (top p A).s := (top_inv p hp A h).2.2.2.1

/-! ## Examples (checked by evaluation) -/

/-- `C_1[C_2[C_3, η]]`, the coincidence `λ_L = λ_R = 60` for `p = 2`. -/
def exS : PTree := node [node [C 3, leaf]]

-- smallest size: 10 elements on each side (ψ = 2φ = 10); largest size: 22 against 10
example : low 2 exS = ⟨-1, 2, 5, 10⟩ := by native_decide
example : top 2 exS = ⟨0, 2, 5, 22⟩ := by native_decide
-- `C_2` on top of `C_1`: both extreme coefficients vanish (case (c) of `teo:tamnp`)
example : low 2 (node [C 2]) = ⟨-1, 2, 5, 10⟩ ∧ top 2 (node [C 2]) = ⟨0, 1, 1, 2⟩ := by
  native_decide

end Tam
end PTree
end Tree
