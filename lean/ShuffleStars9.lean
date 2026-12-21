/-!
# `(St₃, St_b)` for every `b` (Lean 4 core, no Mathlib)

Companion to `wip/round19/st3/st3.tex` and `scripts/shuffle_stars9.py`.  `D₃ = B₃ ⊕ 1̂` is coded
by `0, …, 7` (subsets of `[3]` as bitmasks) and `8` (`⊤`, rank `4`); vectors are `List Nat`.

* `vdowns_length_le`, `vups_length_ge` (`lema:st3grados`): a vector of `D₃^b` of rank `d` has at
  most `d` lower covers and at least `3b - d` upper covers (the degrees of the Hall argument).
* `one_letter_rank` (`teo:st3reduccion`): a vector all of whose coordinates are `∅` or one fixed
  singleton has rank at most `b`; so above rank `b` a vector of `B_R^b` (`|R| = 2`) uses both letters of
  `R`, and the copies of the layers `|R| = 2` into the layer `[3]` are injective.
* `rank_le_counts` (`teo:st3cascada`): `|y| ≤ b + n₂(y) + 2 n₃(y)` on `B₃^b`.
* `reduction` (`corol:st3reduccion`): the induction on `b` (trivial range, cuts, base, upper values).
* `example`s (`native_decide`): `p_b = ⌊(16b+2)/9⌋` is a strict mode of `D₃^b` for `3 ≤ b ≤ 300`; the
  first largest level of `Λ_{3,b}` is `N_{p_b+3}` exactly for the ten special `b` and `N_{p_b+4}`
  otherwise (`11 ≤ b ≤ 300`), each time the unique largest level; the closing inequality of
  `corol:st3superiores`.

Paper only: the flows (Hall), the cascade, the analytic lemma, the max-flow computations.
-/

namespace StarStar3

/-- the rank in `D₃`. -/
def rk : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3 | _ => 4

/-- the upper covers in `D₃`. -/
def up1 : Nat → List Nat
  | 0 => [1, 2, 4] | 1 => [3, 5] | 2 => [3, 6] | 4 => [5, 6]
  | 3 => [7] | 5 => [7] | 6 => [7] | 7 => [8] | _ => []

/-- the lower covers in `D₃`. -/
def dn1 : Nat → List Nat
  | 1 => [0] | 2 => [0] | 4 => [0] | 3 => [1, 2] | 5 => [1, 4] | 6 => [2, 4]
  | 7 => [3, 5, 6] | 8 => [7] | _ => []

theorem dn1_iff : ∀ u, u ≤ 8 → ∀ v, v ≤ 8 → (u ∈ dn1 v ↔ v ∈ up1 u) := by decide

theorem up1_rk : ∀ u, u ≤ 8 → ∀ v ∈ up1 u, rk v = rk u + 1 := by decide

theorem dn1_len : ∀ v, v ≤ 8 → (dn1 v).length ≤ rk v := by decide

theorem up1_len : ∀ v, v ≤ 8 → 3 ≤ rk v + (up1 v).length := by decide

/-- the rank of a vector. -/
def vr (x : List Nat) : Nat := (x.map rk).sum

/-- upper covers of a vector: raise one coordinate. -/
def vups : List Nat → List (List Nat)
  | [] => []
  | c :: x => (up1 c).map (· :: x) ++ (vups x).map (c :: ·)

/-- lower covers of a vector. -/
def vdowns : List Nat → List (List Nat)
  | [] => []
  | c :: x => (dn1 c).map (· :: x) ++ (vdowns x).map (c :: ·)

theorem vdowns_length_le : ∀ x : List Nat, (∀ v ∈ x, v ≤ 8) → (vdowns x).length ≤ vr x
  | [], _ => by simp [vdowns, vr]
  | c :: x, h => by
    have := dn1_len c (h c (by simp))
    have := vdowns_length_le x (fun v hv => h v (by simp [hv]))
    simp only [vdowns, vr, List.length_append, List.length_map, List.map_cons,
      List.sum_cons] at *
    omega

theorem vups_length_ge : ∀ x : List Nat, (∀ v ∈ x, v ≤ 8) →
    3 * x.length ≤ vr x + (vups x).length
  | [], _ => by simp [vups, vr]
  | c :: x, h => by
    have := up1_len c (h c (by simp))
    have := vups_length_ge x (fun v hv => h v (by simp [hv]))
    simp only [vups, vr, List.length_append, List.length_map, List.map_cons, List.sum_cons,
      List.length_cons] at *
    omega

/-- one letter: every coordinate is `∅` or the same singleton `m`. -/
theorem one_letter_rank (m : Nat) (hm : m = 1 ∨ m = 2 ∨ m = 4) :
    ∀ x : List Nat, (∀ v ∈ x, v = 0 ∨ v = m) → vr x ≤ x.length
  | [], _ => by simp [vr]
  | c :: x, h => by
    have ih := one_letter_rank m hm x (fun v hv => h v (by simp [hv]))
    have hc : rk c ≤ 1 := by
      rcases h c (by simp) with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> simp [rk]
    simp only [vr, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- a coordinate of size `2`. -/
def two (v : Nat) : Bool := rk v == 2

/-- `|y| ≤ b + n₂(y) + 2 n₃(y)` for `y ∈ B₃^b` (`n₂`: coordinates of size `2`, `n₃`: coordinates
`[3]`). -/
theorem rank_le_counts : ∀ x : List Nat, (∀ v ∈ x, v ≤ 7) →
    vr x ≤ x.length + x.countP two + 2 * x.count 7
  | [], _ => by simp [vr]
  | c :: x, h => by
    have ih := rank_le_counts x (fun v hv => h v (by simp [hv]))
    have hc : c ≤ 7 := h c (by simp)
    simp only [vr, List.map_cons, List.sum_cons, List.length_cons, List.countP_cons,
      List.count_cons] at *
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rk, two] <;> omega

/-! ### The reduction to the upper values (`corol:st3reduccion`) -/

/-- `Θ b e` stands for `Δ₃(b,e)`; `T b = ⌊(3b²-7b)/(2b-3)⌋` and `q b ∈ {p_b - 1, p_b}`.  From the
trivial range `b-1 ≤ e ≤ T b` (`lema:st3trivial`), the cuts for `T b < e ≤ q (b-1)`
(`lema:st3cortes`, with the injections of `D₃^{b-1}` below `p_{b-1}`), the base `b₀` and the upper
values `q (b-1) < e ≤ q b`, `Θ b e` holds for all `b ≥ b₀` and `b-1 ≤ e ≤ q b`. -/
theorem reduction (Θ : Nat → Nat → Prop) (T q : Nat → Nat) (b₀ : Nat)
    (hT : ∀ b, b₀ ≤ b → b ≤ T b)
    (triv : ∀ b e, b₀ ≤ b → b - 1 ≤ e → e ≤ T b → Θ b e)
    (cut : ∀ n e, b₀ ≤ n → T (n + 1) < e → e ≤ q n → (∀ j, j ≤ 3 → Θ n (e - j)) → Θ (n + 1) e)
    (base : ∀ e, T b₀ < e → e ≤ q b₀ → Θ b₀ e)
    (upper : ∀ n e, b₀ ≤ n → q n < e → e ≤ q (n + 1) → Θ (n + 1) e) :
    ∀ b e, b₀ ≤ b → b - 1 ≤ e → e ≤ q b → Θ b e := by
  intro b
  induction b with
  | zero =>
    intro e hb h1 h2
    by_cases hle : e ≤ T 0
    · exact triv 0 e hb h1 hle
    · have : b₀ = 0 := by omega
      subst this; exact base e (by omega) h2
  | succ n ih =>
    intro e hb h1 h2
    by_cases hle : e ≤ T (n + 1)
    · exact triv _ e hb h1 hle
    by_cases h0 : n + 1 = b₀
    · subst h0; exact base e (by omega) h2
    by_cases hup : q n < e
    · exact upper n e (by omega) hup h2
    · have := hT (n + 1) hb
      exact cut n e (by omega) (by omega) (by omega)
        (fun j hj => ih (e - j) (by omega) (by omega) (by omega))

/-! ### Computations (`native_decide` inside `example`s only) -/

/-- pointwise sum of coefficient lists. -/
def addL : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-- multiply by `f = 1 + 3q + 3q² + q³ + q⁴`. -/
def mulF (p : List Nat) : List Nat :=
  addL p (addL (0 :: p.map (3 * ·)) (addL (0 :: 0 :: p.map (3 * ·))
    (addL (0 :: 0 :: 0 :: p) (0 :: 0 :: 0 :: 0 :: p))))

/-- `δ_d = |D₃^b|_d`. -/
def dpoly : Nat → List Nat
  | 0 => [1]
  | b + 1 => mulF (dpoly b)

/-- `p_b = ⌊(16b+2)/9⌋`. -/
def pf (b : Nat) : Nat := (16 * b + 2) / 9

/-- binomial coefficient (Pascal row). -/
def binoms (n : Nat) : List Nat :=
  (List.range n).foldl (fun r _ => addL r (0 :: r)) [1]

/-- the rank numbers of `Λ_{3,b}`: `[k=0] + 3C(b,k-1) + 3C(2b,k-2) + C(3b,k-3) + δ_{k-4}`. -/
def lam (b : Nat) (d : List Nat) : List Nat :=
  addL [1] (addL (0 :: (binoms b).map (3 * ·)) (addL (0 :: 0 :: (binoms (2 * b)).map (3 * ·))
    (addL (0 :: 0 :: 0 :: binoms (3 * b)) (0 :: 0 :: 0 :: 0 :: d))))

/-- `k` is the unique largest entry of `l`, which increases weakly before and decreases weakly
after it. -/
def peakAt (l : List Nat) (k : Nat) : Bool :=
  (List.range l.length).all fun i =>
    (i == k || l.getD i 0 < l.getD k 0) &&
    (k ≤ i || l.getD i 0 ≤ l.getD (i + 1) 0) && (i < k || l.getD (i + 1) 0 ≤ l.getD i 0)

/-- the special `b` (first largest level `N_{p_b+3}`). -/
def special (b : Nat) : Bool := [11, 12, 13, 14, 17, 18, 19, 23, 28, 37].contains b

/-- for `b, b+1, …`: `p_b` is a strict mode of `D₃^b`, and `Λ_{3,b}` (for `b ≥ 11`) is unimodal with
unique largest level `N_{p_b+3}` (special `b`) or `N_{p_b+4}`. -/
def scan : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, b, d =>
    (d.getD (pf b - 1) 0 < d.getD (pf b) 0 && d.getD (pf b + 1) 0 < d.getD (pf b) 0 &&
      (b < 11 || peakAt (lam b d) (pf b + if special b then 3 else 4))) &&
    scan n (b + 1) (mulF d)

example : dpoly 2 = [1, 6, 15, 20, 17, 12, 7, 2, 1] := by decide

example : scan 298 3 (dpoly 3) = true := by native_decide

/-- `corol:st3superiores`: `25 b ≤ 0.0098 (0.13 b)⁴` at `b = 401`, hence for `b ≥ 401`. -/
example : 25 * 10 ^ 12 ≤ 98 * 13 ^ 4 * 401 ^ 3 := by decide

end StarStar3
