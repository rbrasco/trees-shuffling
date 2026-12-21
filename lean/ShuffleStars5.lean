import ShuffleStars4

/-!
# `(St₂, St_b)` for every `b`: the strata of `D^b` and the assembly (Lean 4 core, no Mathlib)

Companion to `wip/round16/st2/st2.tex` (`lema:estratosD`, `teo:cascadaD`, `lema:analiticaD`,
`teo:St2todo`) and `scripts/shuffle_stars5.py`.

`D = B₂ ⊕ 1̂` is coded by `0, 1, 2, 3, 4` (`∅, {1}, {2}, {1,2}, ⊤`) as in `ShuffleStars4`.
The cascade proof of `H₂(b,e)` (paper indexing: an injection `D^b_{e-1} → D^b_e` along covers
whose images contain `⊤`; Lean `StarStar.H b (e-1)`) starts from a normalized flow of `D^b`
(normalized matching property, by the product theorem from the computed bases `D³, D⁴, D⁵`)
and modifies it on the strata (vectors with exactly `k` coordinates `⊤`).  It uses only the
following combinatorial facts, proved here for all `b` (no `decide`):

* `sum_le_count`, `twelves_ge`: `|x| ≤ b + n₁₂(x) + 2 n_⊤(x)` on `D^b` (the lower bounds `μ₀`,
  `μ₁` for the number of coordinates `{1,2}` of the sources in the strata `0` and `1`);
* `mem_lowers`: `lowers x` lists exactly the lower covers of `x`;
* `lowers_strata`, `count_lowers_drop`: a vector with `k` tops has exactly `k` lower covers
  with `k-1` tops, and every other lower cover has `k` tops;
* `owner_eq`: the only top-free lower cover of a vector containing `⊤` is its *owner* (`⊤`
  lowered to `{1,2}`), so the stars are disjoint; `star_one_top`: a cover of a top-free vector
  has at most one `⊤`;
* `mem_uppers`, `count_star`: a top-free vector `y` has exactly `n₁₂(y)` upper covers with a
  `⊤` (its *star*);
* `top_up`: the covers of a vector with a `⊤` have a `⊤`.

`assembly` puts together `obs:copia2` (`StarStar.copy_all`) and `corol:reduccion2`
(`StarStar.reduction`) with `p b = ⌊(7b+1)/5⌋`: the computed cases (`Δ(8,e)`, `8 ≤ e ≤ 11`, and
`Δ` at the top values for `9 ≤ b ≤ 87`) and `H₂` at the top values for every `b ≥ 88` (the
cascade theorem) give `Δ(b,e)` for all `b ≥ 8` and `b ≤ e ≤ p_b`.  The inequality `(★)` of the
cascade theorem and `p_b = ⌊(7b+1)/5⌋` are checked for `88 ≤ b ≤ 1000` by `native_decide` (in
`example`s only); for `b ≥ 1000` they are the analytic lemma of `st2.tex` (paper only), and the
normalized flow is the product theorem (paper).
-/

namespace StarStar
namespace Cascada

/-! ### Counting `{1,2}`s and tops -/

theorem sum_le_count : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ 4) →
    vr x ≤ x.length + x.count 3 + 2 * x.count 4
  | [], _ => by simp [vr]
  | c :: x, h => by
    have hc : c ≤ 4 := h c (by simp)
    have ih := sum_le_count (x := x) (fun v hv => h v (by simp [hv]))
    simp only [vr, List.length_cons, List.count_cons]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [dr] <;> omega

/-- `lema:estratosD`(i): a vector of `D^b` of rank `d` with `k` tops has at least `d - b - 2k`
coordinates `{1,2}`. -/
theorem twelves_ge {x : List Nat} {b d k : Nat} (hb : Box 4 b x) (hs : vr x = d)
    (hk : x.count 4 = k) : d - b - 2 * k ≤ x.count 3 := by
  have := sum_le_count hb.2
  rw [hb.1, hs, hk] at this
  omega

/-! ### Lower covers -/

/-- the lower covers of a value of `D`. -/
def dlow : Nat → List Nat
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]
  | 4 => [3]
  | _ => []

theorem mem_dlow {u v : Nat} : u ∈ dlow v ↔ dc u v := by
  rcases v with _ | _ | _ | _ | _ | v <;> simp [dlow, dc] <;> omega

/-- the lower covers of `x` (lower one coordinate along a cover of `D`). -/
def lowers : List Nat → List (List Nat)
  | [] => []
  | c :: x => (dlow c).map (· :: x) ++ (lowers x).map (c :: ·)

theorem mem_lowers : ∀ {x y : List Nat}, y ∈ lowers x ↔ Cov y x
  | [], y => by
    simp [lowers]
    intro h
    cases h
  | c :: x, y => by
    constructor
    · intro h
      simp only [lowers, List.mem_append, List.mem_map] at h
      rcases h with ⟨u, hu, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Cov.head (mem_dlow.mp hu) x
      · exact Cov.tail c (mem_lowers.mp hz)
    · intro h
      cases h with
      | head h' xs =>
        simp only [lowers, List.mem_append, List.mem_map]
        exact Or.inl ⟨_, mem_dlow.mpr h', rfl⟩
      | tail v h' =>
        simp only [lowers, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, mem_lowers.mpr h', rfl⟩

/-- `lema:estratosD`(ii): every lower cover keeps its number of tops or loses one. -/
theorem lowers_strata : ∀ {x : List Nat}, ∀ y ∈ lowers x,
    y.count 4 = x.count 4 ∨ y.count 4 + 1 = x.count 4
  | [], y, hy => by simp [lowers] at hy
  | c :: x, y, hy => by
    have ih := lowers_strata (x := x)
    simp only [lowers, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨u, hu, rfl⟩ | ⟨z, hz, rfl⟩
    · have := mem_dlow.mp hu
      simp only [dc] at this
      simp only [List.count_cons]
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases ih z hz with h1 | h1 <;> simp only [List.count_cons] <;> omega

/-- `lema:estratosD`(ii): a vector of `D^b` with `k` tops has exactly `k` lower covers with
`k - 1` tops. -/
theorem count_lowers_drop : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ 4) →
    ((lowers x).filter (fun y => y.count 4 + 1 == x.count 4)).length = x.count 4
  | [], _ => by simp [lowers]
  | c :: x, h => by
    have hc : c ≤ 4 := h c (by simp)
    have ih := count_lowers_drop (x := x) (fun v hv => h v (by simp [hv]))
    have hmap : ((lowers x).map (c :: ·)).filter (fun y => y.count 4 + 1 == (c :: x).count 4)
        = ((lowers x).filter (fun y => y.count 4 + 1 == x.count 4)).map (c :: ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro y _
      simp only [Function.comp, List.count_cons]
      by_cases h4 : c = 4 <;> simp [h4] <;> omega
    simp only [lowers, List.filter_append, List.length_append, hmap, List.length_map, ih]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [dlow] <;> omega

/-! ### Owners and stars -/

/-- the owner of a vector with one `⊤`: the `⊤` lowered to `{1,2}`. -/
def owner (x : List Nat) : List Nat := x.map (fun v => if v = 4 then 3 else v)

theorem owner_of_free : ∀ {x : List Nat}, x.count 4 = 0 → owner x = x
  | [], _ => rfl
  | c :: x, h => by
    simp only [List.count_cons] at h
    have hc : c ≠ 4 := by intro hc; subst hc; simp at h
    have hx : x.count 4 = 0 := by omega
    simp [owner, hc]
    exact owner_of_free hx

/-- `lema:estratosD`(ii),(iv): a top-free lower cover of a vector containing `⊤` is its owner;
so the stars of the top-free vectors are pairwise disjoint. -/
theorem owner_eq {x y : List Nat} (h : Cov y x) (hy : y.count 4 = 0) (hx : 4 ∈ x) :
    y = owner x := by
  induction h with
  | @head u v hd xs =>
    simp only [List.count_cons] at hy
    have hu : u ≠ 4 := by intro hu; subst hu; simp at hy
    have hxs : xs.count 4 = 0 := by omega
    have hv : v = 4 := by
      rcases List.mem_cons.mp hx with h | h
      · omega
      · exact absurd (List.count_pos_iff.mpr h) (by omega)
    subst hv
    obtain rfl : u = 3 := by simp [dc] at hd; omega
    have := owner_of_free hxs
    simp only [owner] at this ⊢
    simp [this]
  | @tail v xs ys h' ih =>
    simp only [List.count_cons] at hy
    have hv : v ≠ 4 := by intro hv; subst hv; simp at hy
    have hx' : 4 ∈ ys := by
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h.symm hv
      · exact h
    simp [owner, hv]
    exact ih (by omega) hx'

/-- a cover of a top-free vector has at most one `⊤`. -/
theorem star_one_top : ∀ {y x : List Nat}, Cov y x → y.count 4 = 0 → x.count 4 ≤ 1
  | _, _, .head (u := u) (v := v) _ xs, hy => by
    simp only [List.count_cons] at hy ⊢
    by_cases hu : u = 4 <;> by_cases hv : v = 4 <;> simp_all
  | _, _, .tail v h', hy => by
    simp only [List.count_cons] at hy ⊢
    have := star_one_top h' (by by_cases hv : v = 4 <;> simp_all)
    by_cases hv : v = 4 <;> simp_all

/-- the upper covers of a value of `D`. -/
def dup : Nat → List Nat
  | 0 => [1, 2]
  | 1 => [3]
  | 2 => [3]
  | 3 => [4]
  | _ => []

theorem mem_dup {u v : Nat} : v ∈ dup u ↔ dc u v := by
  rcases u with _ | _ | _ | _ | _ | u <;> simp [dup, dc] <;> omega

/-- the upper covers of `y`. -/
def uppers : List Nat → List (List Nat)
  | [] => []
  | c :: y => (dup c).map (· :: y) ++ (uppers y).map (c :: ·)

theorem mem_uppers : ∀ {y x : List Nat}, x ∈ uppers y ↔ Cov y x
  | [], x => by
    simp [uppers]
    intro h
    cases h
  | c :: y, x => by
    constructor
    · intro h
      simp only [uppers, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Cov.head (mem_dup.mp hv) y
      · exact Cov.tail c (mem_uppers.mp hz)
    · intro h
      cases h with
      | head h' xs =>
        simp only [uppers, List.mem_append, List.mem_map]
        exact Or.inl ⟨_, mem_dup.mpr h', rfl⟩
      | tail v h' =>
        simp only [uppers, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, mem_uppers.mpr h', rfl⟩

/-- `lema:estratosD`(iv): a top-free vector `y` has exactly `n₁₂(y)` upper covers with a `⊤`
(its star: raise one `{1,2}` to `⊤`). -/
theorem count_star : ∀ {y : List Nat}, y.count 4 = 0 →
    ((uppers y).filter (fun x => x.count 4 == 1)).length = y.count 3
  | [], _ => by simp [uppers]
  | c :: y, h => by
    simp only [List.count_cons] at h
    have hc : c ≠ 4 := by intro hc; subst hc; simp at h
    have hy : y.count 4 = 0 := by omega
    have ih := count_star hy
    have hmap : ((uppers y).map (c :: ·)).filter (fun x => x.count 4 == 1)
        = ((uppers y).filter (fun x => x.count 4 == 1)).map (c :: ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro z _
      simp [Function.comp, hc]
    simp only [uppers, List.filter_append, List.length_append, hmap, List.length_map, ih,
      List.count_cons]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ 4 < c) with rfl | rfl | rfl | rfl | h5
    · simp [dup, hy]
    · simp [dup, hy]
    · simp [dup, hy]
    · simp [dup, hy]; omega
    · have : dup c = [] := by
        rcases c with _ | _ | _ | _ | _ | c <;> first | omega | rfl
      simp [this]
      omega

/-- `lema:estratosD`(iii): vectors with a `⊤` form an up-set of `D^b`. -/
theorem top_up : ∀ {x y : List Nat}, Cov x y → 4 ∈ x → 4 ∈ y
  | _, _, .head (u := u) hd xs, h4 => by
    rcases List.mem_cons.mp h4 with h | h
    · subst h; simp [dc] at hd
    · exact List.mem_cons_of_mem _ h
  | _, _, .tail v h', h4 => by
    rcases List.mem_cons.mp h4 with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (top_up h' h)

/-! ### Assembly: `(St₂, St_b)` for every `b` -/

/-- the first largest level of `D^b` (`teo:St2todo`: `p_b = ⌊(7b+1)/5⌋` for `b ≥ 3`). -/
def top (b : Nat) : Nat := (7 * b + 1) / 5

/-- `teo:St2todo` (Lean part): with the injections inside the layers (symmetric chains of
`B_{2n}`; `D^n_d → D^n_{d+1}` for `d < p_n`, from the product theorem), the computed cases
(`Δ(8,e)`, `8 ≤ e ≤ 11`, and `Δ` at the top values for `9 ≤ b ≤ 87`) and `H₂` at the top
values for every `b ≥ 88` (the cascade theorem; Lean index `H b (e-1)` is the paper's
`H₂(b,e)`), the two-layer statement holds for all `b ≥ 8` and `b ≤ e ≤ p_b`. -/
theorem assembly
    (hQ : ∀ m d, d < m → InjQ m d) (hD : ∀ m d, d < top m → InjD m d)
    (base : ∀ e, 8 ≤ e → e ≤ 11 → DD 8 e)
    (small : ∀ b e, 9 ≤ b → b ≤ 87 → top (b - 1) < e → e ≤ top b → DD b e)
    (cascade : ∀ b e, 88 ≤ b → top (b - 1) < e → e ≤ top b → H b (e - 1)) :
    ∀ b e, 8 ≤ b → b ≤ e → e ≤ top b → DD b e := by
  refine reduction top 8 (by decide) (fun n => by simp only [top]; omega) hQ hD
    (fun e h1 h2 => base e h1 (by simpa [top] using h2)) ?_
  intro b e h8 h1 h2
  by_cases hb : b ≤ 87
  · exact small b e (by omega) hb h1 h2
  · have := copy_all b (e - 1) (cascade b e (by omega) h1 h2)
    have he : e - 1 + 1 = e := by
      have : b ≤ top (b - 1) := by simp only [top]; omega
      omega
    rw [he] at this
    exact this

/-! ### `(★)` and `p_b` for `88 ≤ b ≤ 1000` (computation) -/

/-- pointwise sum of coefficient lists. -/
def addL : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-- multiply a coefficient list by `1 + 2q + q² + q³`. -/
def mulD (p : List Nat) : List Nat :=
  addL p (addL (0 :: p.map (2 * ·)) (addL (0 :: 0 :: p) (0 :: 0 :: 0 :: p)))

/-- the rank numbers `δ_d = |D^b_d|`. -/
def dpoly : Nat → List Nat
  | 0 => [1]
  | b + 1 => mulD (dpoly b)

/-- `(★)`: `e ≥ b+4` and `(δ_e - δ_{e-1}) μ₀ μ₁ ≥ 2 δ_e` with `μ₀ = e-1-b`, `μ₁ = e-b-3`. -/
def starOK (d : List Nat) (b e : Nat) : Bool :=
  b + 4 ≤ e && 2 * d.getD e 0 + d.getD (e - 1) 0 * ((e - 1 - b) * (e - b - 3))
    ≤ d.getD e 0 * ((e - 1 - b) * (e - b - 3))

/-- the strict mode at `top b`, and `(★)` at the top values `top (b-1) < e ≤ top b` if
`b ≥ 88`. -/
def goodAt (d : List Nat) (b : Nat) : Bool :=
  d.getD (top b - 1) 0 < d.getD (top b) 0 && d.getD (top b + 1) 0 < d.getD (top b) 0 &&
    (b < 88 || ((List.range (top b + 1)).filter (fun e => top (b - 1) < e)).all (starOK d b))

/-- scan `b, b+1, …` carrying the rank numbers of `D^b`. -/
def scan : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n + 1, b, d => goodAt d b && scan n (b + 1) (mulD d)

example : dpoly 2 = [1, 4, 6, 6, 5, 2, 1] := by decide

/-- `p_b = ⌊(7b+1)/5⌋` is a strict mode for `3 ≤ b ≤ 1000`, and `(★)` holds at every top value
for `88 ≤ b ≤ 1000`. -/
example : scan 998 3 (dpoly 3) = true := by native_decide

/-- and `(★)` fails at `(b, e) = (87, 122)` (the last failure, cf. the script). -/
example : starOK (dpoly 87) 87 122 = false := by native_decide

end Cascada
end StarStar
