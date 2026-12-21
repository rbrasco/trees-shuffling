import ShuffleStars2

/-!
# `(L₃, St_a)` for every `a`: the structure behind the cascade (Lean 4 core, no Mathlib)

Companion to `wip/round15/cubos2/cubos2.tex` (`teo:cascada`, `lema:analitica`,
`teo:L3todo`) and `scripts/shuffle_stars3.py`.

The cascade proof of `H(a,e)` (paper indexing: an injection `[0,3]^a_{e-1} → [0,3]^a_e` along
covers whose images contain a `3`; Lean `Cubos.H a (e-1)`) starts from a normalized flow of the
product of chains `[0,3]^a` (normalized matching property, cited) and modifies it on the strata
`R^(k)` (vectors with exactly `k` coordinates `3`).  It uses only the following combinatorial
facts, proved here for all `a` (no `decide`):

* `sum_le_count`: `|x| ≤ a + n₂(x) + 2 n₃(x)` on `[0,3]^a` (the lower bounds `μ₀`, `μ₁` for the
  number of `2`s of the sources in the strata `0` and `1`);
* `mem_lowers`: `lowers x` lists exactly the lower covers of `x`;
* `lowers_strata`, `count_lowers_drop`: a vector with `k` threes has exactly `k` lower covers
  with `k-1` threes, and every other lower cover has `k` threes; so a vector with one `3` has a
  unique `3`-free lower cover (its *owner*, `owner_eq`: the `3` lowered to `2`; the stars are
  disjoint) and a vector with two `3`s has exactly two lower covers in the stratum `1`;
* `three_up`: the covers of a vector with a `3` (inside `[0,3]^a`) have a `3`.

`assembly` puts together `lema:copia` (`Cubos.copy_all`) and `cor:reduccion`
(`Cubos.reduction`): the computed cases `a ≤ 28` and `H` at the top values for `a ≥ 29` give the
two-cube statement for every `a ≥ 5`.  The arithmetic hypothesis `(★)` of the cascade theorem is
checked for `29 ≤ a ≤ 99` by `native_decide` (in `example`s only); for `a ≥ 100` it is the analytic
lemma of `cubos2.tex` (paper only), and the normalized flow is the cited product theorem.
-/

namespace Cubos
namespace Cascada

/-! ### Counting twos and threes -/

theorem sum_le_count : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ 3) →
    x.sum ≤ x.length + x.count 2 + 2 * x.count 3
  | [], _ => by simp
  | c :: x, h => by
    have hc : c ≤ 3 := h c (by simp)
    have ih := sum_le_count (x := x) (fun v hv => h v (by simp [hv]))
    simp only [List.sum_cons, List.length_cons, List.count_cons]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
      simp <;> omega

/-- the lower bound used for the sources: a vector of `[0,3]^a` with sum `d` and `k` threes has
at least `d - a - 2k` twos. -/
theorem twos_ge {x : List Nat} {a d k : Nat} (hb : Box 3 a x) (hs : x.sum = d)
    (hk : x.count 3 = k) : d - a - 2 * k ≤ x.count 2 := by
  have := sum_le_count hb.2
  rw [hb.1, hs, hk] at this
  omega

/-! ### Lower covers -/

/-- the lower covers of `x` (lower one positive coordinate by one). -/
def lowers : List Nat → List (List Nat)
  | [] => []
  | c :: x => (if 0 < c then [(c - 1) :: x] else []) ++ (lowers x).map (c :: ·)

theorem mem_lowers : ∀ {x y : List Nat}, y ∈ lowers x ↔ Cov y x
  | [], y => by
    simp [lowers]
    intro h
    cases h
  | c :: x, y => by
    constructor
    · intro h
      simp only [lowers, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨z, hz, rfl⟩
      · by_cases hc : 0 < c
        · simp [hc] at h
          subst h
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          exact Cov.head c' x
        · simp [hc] at h
      · exact Cov.tail c (mem_lowers.mp hz)
    · intro h
      cases h with
      | head v xs => simp [lowers]
      | tail v h' =>
        simp only [lowers, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, mem_lowers.mpr h', rfl⟩

/-- every lower cover of a vector of `[0,3]^a` keeps its number of threes or loses one. -/
theorem lowers_strata : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ 3) → ∀ y ∈ lowers x,
    y.count 3 = x.count 3 ∨ y.count 3 + 1 = x.count 3
  | [], _, y, hy => by simp [lowers] at hy
  | c :: x, h, y, hy => by
    have hc : c ≤ 3 := h c (by simp)
    have ih := lowers_strata (x := x) (fun v hv => h v (by simp [hv]))
    simp only [lowers, List.mem_append, List.mem_map] at hy
    rcases hy with hy | ⟨z, hz, rfl⟩
    · by_cases h0 : 0 < c
      · simp [h0] at hy
        subst hy
        simp only [List.count_cons]
        rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl <;> simp
      · simp [h0] at hy
    · rcases ih z hz with h1 | h1 <;> simp only [List.count_cons] <;> omega

/-- a vector of `[0,3]^a` with `k` threes has exactly `k` lower covers with `k - 1` threes. -/
theorem count_lowers_drop : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ 3) →
    ((lowers x).filter (fun y => y.count 3 + 1 == x.count 3)).length = x.count 3
  | [], _ => by simp [lowers]
  | c :: x, h => by
    have hc : c ≤ 3 := h c (by simp)
    have ih := count_lowers_drop (x := x) (fun v hv => h v (by simp [hv]))
    have hmap : ((lowers x).map (c :: ·)).filter (fun y => y.count 3 + 1 == (c :: x).count 3)
        = ((lowers x).filter (fun y => y.count 3 + 1 == x.count 3)).map (c :: ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro y _
      simp only [Function.comp, List.count_cons]
      by_cases h3 : c = 3 <;> simp [h3] <;> omega
    simp only [lowers, List.filter_append, List.length_append, hmap, List.length_map, ih]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
      simp <;> omega

/-! ### Owners and the stars -/

/-- the owner of a vector with one `3`: the `3` lowered to `2`. -/
def owner (x : List Nat) : List Nat := x.map (fun v => if v = 3 then 2 else v)

theorem owner_of_free : ∀ {x : List Nat}, x.count 3 = 0 → owner x = x
  | [], _ => rfl
  | c :: x, h => by
    simp only [List.count_cons] at h
    have hc : c ≠ 3 := by intro hc; subst hc; simp at h
    have hx : x.count 3 = 0 := by omega
    simp [owner, hc]
    exact owner_of_free hx

/-- a `3`-free lower cover of a vector containing a `3` is its owner: the stars
`{y + e_j : y_j = 2}` of the `3`-free vectors are pairwise disjoint. -/
theorem owner_eq {x y : List Nat} (h : Cov y x) (hy : y.count 3 = 0) (hx : 3 ∈ x) :
    y = owner x := by
  induction h with
  | head v xs =>
    simp only [List.count_cons] at hy
    have hv : v ≠ 3 := by intro hv; subst hv; simp at hy
    have hxs : xs.count 3 = 0 := by omega
    have h3 : v + 1 = 3 := by
      rcases List.mem_cons.mp hx with h | h
      · omega
      · exact absurd (List.count_pos_iff.mpr h) (by omega)
    obtain rfl : v = 2 := by omega
    have := owner_of_free hxs
    simp only [owner] at this ⊢
    simp [this]
  | @tail v xs ys h' ih =>
    simp only [List.count_cons] at hy
    have hv : v ≠ 3 := by intro hv; subst hv; simp at hy
    have hx' : 3 ∈ ys := by
      rcases List.mem_cons.mp hx with h | h
      · exact absurd h.symm hv
      · exact h
    simp [owner, hv]
    exact ih (by omega) hx'

/-- the star of a `3`-free source: raising a `2` creates exactly one `3`. -/
theorem star_one_three : ∀ {y x : List Nat}, Cov y x → y.count 3 = 0 → x.count 3 ≤ 1
  | _, _, .head v xs, hy => by
    simp only [List.count_cons] at hy ⊢
    by_cases hv : v = 3 <;> by_cases hv' : v + 1 = 3 <;> simp_all <;> omega
  | _, _, .tail v h', hy => by
    simp only [List.count_cons] at hy ⊢
    have := star_one_three h' (by by_cases hv : v = 3 <;> simp_all)
    by_cases hv : v = 3 <;> simp_all

/-- vectors with a `3` form an up-set of `[0,3]^a`. -/
theorem three_up : ∀ {x y : List Nat}, Cov x y → (∀ v ∈ y, v ≤ 3) → 3 ∈ x → 3 ∈ y
  | _, _, .head v xs, hb, h3 => by
    rcases List.mem_cons.mp h3 with h | h
    · have := hb (v + 1) (by simp); omega
    · exact List.mem_cons_of_mem _ h
  | _, _, .tail v h', hb, h3 => by
    rcases List.mem_cons.mp h3 with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (three_up h' (fun w hw => hb w (by simp [hw])) h)

/-! ### Assembly: `(L₃, St_a)` for every `a` -/

/-- `teo:L3todo` (Lean part): with the classical injections below the middles, the computed cases
(`D 5 e`, `5 ≤ e ≤ 7`, and `D` at the top values for `6 ≤ a ≤ 28`) and `H` at the top values for
every `a ≥ 29` (the cascade theorem; Lean index `H a (e-1)` is the paper's `H(a,e)`), the two-cube
statement holds for all `a ≥ 5` and `a ≤ e ≤ ⌊3a/2⌋`. -/
theorem assembly
    (hQ : ∀ n d, d < n → InjQ n d) (hR : ∀ n d, 2 * d < 3 * n → InjR n d)
    (base : ∀ e, 5 ≤ e → e ≤ 7 → D 5 e)
    (small : ∀ a e, 6 ≤ a → a ≤ 28 → 3 * (a - 1) / 2 < e → e ≤ 3 * a / 2 → D a e)
    (cascade : ∀ a e, 29 ≤ a → 3 * (a - 1) / 2 < e → e ≤ 3 * a / 2 → H a (e - 1)) :
    ∀ a e, 5 ≤ a → a ≤ e → e ≤ 3 * a / 2 → D a e := by
  refine reduction hQ hR base ?_
  intro a e h6 h1 h2
  by_cases ha : a ≤ 28
  · exact small a e h6 ha h1 h2
  · have := copy_all a (e - 1) (cascade a e (by omega) h1 h2)
    have he : e - 1 + 1 = e := by omega
    rw [he] at this
    exact this

/-! ### The inequality `(★)` for `29 ≤ a ≤ 99` (computation) -/

/-- multiply a coefficient list by `1 + q + q² + q³`. -/
def mul4 (p : List Nat) : List Nat :=
  (List.range (p.length + 3)).map fun i =>
    p.getD i 0 + p.getD (i - 1) 0 * (if 1 ≤ i then 1 else 0)
      + p.getD (i - 2) 0 * (if 2 ≤ i then 1 else 0) + p.getD (i - 3) 0 * (if 3 ≤ i then 1 else 0)

/-- the rank numbers `c_d = |[0,3]^a_d|`. -/
def cube4 : Nat → List Nat
  | 0 => [1]
  | a + 1 => mul4 (cube4 a)

/-- the top values `⌊3(a-1)/2⌋ < e ≤ ⌊3a/2⌋`. -/
def tops (a : Nat) : List Nat :=
  (List.range (3 * a / 2 + 1)).filter fun e => 3 * (a - 1) / 2 < e

/-- `(★)`: `e ≥ a+4` and `(c_e - c_{e-1}) μ₀ μ₁ ≥ 2 c_e` with `μ₀ = e-1-a`, `μ₁ = e-a-3`. -/
def starOK (c : List Nat) (a e : Nat) : Bool :=
  a + 4 ≤ e && 2 * c.getD e 0 + c.getD (e - 1) 0 * ((e - 1 - a) * (e - a - 3))
    ≤ c.getD e 0 * ((e - 1 - a) * (e - a - 3))

example : (cube4 3).take 4 = [1, 3, 6, 10] := by decide

/-- `(★)` holds at every top value for `29 ≤ a ≤ 99`. -/
example : (List.range 71).all (fun i => (tops (i + 29)).all (starOK (cube4 (i + 29)) (i + 29)))
    = true := by native_decide

/-- and fails at `(a, e) = (28, 42)` (the last failure, cf. the script). -/
example : starOK (cube4 28) 28 42 = false := by native_decide

end Cascada
end Cubos
