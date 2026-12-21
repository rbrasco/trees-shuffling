/-!
# The two-cube statement for `(L₃, St_a)`: slicing and reduction (Lean 4 core, no Mathlib)

Companion to `wip/round14/cubos/cubos.tex` (`lema:cortes`, `cor:reduccion`, `lema:copia`).
For `m = 3` the levels `a+2 ≤ k < K` of `J(P_{L₃,St_a}) ≅ M_{3,a}` meet only the layers
`2` and `3`, i.e. the poset `P_a = [0,2]^a × {0} ∪ [0,3]^a × {1}` (rank `|x| + t`, covers inside
each cube and the copy `(x,0) ⋖ (x,1)`).  The two-cube statement `D a e` asks for an
order-matching of `P_a` from rank `e` to rank `e+1` (an injective map along covers).

Main results (general, for all `a`; no `decide`):
* `slicing` (`lema:cortes`): `D a (k+4)`, `D a (k+3)`, `D a (k+2)` and an injection
  `[0,3]^a_k → [0,3]^a_{k+1}` along covers give `D (a+1) (k+4)` (cut by the first coordinate);
* `trivial_range`: below the middles (`InjQ a (e+1)`, `InjR a e`) `D a (e+1)` holds;
* `copy_all` (`lema:copia`): an injection `[0,3]^a_e → [0,3]^a_{e+1}` along covers whose images
  all contain a `3` gives `D a (e+1)` (copy all of `[0,2]^a_{e+1}`); `slicingH`: the same slicing
  for that injection (`H a (k+3)`, `H a (k+2)`, `H a (k+1)`, `InjR a k` give `H (a+1) (k+3)`);
* `reduction` (`cor:reduccion`): assuming the classical injections below the middle of the
  cubes (`InjQ`, `InjR`, from symmetric chain decompositions of products of chains), the
  case `a = 5` and the top values `⌊3(a-1)/2⌋ < e ≤ ⌊3a/2⌋` for every `a ≥ 6`, the two-cube
  statement holds for all `a ≥ 5` and `a ≤ e ≤ ⌊3a/2⌋`;
  `reduction_upto` is the same statement for `5 ≤ a ≤ A` (this is how it is used with the
  computations of `scripts/shuffle_stars2.py`).
-/

namespace Cubos

/-- `Cov x y`: `y` is `x` with one coordinate increased by one. -/
inductive Cov : List Nat → List Nat → Prop
  | head (v : Nat) (xs : List Nat) : Cov (v :: xs) ((v + 1) :: xs)
  | tail (v : Nat) {xs ys : List Nat} : Cov xs ys → Cov (v :: xs) (v :: ys)

theorem Cov.sum {x y : List Nat} (h : Cov x y) : y.sum = x.sum + 1 := by
  induction h with
  | head v xs => simp [List.sum_cons]; omega
  | tail v _ ih => simp [List.sum_cons, ih]; omega

theorem Cov.length {x y : List Nat} (h : Cov x y) : y.length = x.length := by
  induction h with
  | head v xs => simp
  | tail v _ ih => simp [ih]

/-- `x ∈ [0,r]^a`. -/
def Box (r a : Nat) (x : List Nat) : Prop := x.length = a ∧ ∀ v ∈ x, v ≤ r

/-- the bound of the layer: `2` for `t = false` (the cube `[0,2]^a`), `3` for `t = true`. -/
def bd (t : Bool) : Nat := if t then 3 else 2

/-- elements of `P_a`. -/
def El (a : Nat) (p : Bool × List Nat) : Prop := Box (bd p.1) a p.2

/-- rank in `P_a`: `|x| + t`. -/
def rk (p : Bool × List Nat) : Nat := p.2.sum + (if p.1 then 1 else 0)

/-- covers of `P_a` (in the order "lower, upper"). -/
def Edge : Bool × List Nat → Bool × List Nat → Prop
  | (false, x), (false, y) => Cov x y
  | (false, x), (true, y) => x = y
  | (true, x), (true, y) => Cov x y
  | (true, _), (false, _) => False

/-- an order-matching of `P_a` from rank `k` to rank `k+1`. -/
def D (a k : Nat) : Prop :=
  ∃ f : Bool × List Nat → Bool × List Nat,
    (∀ p, El a p → rk p = k → El a (f p) ∧ rk (f p) = k + 1 ∧ Edge p (f p)) ∧
    (∀ p q, El a p → rk p = k → El a q → rk q = k → f p = f q → p = q)

/-- an injection `[0,r]^a_d → [0,r]^a_{d+1}` along covers. -/
def Inj (r a d : Nat) : Prop :=
  ∃ g : List Nat → List Nat,
    (∀ x, Box r a x → x.sum = d → Box r a (g x) ∧ Cov x (g x)) ∧
    (∀ x y, Box r a x → x.sum = d → Box r a y → y.sum = d → g x = g y → x = y)

abbrev InjQ (a d : Nat) : Prop := Inj 2 a d
abbrev InjR (a d : Nat) : Prop := Inj 3 a d

/-- the quaternary analogue of `lema:trinomial`: an injection `[0,3]^a_d → [0,3]^a_{d+1}` along
covers whose images all have a coordinate `3`. -/
def H (a d : Nat) : Prop :=
  ∃ g : List Nat → List Nat,
    (∀ x, Box 3 a x → x.sum = d → Box 3 a (g x) ∧ Cov x (g x) ∧ 3 ∈ g x) ∧
    (∀ x y, Box 3 a x → x.sum = d → Box 3 a y → y.sum = d → g x = g y → x = y)

/-! ### Elementary facts -/

theorem box_cons {r a c : Nat} {x : List Nat} : Box r (a + 1) (c :: x) ↔ c ≤ r ∧ Box r a x := by
  constructor
  · rintro ⟨hl, hv⟩
    exact ⟨hv c (by simp), by simpa using hl, fun v hv' => hv v (by simp [hv'])⟩
  · rintro ⟨hc, hl, hv⟩
    refine ⟨by simp [hl], ?_⟩
    intro v hv'
    simp at hv'
    rcases hv' with h | h
    · omega
    · exact hv v h

theorem el_cons {a c : Nat} {t : Bool} {x : List Nat} :
    El (a + 1) (t, c :: x) ↔ c ≤ bd t ∧ El a (t, x) := box_cons

theorem rk_cons (t : Bool) (c : Nat) (x : List Nat) : rk (t, c :: x) = c + rk (t, x) := by
  simp [rk, List.sum_cons]; omega

theorem edge_cons {p q : Bool × List Nat} (c : Nat) (h : Edge p q) :
    Edge (p.1, c :: p.2) (q.1, c :: q.2) := by
  rcases p with ⟨t, x⟩
  rcases q with ⟨u, y⟩
  cases t <;> cases u <;> simp [Edge] at h ⊢
  · exact Cov.tail c h
  · exact h
  · exact Cov.tail c h

theorem bd_ge_two (t : Bool) : 2 ≤ bd t := by cases t <;> simp [bd]

theorem box_of_cov {r a : Nat} {x y : List Nat} (hx : Box r a x) (hy : ∀ v ∈ y, v ≤ r)
    (h : Cov x y) : Box r a y := ⟨by rw [h.length]; exact hx.1, hy⟩

/-! ### The slicing lemma -/

/-- the matching of `lema:cortes`: cut by the first coordinate `c`; slices `c ≤ 2` use the
matchings `f₀, f₁, f₂` of `P_a`, the slice `c = 3` (only in the cube `[0,3]`) uses `g`. -/
def sliceMap (f₀ f₁ f₂ : Bool × List Nat → Bool × List Nat) (g : List Nat → List Nat) :
    Bool × List Nat → Bool × List Nat
  | (t, 0 :: x) => ((f₀ (t, x)).1, 0 :: (f₀ (t, x)).2)
  | (t, 1 :: x) => ((f₁ (t, x)).1, 1 :: (f₁ (t, x)).2)
  | (t, 2 :: x) => ((f₂ (t, x)).1, 2 :: (f₂ (t, x)).2)
  | (_, 3 :: x) => (true, 3 :: g x)
  | p => p

theorem slicing (a k : Nat) (h₀ : D a (k + 4)) (h₁ : D a (k + 3)) (h₂ : D a (k + 2))
    (h₃ : InjR a k) : D (a + 1) (k + 4) := by
  obtain ⟨f₀, m₀, i₀⟩ := h₀
  obtain ⟨f₁, m₁, i₁⟩ := h₁
  obtain ⟨f₂, m₂, i₂⟩ := h₂
  obtain ⟨g, mg, ig⟩ := h₃
  -- the image of a slice `c ≤ 2`
  have slice : ∀ (c j : Nat) (f : Bool × List Nat → Bool × List Nat), c ≤ 2 → c + j = k + 4 →
      (∀ p, El a p → rk p = j → El a (f p) ∧ rk (f p) = j + 1 ∧ Edge p (f p)) →
      ∀ t x, El a (t, x) → rk (t, x) = j →
        El (a + 1) ((f (t, x)).1, c :: (f (t, x)).2) ∧
        rk ((f (t, x)).1, c :: (f (t, x)).2) = k + 4 + 1 ∧
        Edge (t, c :: x) ((f (t, x)).1, c :: (f (t, x)).2) := by
    intro c j f hc hj hf t x hel hrk
    obtain ⟨e1, e2, e3⟩ := hf (t, x) hel hrk
    refine ⟨el_cons.2 ⟨by have := bd_ge_two (f (t, x)).1; omega, e1⟩, ?_, edge_cons c e3⟩
    have hr : rk ((f (t, x)).1, (f (t, x)).2) = rk (f (t, x)) := rfl
    rw [rk_cons, hr]; omega
  refine ⟨sliceMap f₀ f₁ f₂ g, ?_, ?_⟩
  · rintro ⟨t, x⟩ hel hrk
    rcases x with _ | ⟨c, x⟩
    · exact absurd hel.1 (by simp)
    obtain ⟨hc, hel'⟩ := el_cons.1 hel
    rw [rk_cons] at hrk
    match c, hc, hel, hrk with
    | 0, _, _, hrk => exact slice 0 (k + 4) f₀ (by omega) (by omega) m₀ t x hel' (by omega)
    | 1, _, _, hrk => exact slice 1 (k + 3) f₁ (by omega) (by omega) m₁ t x hel' (by omega)
    | 2, _, _, hrk => exact slice 2 (k + 2) f₂ (by omega) (by omega) m₂ t x hel' (by omega)
    | 3, hc, _, hrk =>
      cases t with
      | false => simp [bd] at hc
      | true =>
        have hsum : x.sum = k := by simp [rk] at hrk; omega
        obtain ⟨gb, gc⟩ := mg x hel' hsum
        refine ⟨el_cons.2 ⟨by simp [bd], gb⟩, ?_, ?_⟩
        · show rk (true, 3 :: g x) = k + 4 + 1
          rw [rk_cons]; simp [rk, gc.sum, hsum]; omega
        · show Cov (3 :: x) (3 :: g x)
          exact Cov.tail 3 gc
    | c + 4, hc, _, _ => exact absurd hc (by cases t <;> simp [bd] <;> omega)
  · rintro ⟨t, x⟩ ⟨u, y⟩ hp hpr hq hqr heq
    rcases x with _ | ⟨c, x⟩
    · exact absurd hp.1 (by simp)
    rcases y with _ | ⟨d, y⟩
    · exact absurd hq.1 (by simp)
    obtain ⟨hc, hp'⟩ := el_cons.1 hp
    obtain ⟨hd, hq'⟩ := el_cons.1 hq
    rw [rk_cons] at hpr hqr
    have hc3 : c ≤ 3 := by cases t <;> simp [bd] at hc <;> omega
    have hd3 : d ≤ 3 := by cases u <;> simp [bd] at hd <;> omega
    -- the first coordinate is preserved
    have first : ∀ (c : Nat) (s : Bool) (z : List Nat), c ≤ 3 →
        ∃ w, sliceMap f₀ f₁ f₂ g (s, c :: z) = ((sliceMap f₀ f₁ f₂ g (s, c :: z)).1, c :: w) := by
      intro c s z hc
      match c, hc with
      | 0, _ => exact ⟨_, rfl⟩
      | 1, _ => exact ⟨_, rfl⟩
      | 2, _ => exact ⟨_, rfl⟩
      | 3, _ => exact ⟨_, rfl⟩
    have hcd : c = d := by
      obtain ⟨w, hw⟩ := first c t x hc3
      obtain ⟨w', hw'⟩ := first d u y hd3
      rw [hw, hw'] at heq
      simp at heq
      exact heq.2.1
    subst hcd
    have pair : ∀ (f : Bool × List Nat → Bool × List Nat) (j : Nat),
        (∀ p q, El a p → rk p = j → El a q → rk q = j → f p = f q → p = q) →
        rk (t, x) = j → rk (u, y) = j →
        ((f (t, x)).1, c :: (f (t, x)).2) = ((f (u, y)).1, c :: (f (u, y)).2) →
        (t, c :: x) = (u, c :: y) := by
      intro f j hi h1 h2 h
      have hf : f (t, x) = f (u, y) := by
        simp at h
        exact Prod.ext h.1 h.2
      have := hi (t, x) (u, y) hp' h1 hq' h2 hf
      simp at this
      simp [this.1, this.2]
    match c, hc3, hc, hd, hp, hq, hpr, hqr, heq with
    | 0, _, _, _, _, _, hpr, hqr, heq => exact pair f₀ (k + 4) i₀ (by omega) (by omega) heq
    | 1, _, _, _, _, _, hpr, hqr, heq => exact pair f₁ (k + 3) i₁ (by omega) (by omega) heq
    | 2, _, _, _, _, _, hpr, hqr, heq => exact pair f₂ (k + 2) i₂ (by omega) (by omega) heq
    | 3, _, hc, hd, _, _, hpr, hqr, heq =>
      have ht : t = true := by
        cases t
        · simp [bd] at hc
        · rfl
      have hu : u = true := by
        cases u
        · simp [bd] at hd
        · rfl
      subst ht hu
      have hx : x.sum = k := by simp [rk] at hpr; omega
      have hy : y.sum = k := by simp [rk] at hqr; omega
      have hg : g x = g y := by simpa [sliceMap] using heq
      have := ig x y hp' hx hq' hy hg
      subst this
      rfl

/-! ### Below the middles, and copying everything -/

/-- below the middles both cubes have their own injections. -/
theorem trivial_range (a e : Nat) (hQ : InjQ a (e + 1)) (hR : InjR a e) : D a (e + 1) := by
  obtain ⟨q, mq, iq⟩ := hQ
  obtain ⟨r, mr, ir⟩ := hR
  refine ⟨fun p => (p.1, if p.1 then r p.2 else q p.2), ?_, ?_⟩
  · rintro ⟨t, x⟩ hel hrk
    cases t with
    | false =>
      have hs : x.sum = e + 1 := by simpa [rk] using hrk
      obtain ⟨b, c⟩ := mq x hel hs
      exact ⟨b, by simp [rk, c.sum, hs], c⟩
    | true =>
      have hs : x.sum = e := by simp [rk] at hrk; omega
      obtain ⟨b, c⟩ := mr x hel hs
      exact ⟨b, by simp [rk, c.sum, hs], c⟩
  · rintro ⟨t, x⟩ ⟨u, y⟩ hp hpr hq hqr h
    simp at h
    obtain ⟨htu, h⟩ := h
    subst htu
    cases t with
    | false =>
      simp at h
      have := iq x y hp (by simpa [rk] using hpr) hq (by simpa [rk] using hqr) h
      simp [this]
    | true =>
      simp at h
      have := ir x y hp (by simp [rk] at hpr; omega) hq (by simp [rk] at hqr; omega) h
      simp [this]

/-- `lema:copia`: if the images of an injection `[0,3]^a_e → [0,3]^a_{e+1}` all have a `3`,
copy all of `[0,2]^a_{e+1}` into `[0,3]^a_{e+1}`. -/
theorem copy_all (a e : Nat) (hH : H a e) : D a (e + 1) := by
  obtain ⟨g, mg, ig⟩ := hH
  refine ⟨fun p => (true, if p.1 then g p.2 else p.2), ?_, ?_⟩
  · rintro ⟨t, x⟩ hel hrk
    cases t with
    | false =>
      refine ⟨⟨hel.1, fun v hv => by have := hel.2 v hv; simp [bd] at this ⊢; omega⟩, ?_, rfl⟩
      simp [rk] at hrk ⊢; omega
    | true =>
      have hs : x.sum = e := by simp [rk] at hrk; omega
      obtain ⟨b, c, _⟩ := mg x hel hs
      exact ⟨b, by simp [rk, c.sum, hs], c⟩
  · rintro ⟨t, x⟩ ⟨u, y⟩ hp hpr hq hqr h
    simp at h
    cases t <;> cases u <;> simp at h
    · simp [h]
    · -- `x` has no `3`, `g y` has one
      have hy : y.sum = e := by simp [rk] at hqr; omega
      have h3 := (mg y hq hy).2.2
      rw [← h] at h3
      have := hp.2 3 h3
      simp [bd] at this
    · have hx : x.sum = e := by simp [rk] at hpr; omega
      have h3 := (mg x hp hx).2.2
      rw [h] at h3
      have := hq.2 3 h3
      simp [bd] at this
    · have := ig x y hp (by simp [rk] at hpr; omega) hq (by simp [rk] at hqr; omega) h
      simp [this]

/-- the slicing lemma for `H` (`lema:copia`): cut `[0,3]^(a+1)` by the first coordinate `c`;
slices `c ≤ 2` use `H` for `a`, the slice `c = 3` any injection along covers. -/
def sliceH (g₀ g₁ g₂ r : List Nat → List Nat) : List Nat → List Nat
  | 0 :: x => 0 :: g₀ x
  | 1 :: x => 1 :: g₁ x
  | 2 :: x => 2 :: g₂ x
  | 3 :: x => 3 :: r x
  | x => x

theorem slicingH (a k : Nat) (h₀ : H a (k + 3)) (h₁ : H a (k + 2)) (h₂ : H a (k + 1))
    (h₃ : InjR a k) : H (a + 1) (k + 3) := by
  obtain ⟨g₀, m₀, i₀⟩ := h₀
  obtain ⟨g₁, m₁, i₁⟩ := h₁
  obtain ⟨g₂, m₂, i₂⟩ := h₂
  obtain ⟨r, mr, ir⟩ := h₃
  have slice : ∀ (c j : Nat) (g : List Nat → List Nat), c ≤ 3 →
      (∀ x, Box 3 a x → x.sum = j → Box 3 a (g x) ∧ Cov x (g x) ∧ 3 ∈ g x) →
      ∀ x, Box 3 a x → x.sum = j →
        Box 3 (a + 1) (c :: g x) ∧ Cov (c :: x) (c :: g x) ∧ 3 ∈ c :: g x := by
    intro c j g hc hg x hb hs
    obtain ⟨b, cv, h3⟩ := hg x hb hs
    exact ⟨box_cons.2 ⟨hc, b⟩, Cov.tail c cv, List.mem_cons_of_mem c h3⟩
  refine ⟨sliceH g₀ g₁ g₂ r, ?_, ?_⟩
  · intro x hb hs
    rcases x with _ | ⟨c, x⟩
    · exact absurd hb.1 (by simp)
    obtain ⟨hc, hb'⟩ := box_cons.1 hb
    simp [List.sum_cons] at hs
    match c, hc, hs with
    | 0, _, hs => exact slice 0 (k + 3) g₀ (by omega) m₀ x hb' (by omega)
    | 1, _, hs => exact slice 1 (k + 2) g₁ (by omega) m₁ x hb' (by omega)
    | 2, _, hs => exact slice 2 (k + 1) g₂ (by omega) m₂ x hb' (by omega)
    | 3, _, hs =>
      obtain ⟨b, cv⟩ := mr x hb' (by omega)
      exact ⟨box_cons.2 ⟨by omega, b⟩, Cov.tail 3 cv, by simp [sliceH]⟩
  · intro x y hx sx hy sy h
    rcases x with _ | ⟨c, x⟩
    · exact absurd hx.1 (by simp)
    rcases y with _ | ⟨d, y⟩
    · exact absurd hy.1 (by simp)
    obtain ⟨hc, hx'⟩ := box_cons.1 hx
    obtain ⟨hd, hy'⟩ := box_cons.1 hy
    simp [List.sum_cons] at sx sy
    have head : ∀ (c : Nat) (z : List Nat), c ≤ 3 → ∃ w, sliceH g₀ g₁ g₂ r (c :: z) = c :: w := by
      intro c z hc
      match c, hc with
      | 0, _ => exact ⟨_, rfl⟩
      | 1, _ => exact ⟨_, rfl⟩
      | 2, _ => exact ⟨_, rfl⟩
      | 3, _ => exact ⟨_, rfl⟩
    have hcd : c = d := by
      obtain ⟨w, hw⟩ := head c x hc
      obtain ⟨w', hw'⟩ := head d y hd
      rw [hw, hw'] at h
      simp at h
      exact h.1
    subst hcd
    match c, hc, sx, sy, h with
    | 0, _, sx, sy, h =>
      simp [sliceH] at h; rw [i₀ x y hx' (by omega) hy' (by omega) h]
    | 1, _, sx, sy, h =>
      simp [sliceH] at h; rw [i₁ x y hx' (by omega) hy' (by omega) h]
    | 2, _, sx, sy, h =>
      simp [sliceH] at h; rw [i₂ x y hx' (by omega) hy' (by omega) h]
    | 3, _, sx, sy, h =>
      simp [sliceH] at h; rw [ir x y hx' (by omega) hy' (by omega) h]

/-! ### The reduction to the top values -/

/-- one step: `D (a+1) e` for `e ≤ ⌊3a/2⌋` from `D a` on its whole range (and the classical
injections below the middles). -/
theorem step (a e : Nat) (ha : 5 ≤ a) (he : a + 1 ≤ e) (he' : e ≤ 3 * a / 2)
    (hQ : ∀ n d, d < n → InjQ n d) (hR : ∀ n d, 2 * d < 3 * n → InjR n d)
    (ih : ∀ e', a ≤ e' → e' ≤ 3 * a / 2 → D a e') : D (a + 1) e := by
  -- `D a e'` for every `e' ≤ ⌊3a/2⌋` with `e' ≥ 1`
  have all : ∀ e', 1 ≤ e' → e' ≤ 3 * a / 2 → D a e' := by
    intro e' h1 h2
    by_cases hlt : e' < a
    · obtain ⟨j, rfl⟩ : ∃ j, e' = j + 1 := ⟨e' - 1, by omega⟩
      exact trivial_range a j (hQ a (j + 1) hlt) (hR a j (by omega))
    · exact ih e' (by omega) h2
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 4 := ⟨e - 4, by omega⟩
  exact slicing a k (all _ (by omega) he') (all _ (by omega) (by omega))
    (all _ (by omega) (by omega)) (hR a k (by omega))

/-- `cor:reduccion`, finite form: the case `a = 5`, the top values for `6 ≤ a ≤ A`, and the
classical injections give the two-cube statement for `5 ≤ a ≤ A`. -/
theorem reduction_upto (A : Nat)
    (hQ : ∀ n d, d < n → InjQ n d) (hR : ∀ n d, 2 * d < 3 * n → InjR n d)
    (base : ∀ e, 5 ≤ e → e ≤ 7 → D 5 e)
    (top : ∀ a e, 6 ≤ a → a ≤ A → 3 * (a - 1) / 2 < e → e ≤ 3 * a / 2 → D a e) :
    ∀ a e, 5 ≤ a → a ≤ A → a ≤ e → e ≤ 3 * a / 2 → D a e := by
  intro a
  induction a with
  | zero => intro e h; omega
  | succ n ih =>
    intro e h5 hA h1 h2
    by_cases hn : n + 1 = 5
    · rw [hn] at h1 h2 ⊢
      exact base e h1 (by omega)
    · by_cases htop : 3 * n / 2 < e
      · exact top (n + 1) e (by omega) hA (by simpa using htop) h2
      · exact step n e (by omega) h1 (by omega) hQ hR
          (fun e' a1 a2 => ih e' (by omega) (by omega) a1 a2)

/-- `cor:reduccion`: the same for all `a ≥ 5`. -/
theorem reduction
    (hQ : ∀ n d, d < n → InjQ n d) (hR : ∀ n d, 2 * d < 3 * n → InjR n d)
    (base : ∀ e, 5 ≤ e → e ≤ 7 → D 5 e)
    (top : ∀ a e, 6 ≤ a → 3 * (a - 1) / 2 < e → e ≤ 3 * a / 2 → D a e) :
    ∀ a e, 5 ≤ a → a ≤ e → e ≤ 3 * a / 2 → D a e :=
  fun a e h5 h1 h2 =>
    reduction_upto a hQ hR base (fun a' e' h6 _ h3 h4 => top a' e' h6 h3 h4) a e h5 (Nat.le_refl a) h1 h2

end Cubos
