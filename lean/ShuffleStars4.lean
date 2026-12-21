/-!
# Star against star: the two-layer poset of `(St₂, St_b)` (Lean 4 core, no Mathlib)

Companion to `wip/round15/estrellas2/estrellas2.tex` (`lema:cortes2`, `corol:reduccion2`,
`obs:copia2`) and `scripts/shuffle_stars4.py`.

By `lema:coordestrellas`(ii), `J(P_{St₂,St_b}) ≅ {(R, X) : R, X_j ∈ D, X_j ≤ R}` with
`D = B₂ ⊕ 1̂ = {∅, {1}, {2}, {1,2}, ⊤}`.  We code `D` by `0, 1, 2, 3, 4` (`∅, {1}, {2}, {1,2}, ⊤`);
its covers are `0 ⋖ 1`, `0 ⋖ 2`, `1 ⋖ 3`, `2 ⋖ 3`, `3 ⋖ 4` and its rank is `0, 1, 1, 2, 3`.
Above the level `b+2` only the layers `R = {1,2}` and `R = ⊤` remain, i.e. the two-layer poset
`P_b = B₂^b × {0} ∪ D^b × {1}` (rank `|x| + t`; covers inside each layer and the copy
`(x, 0) ⋖ (x, 1)`), shifted by `2`.  `DD b e` asks for an order-matching of `P_b` from rank `e`
to rank `e + 1` (an injective map along covers).

Main results (general, for all `b`; no `decide`):
* `slicing` (`lema:cortes2`): `DD b (k+4)`, `DD b (k+3)`, `DD b (k+2)` and an injection
  `D^b_k → D^b_{k+1}` along covers give `DD (b+1) (k+4)` (cut by the first coordinate; the
  slices `{1}` and `{2}` both use `DD b (k+3)`);
* `trivial_range`: injections `(B₂^b)_{e+1} → (B₂^b)_{e+2}` and `D^b_e → D^b_{e+1}` give
  `DD b (e+1)`;
* `copy_all` (`obs:copia2`): an injection `D^b_e → D^b_{e+1}` along covers whose images all
  contain `⊤` gives `DD b (e+1)`;
* `reduction_upto`, `reduction` (`corol:reduccion2`): with a function `p` (the first largest
  level of `D^b`) such that `n ≤ p n`, the injections `(B₂^n)_d → (B₂^n)_{d+1}`
  for `d < n` (symmetric chains of `B_{2n}`) and `D^n_d → D^n_{d+1}` for `d < p n` (the
  product theorem) as hypotheses, the case `b = b₀` on `b₀ ≤ e ≤ p b₀` and the top values
  `p (b-1) < e ≤ p b` for `b > b₀` give `DD b e` for all `b ≥ b₀` and `b ≤ e ≤ p b`.
  This is how it is used with the computations of `scripts/shuffle_stars4.py` (`b₀ = 8`).
-/

namespace StarStar

/-- the rank of `D = {∅, {1}, {2}, {1,2}, ⊤}` coded by `0, 1, 2, 3, 4`. -/
def dr : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ => 3

/-- the covers of `D`. -/
def dc (u v : Nat) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

theorem dc_rank {u v : Nat} (h : dc u v) : dr v = dr u + 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- the rank of a vector of `D^b`. -/
def vr : List Nat → Nat
  | [] => 0
  | v :: x => dr v + vr x

/-- `Cov x y`: `y` is `x` with one coordinate raised along a cover of `D`. -/
inductive Cov : List Nat → List Nat → Prop
  | head {u v : Nat} (h : dc u v) (xs : List Nat) : Cov (u :: xs) (v :: xs)
  | tail (c : Nat) {xs ys : List Nat} : Cov xs ys → Cov (c :: xs) (c :: ys)

theorem Cov.rank {x y : List Nat} (h : Cov x y) : vr y = vr x + 1 := by
  induction h with
  | head h xs => simp [vr, dc_rank h]; omega
  | tail c _ ih => simp [vr, ih]; omega

theorem Cov.length {x y : List Nat} (h : Cov x y) : y.length = x.length := by
  induction h with
  | head _ xs => simp
  | tail c _ ih => simp [ih]

/-- `x ∈ {0,…,r}^b`: for `r = 3` this is `B₂^b`, for `r = 4` it is `D^b`. -/
def Box (r b : Nat) (x : List Nat) : Prop := x.length = b ∧ ∀ v ∈ x, v ≤ r

/-- the bound of the layer: `3` for `t = false` (`B₂^b`), `4` for `t = true` (`D^b`). -/
def bd (t : Bool) : Nat := if t then 4 else 3

/-- elements of `P_b`. -/
def El (b : Nat) (p : Bool × List Nat) : Prop := Box (bd p.1) b p.2

/-- rank in `P_b`: `|x| + t`. -/
def rk (p : Bool × List Nat) : Nat := vr p.2 + (if p.1 then 1 else 0)

/-- covers of `P_b` (in the order "lower, upper"). -/
def Edge : Bool × List Nat → Bool × List Nat → Prop
  | (false, x), (false, y) => Cov x y
  | (false, x), (true, y) => x = y
  | (true, x), (true, y) => Cov x y
  | (true, _), (false, _) => False

/-- an order-matching of `P_b` from rank `k` to rank `k+1`. -/
def DD (b k : Nat) : Prop :=
  ∃ f : Bool × List Nat → Bool × List Nat,
    (∀ p, El b p → rk p = k → El b (f p) ∧ rk (f p) = k + 1 ∧ Edge p (f p)) ∧
    (∀ p q, El b p → rk p = k → El b q → rk q = k → f p = f q → p = q)

/-- an injection `{0,…,r}^b_d → {0,…,r}^b_{d+1}` along covers (ranks of `D`). -/
def Inj (r b d : Nat) : Prop :=
  ∃ g : List Nat → List Nat,
    (∀ x, Box r b x → vr x = d → Box r b (g x) ∧ Cov x (g x)) ∧
    (∀ x y, Box r b x → vr x = d → Box r b y → vr y = d → g x = g y → x = y)

/-- injections inside `B₂^b ≅ B_{2b}`. -/
abbrev InjQ (b d : Nat) : Prop := Inj 3 b d
/-- injections inside `D^b`. -/
abbrev InjD (b d : Nat) : Prop := Inj 4 b d

/-- the analogue of `lema:trinomial`/`lema:copia`: an injection `D^b_d → D^b_{d+1}` along
covers whose images all contain `⊤`. -/
def H (b d : Nat) : Prop :=
  ∃ g : List Nat → List Nat,
    (∀ x, Box 4 b x → vr x = d → Box 4 b (g x) ∧ Cov x (g x) ∧ 4 ∈ g x) ∧
    (∀ x y, Box 4 b x → vr x = d → Box 4 b y → vr y = d → g x = g y → x = y)

/-! ### Elementary facts -/

theorem box_cons {r b c : Nat} {x : List Nat} : Box r (b + 1) (c :: x) ↔ c ≤ r ∧ Box r b x := by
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

theorem el_cons {b c : Nat} {t : Bool} {x : List Nat} :
    El (b + 1) (t, c :: x) ↔ c ≤ bd t ∧ El b (t, x) := box_cons

theorem rk_cons (t : Bool) (c : Nat) (x : List Nat) : rk (t, c :: x) = dr c + rk (t, x) := by
  simp [rk, vr]; omega

theorem edge_cons {p q : Bool × List Nat} (c : Nat) (h : Edge p q) :
    Edge (p.1, c :: p.2) (q.1, c :: q.2) := by
  rcases p with ⟨t, x⟩
  rcases q with ⟨u, y⟩
  cases t <;> cases u <;> simp [Edge] at h ⊢
  · exact Cov.tail c h
  · exact h
  · exact Cov.tail c h

theorem bd_ge_three (t : Bool) : 3 ≤ bd t := by cases t <;> simp [bd]

/-! ### The slicing lemma -/

/-- the matching of `lema:cortes2`: cut by the first coordinate `c`; the slices `c = 0`,
`c ∈ {1, 2}` and `c = 3` use matchings `f₀, f₁, f₂` of `P_b`, the slice `c = 4` (only in the
layer `D^b`) uses `g`. -/
def sliceMap (f₀ f₁ f₂ : Bool × List Nat → Bool × List Nat) (g : List Nat → List Nat) :
    Bool × List Nat → Bool × List Nat
  | (t, 0 :: x) => ((f₀ (t, x)).1, 0 :: (f₀ (t, x)).2)
  | (t, 1 :: x) => ((f₁ (t, x)).1, 1 :: (f₁ (t, x)).2)
  | (t, 2 :: x) => ((f₁ (t, x)).1, 2 :: (f₁ (t, x)).2)
  | (t, 3 :: x) => ((f₂ (t, x)).1, 3 :: (f₂ (t, x)).2)
  | (_, 4 :: x) => (true, 4 :: g x)
  | p => p

theorem slicing (b k : Nat) (h₀ : DD b (k + 4)) (h₁ : DD b (k + 3)) (h₂ : DD b (k + 2))
    (h₃ : InjD b k) : DD (b + 1) (k + 4) := by
  obtain ⟨f₀, m₀, i₀⟩ := h₀
  obtain ⟨f₁, m₁, i₁⟩ := h₁
  obtain ⟨f₂, m₂, i₂⟩ := h₂
  obtain ⟨g, mg, ig⟩ := h₃
  -- the image of a slice `c ≤ 3`
  have slice : ∀ (c j : Nat) (f : Bool × List Nat → Bool × List Nat), c ≤ 3 → dr c + j = k + 4 →
      (∀ p, El b p → rk p = j → El b (f p) ∧ rk (f p) = j + 1 ∧ Edge p (f p)) →
      ∀ t x, El b (t, x) → rk (t, x) = j →
        El (b + 1) ((f (t, x)).1, c :: (f (t, x)).2) ∧
        rk ((f (t, x)).1, c :: (f (t, x)).2) = k + 4 + 1 ∧
        Edge (t, c :: x) ((f (t, x)).1, c :: (f (t, x)).2) := by
    intro c j f hc hj hf t x hel hrk
    obtain ⟨e1, e2, e3⟩ := hf (t, x) hel hrk
    refine ⟨el_cons.2 ⟨by have := bd_ge_three (f (t, x)).1; omega, e1⟩, ?_, edge_cons c e3⟩
    have hr : rk ((f (t, x)).1, (f (t, x)).2) = rk (f (t, x)) := rfl
    rw [rk_cons, hr]; omega
  refine ⟨sliceMap f₀ f₁ f₂ g, ?_, ?_⟩
  · rintro ⟨t, x⟩ hel hrk
    rcases x with _ | ⟨c, x⟩
    · exact absurd hel.1 (by simp)
    obtain ⟨hc, hel'⟩ := el_cons.1 hel
    rw [rk_cons] at hrk
    match c, hc, hel, hrk with
    | 0, _, _, hrk =>
      exact slice 0 (k + 4) f₀ (by omega) (by simp [dr]) m₀ t x hel' (by simp [dr] at hrk; omega)
    | 1, _, _, hrk =>
      exact slice 1 (k + 3) f₁ (by omega) (by simp [dr]; omega) m₁ t x hel' (by simp [dr] at hrk; omega)
    | 2, _, _, hrk =>
      exact slice 2 (k + 3) f₁ (by omega) (by simp [dr]; omega) m₁ t x hel' (by simp [dr] at hrk; omega)
    | 3, _, _, hrk =>
      exact slice 3 (k + 2) f₂ (by omega) (by simp [dr]; omega) m₂ t x hel' (by simp [dr] at hrk; omega)
    | 4, hc, _, hrk =>
      cases t with
      | false => simp [bd] at hc
      | true =>
        have hsum : vr x = k := by simp [rk, dr] at hrk; omega
        obtain ⟨gb, gc⟩ := mg x hel' hsum
        refine ⟨el_cons.2 ⟨by simp [bd], gb⟩, ?_, ?_⟩
        · show rk (true, 4 :: g x) = k + 4 + 1
          rw [rk_cons]; simp [rk, dr, gc.rank, hsum]; omega
        · show Cov (4 :: x) (4 :: g x)
          exact Cov.tail 4 gc
    | c + 5, hc, _, _ => exact absurd hc (by cases t <;> simp [bd] <;> omega)
  · rintro ⟨t, x⟩ ⟨u, y⟩ hp hpr hq hqr heq
    rcases x with _ | ⟨c, x⟩
    · exact absurd hp.1 (by simp)
    rcases y with _ | ⟨d, y⟩
    · exact absurd hq.1 (by simp)
    obtain ⟨hc, hp'⟩ := el_cons.1 hp
    obtain ⟨hd, hq'⟩ := el_cons.1 hq
    rw [rk_cons] at hpr hqr
    have hc4 : c ≤ 4 := by cases t <;> simp [bd] at hc <;> omega
    have hd4 : d ≤ 4 := by cases u <;> simp [bd] at hd <;> omega
    -- the first coordinate is preserved
    have first : ∀ (c : Nat) (s : Bool) (z : List Nat), c ≤ 4 →
        ∃ w, sliceMap f₀ f₁ f₂ g (s, c :: z) = ((sliceMap f₀ f₁ f₂ g (s, c :: z)).1, c :: w) := by
      intro c s z hc
      match c, hc with
      | 0, _ => exact ⟨_, rfl⟩
      | 1, _ => exact ⟨_, rfl⟩
      | 2, _ => exact ⟨_, rfl⟩
      | 3, _ => exact ⟨_, rfl⟩
      | 4, _ => exact ⟨_, rfl⟩
    have hcd : c = d := by
      obtain ⟨w, hw⟩ := first c t x hc4
      obtain ⟨w', hw'⟩ := first d u y hd4
      rw [hw, hw'] at heq
      simp at heq
      exact heq.2.1
    subst hcd
    have pair : ∀ (f : Bool × List Nat → Bool × List Nat) (j : Nat),
        (∀ p q, El b p → rk p = j → El b q → rk q = j → f p = f q → p = q) →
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
    match c, hc4, hc, hd, hp, hq, hpr, hqr, heq with
    | 0, _, _, _, _, _, hpr, hqr, heq =>
      exact pair f₀ (k + 4) i₀ (by simp [dr] at hpr; omega) (by simp [dr] at hqr; omega) heq
    | 1, _, _, _, _, _, hpr, hqr, heq =>
      exact pair f₁ (k + 3) i₁ (by simp [dr] at hpr; omega) (by simp [dr] at hqr; omega) heq
    | 2, _, _, _, _, _, hpr, hqr, heq =>
      exact pair f₁ (k + 3) i₁ (by simp [dr] at hpr; omega) (by simp [dr] at hqr; omega) heq
    | 3, _, _, _, _, _, hpr, hqr, heq =>
      exact pair f₂ (k + 2) i₂ (by simp [dr] at hpr; omega) (by simp [dr] at hqr; omega) heq
    | 4, _, hc, hd, _, _, hpr, hqr, heq =>
      have ht : t = true := by
        cases t
        · simp [bd] at hc
        · rfl
      have hu : u = true := by
        cases u
        · simp [bd] at hd
        · rfl
      subst ht hu
      have hx : vr x = k := by simp [rk, dr] at hpr; omega
      have hy : vr y = k := by simp [rk, dr] at hqr; omega
      have hg : g x = g y := by simpa [sliceMap] using heq
      have := ig x y hp' hx hq' hy hg
      subst this
      rfl

/-! ### Below the middles, and copying everything -/

/-- inside each layer separately. -/
theorem trivial_range (b e : Nat) (hQ : InjQ b (e + 1)) (hD : InjD b e) : DD b (e + 1) := by
  obtain ⟨q, mq, iq⟩ := hQ
  obtain ⟨r, mr, ir⟩ := hD
  refine ⟨fun p => (p.1, if p.1 then r p.2 else q p.2), ?_, ?_⟩
  · rintro ⟨t, x⟩ hel hrk
    cases t with
    | false =>
      have hs : vr x = e + 1 := by simpa [rk] using hrk
      obtain ⟨hb, hc⟩ := mq x hel hs
      exact ⟨hb, by simp [rk, hc.rank, hs], hc⟩
    | true =>
      have hs : vr x = e := by simp [rk] at hrk; omega
      obtain ⟨hb, hc⟩ := mr x hel hs
      exact ⟨hb, by simp [rk, hc.rank, hs], hc⟩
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

/-- `obs:copia2`: if the images of an injection `D^b_e → D^b_{e+1}` all contain `⊤`, copy
all of `(B₂^b)_{e+1}` into `D^b_{e+1}`. -/
theorem copy_all (b e : Nat) (hH : H b e) : DD b (e + 1) := by
  obtain ⟨g, mg, ig⟩ := hH
  refine ⟨fun p => (true, if p.1 then g p.2 else p.2), ?_, ?_⟩
  · rintro ⟨t, x⟩ hel hrk
    cases t with
    | false =>
      refine ⟨⟨hel.1, fun v hv => by have := hel.2 v hv; simp [bd] at this ⊢; omega⟩, ?_, rfl⟩
      simp [rk] at hrk ⊢; omega
    | true =>
      have hs : vr x = e := by simp [rk] at hrk; omega
      obtain ⟨hb, hc, _⟩ := mg x hel hs
      exact ⟨hb, by simp [rk, hc.rank, hs], hc⟩
  · rintro ⟨t, x⟩ ⟨u, y⟩ hp hpr hq hqr h
    simp at h
    cases t <;> cases u <;> simp at h
    · simp [h]
    · -- `x` has no `⊤`, `g y` has one
      have hy : vr y = e := by simp [rk] at hqr; omega
      have h4 := (mg y hq hy).2.2
      rw [← h] at h4
      have := hp.2 4 h4
      simp [bd] at this
    · have hx : vr x = e := by simp [rk] at hpr; omega
      have h4 := (mg x hp hx).2.2
      rw [h] at h4
      have := hq.2 4 h4
      simp [bd] at this
    · have := ig x y hp (by simp [rk] at hpr; omega) hq (by simp [rk] at hqr; omega) h
      simp [this]

/-! ### The reduction to the top values -/

/-- one step: `DD (n+1) e` for `n+1 ≤ e ≤ p n` from `DD n` on `[n, p n]`. -/
theorem step (p : Nat → Nat) (n e : Nat) (hn : 3 ≤ n) (he : n + 1 ≤ e) (he' : e ≤ p n)
    (hQ : ∀ m d, d < m → InjQ m d) (hD : ∀ m d, d < p m → InjD m d)
    (ih : ∀ e', n ≤ e' → e' ≤ p n → DD n e') : DD (n + 1) e := by
  have all : ∀ e', 1 ≤ e' → e' ≤ p n → DD n e' := by
    intro e' h1 h2
    by_cases hlt : e' < n
    · obtain ⟨j, rfl⟩ : ∃ j, e' = j + 1 := ⟨e' - 1, by omega⟩
      exact trivial_range n j (hQ n (j + 1) hlt) (hD n j (by omega))
    · exact ih e' (by omega) h2
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 4 := ⟨e - 4, by omega⟩
  exact slicing n k (all _ (by omega) he') (all _ (by omega) (by omega))
    (all _ (by omega) (by omega)) (hD n k (by omega))

/-- `corol:reduccion2`, finite form: the case `b = b₀`, the top values for `b₀ < b ≤ B`, and the
injections inside the layers give `DD b e` for `b₀ ≤ b ≤ B` and `b ≤ e ≤ p b`. -/
theorem reduction_upto (p : Nat → Nat) (b₀ B : Nat) (h₀ : 3 ≤ b₀)
    (hp : ∀ n, n ≤ p n)
    (hQ : ∀ m d, d < m → InjQ m d) (hD : ∀ m d, d < p m → InjD m d)
    (base : ∀ e, b₀ ≤ e → e ≤ p b₀ → DD b₀ e)
    (top : ∀ b e, b₀ < b → b ≤ B → p (b - 1) < e → e ≤ p b → DD b e) :
    ∀ b e, b₀ ≤ b → b ≤ B → b ≤ e → e ≤ p b → DD b e := by
  intro b
  induction b with
  | zero => intro e h; omega
  | succ n ih =>
    intro e h5 hB h1 h2
    by_cases hn : n + 1 = b₀
    · rw [hn] at h1 h2 ⊢
      exact base e h1 h2
    · by_cases htop : p n < e
      · exact top (n + 1) e (by omega) hB (by simpa using htop) h2
      · exact step p n e (by omega) h1 (by have := hp n; omega) hQ hD
          (fun e' a1 a2 => ih e' (by omega) (by omega) a1 a2)

/-- `corol:reduccion2`: the same for all `b ≥ b₀`. -/
theorem reduction (p : Nat → Nat) (b₀ : Nat) (h₀ : 3 ≤ b₀)
    (hp : ∀ n, n ≤ p n)
    (hQ : ∀ m d, d < m → InjQ m d) (hD : ∀ m d, d < p m → InjD m d)
    (base : ∀ e, b₀ ≤ e → e ≤ p b₀ → DD b₀ e)
    (top : ∀ b e, b₀ < b → p (b - 1) < e → e ≤ p b → DD b e) :
    ∀ b e, b₀ ≤ b → b ≤ e → e ≤ p b → DD b e :=
  fun b e h5 h1 h2 =>
    reduction_upto p b₀ b h₀ hp hQ hD base (fun b' e' h6 _ h3 h4 => top b' e' h6 h3 h4)
      b e h5 (Nat.le_refl b) h1 h2

end StarStar
