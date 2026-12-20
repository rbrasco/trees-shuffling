/-!
# Shuffles up to automorphisms: `|Fix(g)| = |J(P/⟨g⟩)|` and Burnside with quotients
(Lean 4 core, no Mathlib)

Completes the formalisation of Proposición `prop:burnside` of
`latex/extensiones/extensiones.tex` begun in `ShuffleBurnside.lean`. Standalone:
§1–§5 (up to `quotient_order`) are copied verbatim from `ShuffleBurnside.lean`
(namespace renamed; its computable `quotIdealCount` and the `native_decide`
table of §6 are omitted). New here: §4′ and the end of §5.

**Proved (no `sorry`, no `native_decide`; only `propext`, `Classical.choice`,
`Quot.sound`):**

* §4′ for a finite group acting on a finite relation `(P, ≤)` by automorphisms
  (`PosetAction`) and `g ∈ G`: the quotient `P/⟨g⟩` as in the paper (`orbit`,
  `quot`: the set of `⟨g⟩`-orbits; `quotLe`: `O ≤ O'` iff `p ≤ p'` for some
  `p ∈ O`, `p' ∈ O'`); the explicit bijection `Fix(g) ≅ J(P/⟨g⟩)`
  (`toQuot`: a fixed ideal ↦ the orbits it contains; `ofQuot`: a set of orbits ↦
  its union; `toQuot_mem`, `ofQuot_mem`, `ofQuot_toQuot`, `toQuot_ofQuot`,
  `fix_quot_bijection`); `fixCount_eq_quot : |Fix(g)| = |J(P/⟨g⟩)|`; and
  Burnside with quotients, `burnside_quot : |G| · #orbits = Σ_g |J(P/⟨g⟩)|`,
  `orbitCount_eq_div : #orbits = (Σ_g |J(P/⟨g⟩)|) / |G|`.
* §5 for trees, with the paper's `P = V(S)^op × V(T)` (`ple`):
  `fixCount_shuffles`, `burnside_shuffles_quot`, `prop_burnside :
  orbits S T = (Σ_{g ∈ G} |J(P/⟨g⟩)|) / (|Aut V(S)| · |Aut V(T)|)`.
  Lean's admissible sets are the ideals of `P^op` (`admissible_iff_ideal`);
  the passage to `P` uses `quotLe_flip` (`(P/⟨g⟩)^op = P^op/⟨g⟩`) and
  `length_ideals_flip` (`|J(R^op)| = |J(R)|`, by complements).

**Not formalised:** the dendroidal side (as in `ShuffleBurnside.lean`).
-/

set_option linter.unusedSectionVars false

namespace ShuffleBurnside2

/-! ## 1. List helpers -/

section Helpers
variable {α γ : Type}

theorem nodup_map_on {f : α → γ} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hinj => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on h.2 (fun x hx y hy => hinj x
      (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) he.symm
    exact h.1 (this ▸ hb)

/-- An injective map from a duplicate-free list into another list. -/
theorem length_le_of_injOn {f : α → γ} {l₁ : List α} {l₂ : List γ} (h₁ : l₁.Nodup)
    (hmap : ∀ a ∈ l₁, f a ∈ l₂) (hinj : ∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → a = b) :
    l₁.length ≤ l₂.length := by
  have h := List.Nodup.length_le_of_subset (nodup_map_on h₁ hinj) (l₂ := l₂) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hmap a ha)
  simpa using h

/-- A duplicate-free sublist-by-membership of the same length contains everything. -/
theorem subset_of_length_le {l₁ l₂ : List α} (h₁ : l₁.Nodup) (hsub : l₁ ⊆ l₂)
    (hlen : l₂.length ≤ l₁.length) : l₂ ⊆ l₁ := by
  intro a ha
  refine Classical.byContradiction fun hn => ?_
  have : (a :: l₁).length ≤ l₂.length :=
    List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hn, h₁⟩)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hsub hx)
  simp at this; omega

theorem sum_map_zero (l : List α) (f : α → Nat) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sum_map_add (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_congr {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem mul_sum_map (n : Nat) (l : List α) (f : α → Nat) :
    n * (l.map f).sum = (l.map fun a => n * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-- If `n * f a = c` on a list, then `n * Σ f = |l| * c`. -/
theorem mul_sum_const {l : List α} {f : α → Nat} {n c : Nat} (h : ∀ a ∈ l, n * f a = c) :
    n * (l.map f).sum = l.length * c := by
  rw [mul_sum_map, sum_map_congr h]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

variable [BEq α] [LawfulBEq α]

theorem sum_indicator_eq_one {a : α} : ∀ {O : List α}, O.Nodup → a ∈ O →
    (O.map fun z => if (a == z) = true then 1 else 0).sum = 1
  | [], _, h => absurd h List.not_mem_nil
  | z :: O, hn, h => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases haz : a = z
    · subst haz
      rw [sum_map_zero O _ (fun y hy => by
        have : a ≠ y := fun e => hn.1 (e ▸ hy)
        simp [this])]
      simp
    · have hO : a ∈ O := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h haz
        · exact h
      rw [sum_indicator_eq_one hn.2 hO]
      simp [haz]

/-- Splitting a list into the fibres of a map with values in a duplicate-free list. -/
theorem length_eq_sum_fibres {G : Type} (f : G → α) {O : List α} (hO : O.Nodup) :
    ∀ (l : List G), (∀ g ∈ l, f g ∈ O) →
      l.length = (O.map fun z => (l.filter fun g => f g == z).length).sum
  | [], _ => by rw [sum_map_zero O _ (fun _ _ => by simp)]; rfl
  | g :: l, h => by
    have ih := length_eq_sum_fibres f hO l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have e : (O.map fun z => ((g :: l).filter fun g => f g == z).length) =
        (O.map fun z => (if (f g == z) = true then 1 else 0) +
          (l.filter fun g => f g == z).length) := by
      apply List.map_congr_left
      intro z _
      by_cases hz : (f g == z) = true <;> simp [hz] <;> omega
    rw [e, sum_map_add, sum_indicator_eq_one hO (h g List.mem_cons_self), ← ih]
    simp; omega

omit [BEq α] [LawfulBEq α] in
/-- Double counting of a relation between two lists. -/
theorem sum_filter_comm {G : Type} (R : G → α → Bool) (ys : List α) :
    ∀ gs : List G, (gs.map fun g => (ys.filter (R g)).length).sum =
      (ys.map fun y => (gs.filter fun g => R g y).length).sum
  | [] => by rw [sum_map_zero ys _ (fun _ _ => by simp)]; rfl
  | g :: gs => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_filter_comm R ys gs]
    have e : (ys.map fun y => ((g :: gs).filter fun g => R g y).length) =
        (ys.map fun y => (if R g y = true then 1 else 0) +
          (gs.filter fun g => R g y).length) := by
      apply List.map_congr_left
      intro y _
      by_cases hz : R g y = true <;> simp [hz] <;> omega
    rw [e, sum_map_add]
    congr 1
    clear e
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases hz : R g y = true <;> simp [hz, ih] <;> omega

omit [BEq α] [LawfulBEq α] in
theorem length_filter_split (p q : α → Bool) (l : List α) :
    (l.filter p).length = ((l.filter q).filter p).length + ((l.filter fun x => !q x).filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true <;> by_cases hp : p a = true <;>
      simp [hq, hp, ih] <;> omega

end Helpers

/-! ## 2. Finite groups as lists, finite actions, Burnside's lemma -/

/-- A finite group, given by the duplicate-free list of its elements and the
operations; the group laws are only required on the listed elements. -/
structure FinGroup (G : Type) where
  elems : List G
  mul : G → G → G
  one : G
  inv : G → G
  nodup : elems.Nodup
  one_mem : one ∈ elems
  mul_mem : ∀ a ∈ elems, ∀ b ∈ elems, mul a b ∈ elems
  inv_mem : ∀ a ∈ elems, inv a ∈ elems
  mul_assoc : ∀ a ∈ elems, ∀ b ∈ elems, ∀ c ∈ elems, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a ∈ elems, mul one a = a
  inv_mul : ∀ a ∈ elems, mul (inv a) a = one
  mul_inv : ∀ a ∈ elems, mul a (inv a) = one

namespace FinGroup
variable {G : Type} (Γ : FinGroup G)

theorem left_cancel {a b c : G} (ha : a ∈ Γ.elems) (hb : b ∈ Γ.elems) (hc : c ∈ Γ.elems)
    (h : Γ.mul a b = Γ.mul a c) : b = c := by
  have hi := Γ.inv_mem a ha
  calc b = Γ.mul (Γ.mul (Γ.inv a) a) b := by rw [Γ.inv_mul a ha, Γ.one_mul b hb]
    _ = Γ.mul (Γ.inv a) (Γ.mul a b) := Γ.mul_assoc _ hi _ ha _ hb
    _ = Γ.mul (Γ.inv a) (Γ.mul a c) := by rw [h]
    _ = Γ.mul (Γ.mul (Γ.inv a) a) c := (Γ.mul_assoc _ hi _ ha _ hc).symm
    _ = c := by rw [Γ.inv_mul a ha, Γ.one_mul c hc]

theorem mul_one {a : G} (ha : a ∈ Γ.elems) : Γ.mul a Γ.one = a := by
  have hi := Γ.inv_mem a ha
  calc Γ.mul a Γ.one = Γ.mul a (Γ.mul (Γ.inv a) a) := by rw [Γ.inv_mul a ha]
    _ = Γ.mul (Γ.mul a (Γ.inv a)) a := (Γ.mul_assoc _ ha _ hi _ ha).symm
    _ = a := by rw [Γ.mul_inv a ha, Γ.one_mul a ha]

end FinGroup

/-- A left action of a finite group on a finite duplicate-free list `xs`. -/
structure FinAction {G : Type} (Γ : FinGroup G) (α : Type) where
  xs : List α
  act : G → α → α
  nodup : xs.Nodup
  stable : ∀ g ∈ Γ.elems, ∀ x ∈ xs, act g x ∈ xs
  act_one : ∀ x ∈ xs, act Γ.one x = x
  act_mul : ∀ g ∈ Γ.elems, ∀ h ∈ Γ.elems, ∀ x ∈ xs, act (Γ.mul g h) x = act g (act h x)

section Orbits
variable {G α : Type} [BEq α] [LawfulBEq α]

/-- `y` lies in the orbit of `x`. -/
def inOrb (gs : List G) (act : G → α → α) (x y : α) : Bool := gs.any fun g => act g x == y

/-- Orbit representatives: keep the first element, delete its orbit, repeat
(`n` is fuel; `n = xs.length` suffices). -/
def orbitRepsAux (gs : List G) (act : G → α → α) : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: t => x :: orbitRepsAux gs act n (t.filter fun y => !inOrb gs act x y)

def orbitReps (gs : List G) (act : G → α → α) (xs : List α) : List α :=
  orbitRepsAux gs act xs.length xs

/-- The number of orbits. -/
def orbitCount (gs : List G) (act : G → α → α) (xs : List α) : Nat :=
  (orbitReps gs act xs).length

/-- `|Fix g|`, the number of points of `xs` fixed by `g`. -/
def fixCount (act : G → α → α) (g : G) (xs : List α) : Nat :=
  (xs.filter fun x => act g x == x).length

/-- The stabiliser of `x`, as a sublist of `gs`. -/
def stab (gs : List G) (act : G → α → α) (x : α) : List G :=
  gs.filter fun g => act g x == x

theorem inOrb_iff {gs : List G} {act : G → α → α} {x y : α} :
    inOrb gs act x y = true ↔ ∃ g ∈ gs, act g x = y := by
  simp [inOrb]

theorem length_filter_lt (x : α) (t : List α) (p : α → Bool) :
    (t.filter p).length < (x :: t).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem orbitReps_subset (gs : List G) (act : G → α → α) :
    ∀ n (xs : List α), xs.length ≤ n → orbitRepsAux gs act n xs ⊆ xs
  | n, [], _ => by cases n <;> simp [orbitRepsAux]
  | 0, _ :: _, h => by simp at h
  | n + 1, x :: t, h => by
    rw [orbitRepsAux]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · have := length_filter_lt x t (fun y => !inOrb gs act x y)
      exact List.mem_cons_of_mem _ (List.mem_filter.mp
        (orbitReps_subset gs act n _ (by simp at h this ⊢; omega) hr)).1

/-- Distinct representatives lie in distinct orbits. -/
theorem orbitReps_pairwise (gs : List G) (act : G → α → α) :
    ∀ n (xs : List α), xs.length ≤ n →
      (orbitRepsAux gs act n xs).Pairwise fun r r' => inOrb gs act r r' = false
  | n, [], _ => by cases n <;> simp [orbitRepsAux]
  | 0, _ :: _, h => by simp at h
  | n + 1, x :: t, h => by
    rw [orbitRepsAux]
    have := length_filter_lt x t (fun y => !inOrb gs act x y)
    have hl : (t.filter fun y => !inOrb gs act x y).length ≤ n := by
      simp at h this ⊢; omega
    refine List.Pairwise.cons ?_ (orbitReps_pairwise gs act n _ hl)
    intro r' hr'
    have := orbitReps_subset gs act n _ hl hr'
    simpa using (List.mem_filter.mp this).2

section Laws
variable {G α : Type} [BEq α] [LawfulBEq α] (Γ : FinGroup G) (act : G → α → α) (U : List α)
  (hone : ∀ x ∈ U, act Γ.one x = x)
  (hmul : ∀ g ∈ Γ.elems, ∀ h ∈ Γ.elems, ∀ x ∈ U, act (Γ.mul g h) x = act g (act h x))
include hone hmul

/-- Every point lies in the orbit of some representative. -/
theorem orbitReps_cover : ∀ n (xs : List α), xs.length ≤ n → xs ⊆ U →
    ∀ y ∈ xs, ∃ r ∈ orbitRepsAux Γ.elems act n xs, inOrb Γ.elems act r y = true
  | _, [], _, _, y, hy => absurd hy List.not_mem_nil
  | 0, _ :: _, h, _, _, _ => by simp at h
  | n + 1, x :: t, h, hU, y, hy => by
    rw [orbitRepsAux]
    by_cases hxy : inOrb Γ.elems act x y = true
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · have hyt : y ∈ t := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (inOrb_iff.mpr ⟨Γ.one, Γ.one_mem, hone y (hU List.mem_cons_self)⟩) hxy
        · exact hy
      have := length_filter_lt x t (fun y => !inOrb Γ.elems act x y)
      obtain ⟨r, hr, hry⟩ := orbitReps_cover n (t.filter fun y => !inOrb Γ.elems act x y)
        (by simp at h this ⊢; omega)
        (fun z hz => hU (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)) y
        (List.mem_filter.mpr ⟨hyt, by simpa using hxy⟩)
      exact ⟨r, List.mem_cons_of_mem _ hr, hry⟩

/-- Points in one orbit have the same orbit. -/
theorem inOrb_congr {x y : α} (hx : x ∈ U) (hxy : inOrb Γ.elems act x y = true) (z : α) :
    inOrb Γ.elems act y z = inOrb Γ.elems act x z := by
  obtain ⟨h, hh, rfl⟩ := inOrb_iff.mp hxy
  apply Bool.eq_iff_iff.mpr
  rw [inOrb_iff, inOrb_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨Γ.mul g h, Γ.mul_mem _ hg _ hh, hmul g hg h hh x hx⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨Γ.mul g (Γ.inv h), Γ.mul_mem _ hg _ (Γ.inv_mem _ hh), ?_⟩
    have hgi := Γ.mul_mem _ hg _ (Γ.inv_mem _ hh)
    rw [← hmul _ hgi h hh x hx, Γ.mul_assoc _ hg _ (Γ.inv_mem _ hh) _ hh, Γ.inv_mul _ hh,
      Γ.mul_one hg]

/-- The fibre of `g ↦ g·x` over a point of the orbit has the size of the stabiliser. -/
theorem fibre_length {x z : α} (hx : x ∈ U) (hz : inOrb Γ.elems act x z = true) :
    (Γ.elems.filter fun g => act g x == z).length = (stab Γ.elems act x).length := by
  obtain ⟨h, hh, rfl⟩ := inOrb_iff.mp hz
  have hnd : ∀ p : G → Bool, (Γ.elems.filter p).Nodup := fun p => List.Pairwise.filter _ Γ.nodup
  have hi := Γ.inv_mem _ hh
  unfold stab
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := Γ.mul (Γ.inv h)) (hnd _) ?_ ?_
    · intro g hg
      obtain ⟨hg, he⟩ := List.mem_filter.mp hg
      refine List.mem_filter.mpr ⟨Γ.mul_mem _ hi _ hg, beq_iff_eq.mpr ?_⟩
      rw [hmul _ hi _ hg x hx, beq_iff_eq.mp he, ← hmul _ hi _ hh x hx, Γ.inv_mul _ hh, hone x hx]
    · intro a ha b hb e
      exact Γ.left_cancel hi (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 e
  · refine length_le_of_injOn (f := Γ.mul h) (hnd _) ?_ ?_
    · intro g hg
      obtain ⟨hg, he⟩ := List.mem_filter.mp hg
      refine List.mem_filter.mpr ⟨Γ.mul_mem _ hh _ hg, beq_iff_eq.mpr ?_⟩
      rw [hmul _ hh _ hg x hx, beq_iff_eq.mp he]
    · intro a ha b hb e
      exact Γ.left_cancel hh (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 e

/-- **Orbit–stabiliser**: `|G| = |G·x| · |G_x|`. -/
theorem orbit_stabilizer {xs : List α} (hnd : xs.Nodup) (hsub : xs ⊆ U)
    (hst : ∀ g ∈ Γ.elems, ∀ x ∈ xs, act g x ∈ xs) {x : α} (hx : x ∈ xs) :
    Γ.elems.length = (xs.filter (inOrb Γ.elems act x)).length * (stab Γ.elems act x).length := by
  have hO : (xs.filter (inOrb Γ.elems act x)).Nodup := List.Pairwise.filter _ hnd
  rw [length_eq_sum_fibres (fun g => act g x) hO Γ.elems (fun g hg =>
    List.mem_filter.mpr ⟨hst g hg x hx, inOrb_iff.mpr ⟨g, hg, rfl⟩⟩)]
  have := mul_sum_const (n := 1) (c := (stab Γ.elems act x).length)
    (l := xs.filter (inOrb Γ.elems act x))
    (f := fun z => (Γ.elems.filter fun g => act g x == z).length)
    (fun z hz => by
      rw [Nat.one_mul]
      exact fibre_length Γ act U hone hmul (hsub hx) (List.mem_filter.mp hz).2)
  simpa using this

theorem burnside_aux : ∀ n (xs : List α), xs.length ≤ n → xs.Nodup → xs ⊆ U →
    (∀ g ∈ Γ.elems, ∀ x ∈ xs, act g x ∈ xs) →
    Γ.elems.length * (orbitRepsAux Γ.elems act n xs).length =
      (Γ.elems.map fun g => fixCount act g xs).sum
  | n, [], _, _, _, _ => by
    rw [sum_map_zero _ (fun g => fixCount act g []) (fun _ _ => rfl)]
    cases n <;> simp [orbitRepsAux]
  | 0, _ :: _, h, _, _, _ => by simp at h
  | n + 1, x :: t, h, hnd, hU, hst => by
    rw [orbitRepsAux, List.length_cons]
    have hxU : x ∈ U := hU List.mem_cons_self
    have hxx : inOrb Γ.elems act x x = true :=
      inOrb_iff.mpr ⟨Γ.one, Γ.one_mem, hone x hxU⟩
    have hrest_eq : (x :: t).filter (fun y => !inOrb Γ.elems act x y) =
        t.filter (fun y => !inOrb Γ.elems act x y) := by
      rw [List.filter_cons]; simp [hxx]
    have hsplit : ∀ g, fixCount act g (x :: t) =
        fixCount act g ((x :: t).filter (inOrb Γ.elems act x)) +
        fixCount act g (t.filter (fun y => !inOrb Γ.elems act x y)) := by
      intro g; unfold fixCount; rw [length_filter_split _ (inOrb Γ.elems act x), hrest_eq]
    rw [sum_map_congr (fun g _ => hsplit g), sum_map_add]
    have hlen : (t.filter (fun y => !inOrb Γ.elems act x y)).length ≤ n := by
      have := length_filter_lt x t (fun y => !inOrb Γ.elems act x y)
      simp at h this ⊢; omega
    have hrnd : (t.filter (fun y => !inOrb Γ.elems act x y)).Nodup :=
      List.Pairwise.filter _ (List.nodup_cons.mp hnd).2
    have hrU : (t.filter (fun y => !inOrb Γ.elems act x y)) ⊆ U :=
      fun z hz => hU (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)
    have hrst : ∀ g ∈ Γ.elems, ∀ y ∈ t.filter (fun y => !inOrb Γ.elems act x y),
        act g y ∈ t.filter (fun y => !inOrb Γ.elems act x y) := by
      intro g hg y hy
      obtain ⟨hyt, hyq⟩ := List.mem_filter.mp hy
      have hyq : inOrb Γ.elems act x y = false := by simpa using hyq
      have hgy : act g y ∈ x :: t := hst g hg y (List.mem_cons_of_mem _ hyt)
      have hgq : inOrb Γ.elems act x (act g y) = false := by
        cases hc : inOrb Γ.elems act x (act g y)
        · rfl
        · exfalso
          have h1 : inOrb Γ.elems act (act g y) y = true :=
            inOrb_iff.mpr ⟨Γ.inv g, Γ.inv_mem _ hg, by
              rw [← hmul _ (Γ.inv_mem _ hg) _ hg y (hrU hy), Γ.inv_mul _ hg, hone y (hrU hy)]⟩
          rw [inOrb_congr Γ act U hone hmul hxU hc y, hyq] at h1
          exact Bool.false_ne_true h1
      refine List.mem_filter.mpr ⟨?_, by simp [hgq]⟩
      rcases List.mem_cons.mp hgy with e | e
      · rw [e, hxx] at hgq; exact absurd hgq (by decide)
      · exact e
    rw [← burnside_aux n _ hlen hrnd hrU hrst]
    have hO : (Γ.elems.map fun g =>
        fixCount act g ((x :: t).filter (inOrb Γ.elems act x))).sum = Γ.elems.length := by
      unfold fixCount
      rw [sum_filter_comm (fun g y => act g y == y) _ Γ.elems]
      have hOpos : 0 < ((x :: t).filter (inOrb Γ.elems act x)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_cons_self, hxx⟩)
      have key : ∀ y ∈ (x :: t).filter (inOrb Γ.elems act x),
          ((x :: t).filter (inOrb Γ.elems act x)).length *
            (Γ.elems.filter fun g => act g y == y).length = Γ.elems.length := by
        intro y hy
        obtain ⟨hyxs, hyq⟩ := List.mem_filter.mp hy
        have := orbit_stabilizer Γ act U hone hmul hnd hU hst hyxs
        have hfe : (x :: t).filter (inOrb Γ.elems act y) = (x :: t).filter (inOrb Γ.elems act x) :=
          List.filter_congr (fun z _ => inOrb_congr Γ act U hone hmul hxU hyq z)
        rw [hfe] at this; unfold stab at this; exact this.symm
      have := mul_sum_const key
      exact Nat.eq_of_mul_eq_mul_left hOpos this
    rw [hO, Nat.mul_add, Nat.mul_one, Nat.add_comm]

end Laws
end Orbits

/-- **Burnside's lemma** (counting form): `|G| · #orbits = Σ_g |Fix g|`. -/
theorem burnside {G α : Type} [BEq α] [LawfulBEq α] {Γ : FinGroup G} (A : FinAction Γ α) :
    Γ.elems.length * orbitCount Γ.elems A.act A.xs =
      (Γ.elems.map fun g => fixCount A.act g A.xs).sum :=
  burnside_aux Γ A.act A.xs A.act_one A.act_mul _ _ (Nat.le_refl _) A.nodup
    (List.Subset.refl _) A.stable

/-- `orbitCount` counts orbits: the representatives lie in `xs`, are pairwise in
different orbits, and every point is in the orbit of a representative. -/
theorem orbitReps_spec {G α : Type} [BEq α] [LawfulBEq α] {Γ : FinGroup G} (A : FinAction Γ α) :
    orbitReps Γ.elems A.act A.xs ⊆ A.xs ∧
    (orbitReps Γ.elems A.act A.xs).Pairwise (fun r r' => inOrb Γ.elems A.act r r' = false) ∧
    ∀ y ∈ A.xs, ∃ r ∈ orbitReps Γ.elems A.act A.xs, inOrb Γ.elems A.act r y = true :=
  ⟨orbitReps_subset _ _ _ _ (Nat.le_refl _), orbitReps_pairwise _ _ _ _ (Nat.le_refl _),
    orbitReps_cover Γ A.act A.xs A.act_one A.act_mul _ _ (Nat.le_refl _) (List.Subset.refl _)⟩

/-! ## 3. Permutation groups of a finite list, and products -/

section Perm
variable {β : Type} [BEq β] [LawfulBEq β]

/-- A permutation of the duplicate-free list `B` is stored as its image list
`p` (`p[i]` is the image of `B[i]`); `app B p` is the map it represents. -/
def app (B p : List β) (b : β) : β := p.getD (B.idxOf b) b

/-- Composition `p ∘ q`. -/
def mulP (B p q : List β) : List β := B.map fun b => app B p (app B q b)

/-- Inverse permutation. -/
def invP (B p : List β) : List β := B.map fun c => B.getD (p.idxOf c) c

/-- All ways of inserting `a` into a list. -/
def insertAll (a : β) : List β → List (List β)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertAll a l).map (b :: ·)

/-- All arrangements of a list. -/
def perms : List β → List (List β)
  | [] => [[]]
  | a :: l => (perms l).flatMap (insertAll a)

/-- Remove repetitions. -/
def dedup {γ : Type} [BEq γ] : List γ → List γ
  | [] => []
  | a :: l => if l.contains a then dedup l else a :: dedup l

/-- `p` preserves and reflects the relation `r` on `B`. -/
def autB (r : β → β → Bool) (B p : List β) : Bool :=
  B.all fun a => B.all fun b => r (app B p a) (app B p b) == r a b

/-- The automorphisms of `(B, r)`, by brute force over all arrangements of `B`. -/
def autList (B : List β) (r : β → β → Bool) : List (List β) :=
  dedup ((perms B).filter (autB r B))

theorem mem_dedup {γ : Type} [BEq γ] [LawfulBEq γ] {x : γ} : ∀ {l : List γ}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: l => by
    unfold dedup
    split
    · next h =>
      rw [mem_dedup]
      have ha : a ∈ l := List.contains_iff_mem.mp h
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hx
    · rw [List.mem_cons, List.mem_cons, mem_dedup]

theorem nodup_dedup {γ : Type} [BEq γ] [LawfulBEq γ] : ∀ (l : List γ), (dedup l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · next h =>
      rw [List.nodup_cons, mem_dedup]
      exact ⟨fun ha => h (List.contains_iff_mem.mpr ha), nodup_dedup l⟩

theorem perm_of_mem_insertAll {a : β} : ∀ {l r : List β}, r ∈ insertAll a l → r.Perm (a :: l)
  | [], r, h => by simp [insertAll] at h; subst h; exact List.Perm.refl _
  | b :: l, r, h => by
    simp only [insertAll, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨r', hr', rfl⟩
    · exact List.Perm.refl _
    · exact ((perm_of_mem_insertAll hr').cons b).trans (List.Perm.swap a b l)

theorem mem_insertAll {a : β} : ∀ (q₁ q₂ : List β), q₁ ++ a :: q₂ ∈ insertAll a (q₁ ++ q₂)
  | [], [] => by simp [insertAll]
  | [], b :: q₂ => by simp [insertAll]
  | c :: q₁, q₂ => by
    simp only [List.cons_append, insertAll, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, mem_insertAll q₁ q₂, rfl⟩

theorem mem_perms {q : List β} : ∀ {B : List β}, q ∈ perms B ↔ q.Perm B
  | [] => by simp [perms]
  | a :: l => by
    simp only [perms, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, hq⟩
      exact (perm_of_mem_insertAll hq).trans ((mem_perms.mp hr).cons a)
    · intro hq
      obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem (hq.mem_iff.mpr List.mem_cons_self)
      have : (q₁ ++ q₂).Perm l := (List.perm_cons a).mp (List.perm_middle.symm.trans hq)
      exact ⟨q₁ ++ q₂, mem_perms.mpr this, mem_insertAll q₁ q₂⟩

theorem mem_autList {B : List β} {r : β → β → Bool} {p : List β} :
    p ∈ autList B r ↔ p.Perm B ∧ autB r B p = true := by
  simp [autList, mem_dedup, mem_perms]

theorem nodup_autList (B : List β) (r : β → β → Bool) : (autList B r).Nodup := nodup_dedup _

theorem autB_iff {r : β → β → Bool} {B p : List β} :
    autB r B p = true ↔ ∀ a ∈ B, ∀ b ∈ B, r (app B p a) (app B p b) = r a b := by
  simp [autB]

theorem getD_of_lt {l : List β} {i : Nat} {d : β} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

variable {B : List β} (hB : B.Nodup)
include hB

theorem app_map {f : β → β} {b : β} (hb : b ∈ B) : app B (B.map f) b = f b := by
  have hi : B.idxOf b < B.length := List.idxOf_lt_length_of_mem hb
  unfold app
  rw [getD_of_lt (by simpa using hi), List.getElem_map, List.getElem_idxOf]

theorem app_self {b : β} (hb : b ∈ B) : app B B b = b := by
  have := app_map hB (f := id) hb
  simpa using this

theorem app_mem {p : List β} (hp : p.Perm B) {b : β} (hb : b ∈ B) : app B p b ∈ B := by
  have hi : B.idxOf b < p.length := hp.length_eq ▸ List.idxOf_lt_length_of_mem hb
  unfold app
  rw [getD_of_lt hi]
  exact hp.mem_iff.mp (List.getElem_mem hi)

theorem app_eq {p : List β} (hp : p.Perm B) {i : Nat} (hi : i < B.length) :
    app B p B[i] = p[i]'(hp.length_eq ▸ hi) := by
  unfold app
  rw [List.Nodup.idxOf_getElem hB, getD_of_lt]

theorem app_inj {p : List β} (hp : p.Perm B) {a b : β} (ha : a ∈ B) (hb : b ∈ B)
    (h : app B p a = app B p b) : a = b := by
  have hpn : p.Nodup := hp.nodup_iff.mpr hB
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib] at h ⊢
  rw [app_eq hB hp hia, app_eq hB hp hib] at h
  have := hpn.eq_of_getElem_eq _ _ h
  simp only [this]

theorem app_invP_app {p : List β} (hp : p.Perm B) {b : β} (hb : b ∈ B) :
    app B (invP B p) (app B p b) = b := by
  have hpn : p.Nodup := hp.nodup_iff.mpr hB
  unfold invP
  rw [app_map hB (app_mem hB hp hb)]
  have hia := List.idxOf_lt_length_of_mem hb
  conv => lhs; rw [← List.getElem_idxOf hia]
  rw [app_eq hB hp hia, List.Nodup.idxOf_getElem hpn, getD_of_lt hia, List.getElem_idxOf]

theorem invP_app {p : List β} (hp : p.Perm B) {c : β} (hc : c ∈ B) :
    app B (invP B p) c ∈ B ∧ app B p (app B (invP B p) c) = c := by
  have hcp : c ∈ p := hp.mem_iff.mpr hc
  have hj : p.idxOf c < B.length := hp.length_eq ▸ List.idxOf_lt_length_of_mem hcp
  unfold invP
  rw [app_map hB hc, getD_of_lt hj]
  refine ⟨List.getElem_mem hj, ?_⟩
  rw [app_eq hB hp hj, List.getElem_idxOf]

/-- An image list is determined by the map it represents. -/
theorem ext_app {p q : List β} (hp : p.length = B.length) (hq : q.length = B.length)
    (h : ∀ b ∈ B, app B p b = app B q b) : p = q := by
  apply List.ext_getElem (hp.trans hq.symm)
  intro i hi₁ hi₂
  have hi : i < B.length := hp ▸ hi₁
  have := h B[i] (List.getElem_mem hi)
  unfold app at this
  rw [List.Nodup.idxOf_getElem hB, getD_of_lt hi₁, getD_of_lt hi₂] at this
  exact this

theorem map_perm {f : β → β} (hf : ∀ b ∈ B, f b ∈ B)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b) : (B.map f).Perm B := by
  have hnd := nodup_map_on hB hinj
  have hsub : B.map f ⊆ B := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact hf b hb
  refine (List.perm_ext_iff_of_nodup hnd hB).mpr fun a => ⟨fun h => hsub h, fun h => ?_⟩
  exact subset_of_length_le hnd hsub (by simp) h

theorem app_mulP {p q : List β} {b : β} (hb : b ∈ B) :
    app B (mulP B p q) b = app B p (app B q b) := app_map hB hb

theorem mulP_perm {p q : List β} (hp : p.Perm B) (hq : q.Perm B) : (mulP B p q).Perm B :=
  map_perm hB (fun _ hb => app_mem hB hp (app_mem hB hq hb))
    (fun _ ha _ hb h => app_inj hB hq ha hb (app_inj hB hp (app_mem hB hq ha) (app_mem hB hq hb) h))

theorem invP_perm {p : List β} (hp : p.Perm B) : (invP B p).Perm B := by
  have key := fun c (hc : c ∈ B) => invP_app hB hp hc
  have e : invP B p = B.map (app B (invP B p)) := by
    apply ext_app hB (by simp [invP]) (by simp)
    intro b hb; rw [app_map hB hb]
  rw [e]
  refine map_perm hB (fun c hc => (key c hc).1) (fun a ha b hb h => ?_)
  rw [← (key a ha).2, ← (key b hb).2, h]

/-- The automorphism group of `(B, r)` as a `FinGroup`. -/
def autGroup (r : β → β → Bool) : FinGroup (List β) where
  elems := autList B r
  mul := mulP B
  one := B
  inv := invP B
  nodup := nodup_autList B r
  one_mem := mem_autList.mpr ⟨List.Perm.refl _, autB_iff.mpr fun a ha b hb => by
    rw [app_self hB ha, app_self hB hb]⟩
  mul_mem := fun p hp q hq => by
    obtain ⟨hp, hrp⟩ := mem_autList.mp hp
    obtain ⟨hq, hrq⟩ := mem_autList.mp hq
    refine mem_autList.mpr ⟨mulP_perm hB hp hq, autB_iff.mpr fun a ha b hb => ?_⟩
    rw [app_mulP hB ha, app_mulP hB hb,
      autB_iff.mp hrp _ (app_mem hB hq ha) _ (app_mem hB hq hb), autB_iff.mp hrq _ ha _ hb]
  inv_mem := fun p hp => by
    obtain ⟨hp, hrp⟩ := mem_autList.mp hp
    refine mem_autList.mpr ⟨invP_perm hB hp, autB_iff.mpr fun a ha b hb => ?_⟩
    have := autB_iff.mp hrp _ (invP_app hB hp ha).1 _ (invP_app hB hp hb).1
    rw [(invP_app hB hp ha).2, (invP_app hB hp hb).2] at this
    exact this.symm
  mul_assoc := fun p hp q hq s hs => by
    have hq := (mem_autList.mp hq).1
    have hs := (mem_autList.mp hs).1
    apply ext_app hB (by simp [mulP]) (by simp [mulP])
    intro b hb
    rw [app_mulP hB hb, app_mulP hB hb, app_mulP hB (app_mem hB hs hb), app_mulP hB hb]
  one_mul := fun p hp => by
    have hp := (mem_autList.mp hp).1
    apply ext_app hB (by simp [mulP]) hp.length_eq
    intro b hb
    rw [app_mulP hB hb, app_self hB (app_mem hB hp hb)]
  inv_mul := fun p hp => by
    have hp := (mem_autList.mp hp).1
    apply ext_app hB (by simp [mulP]) rfl
    intro b hb
    rw [app_mulP hB hb, app_invP_app hB hp hb, app_self hB hb]
  mul_inv := fun p hp => by
    have hp := (mem_autList.mp hp).1
    apply ext_app hB (by simp [mulP]) rfl
    intro b hb
    rw [app_mulP hB hb, (invP_app hB hp hb).2, app_self hB hb]

theorem mem_autGroup {r : β → β → Bool} {p : List β} :
    p ∈ (autGroup hB r).elems ↔ p.Perm B ∧ ∀ a ∈ B, ∀ b ∈ B, r (app B p a) (app B p b) = r a b :=
  mem_autList.trans (and_congr Iff.rfl autB_iff)

end Perm

section Prod
variable {G H : Type}

/-- All pairs. -/
def pairList (l₁ : List G) (l₂ : List H) : List (G × H) := l₁.flatMap fun a => l₂.map fun b => (a, b)

theorem mem_pairList {l₁ : List G} {l₂ : List H} {x : G × H} :
    x ∈ pairList l₁ l₂ ↔ x.1 ∈ l₁ ∧ x.2 ∈ l₂ := by
  obtain ⟨a, b⟩ := x
  simp [pairList]

theorem nodup_pairList {l₂ : List H} (h₂ : l₂.Nodup) : ∀ {l₁ : List G}, l₁.Nodup →
    (pairList l₁ l₂).Nodup
  | [], _ => List.nodup_nil
  | a :: l₁, h₁ => by
    rw [List.nodup_cons] at h₁
    have e : pairList (a :: l₁) l₂ = l₂.map (fun b => (a, b)) ++ pairList l₁ l₂ := by
      simp [pairList]
    rw [e, List.nodup_append]
    refine ⟨nodup_map_on h₂ (fun _ _ _ _ h => (Prod.mk.inj h).2), nodup_pairList h₂ h₁.2, ?_⟩
    intro x hx y hy hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    subst hxy
    exact h₁.1 (mem_pairList.mp hy).1

/-- The direct product of two finite groups. -/
def FinGroup.prod (Γ : FinGroup G) (Δ : FinGroup H) : FinGroup (G × H) where
  elems := pairList Γ.elems Δ.elems
  mul := fun x y => (Γ.mul x.1 y.1, Δ.mul x.2 y.2)
  one := (Γ.one, Δ.one)
  inv := fun x => (Γ.inv x.1, Δ.inv x.2)
  nodup := nodup_pairList Δ.nodup Γ.nodup
  one_mem := mem_pairList.mpr ⟨Γ.one_mem, Δ.one_mem⟩
  mul_mem := fun x hx y hy => by
    rw [mem_pairList] at hx hy ⊢
    exact ⟨Γ.mul_mem _ hx.1 _ hy.1, Δ.mul_mem _ hx.2 _ hy.2⟩
  inv_mem := fun x hx => by
    rw [mem_pairList] at hx ⊢
    exact ⟨Γ.inv_mem _ hx.1, Δ.inv_mem _ hx.2⟩
  mul_assoc := fun x hx y hy z hz => by
    rw [mem_pairList] at hx hy hz
    simp only [Γ.mul_assoc _ hx.1 _ hy.1 _ hz.1, Δ.mul_assoc _ hx.2 _ hy.2 _ hz.2]
  one_mul := fun x hx => by
    rw [mem_pairList] at hx
    simp only [Γ.one_mul _ hx.1, Δ.one_mul _ hx.2]
  inv_mul := fun x hx => by
    rw [mem_pairList] at hx
    simp only [Γ.inv_mul _ hx.1, Δ.inv_mul _ hx.2]
  mul_inv := fun x hx => by
    rw [mem_pairList] at hx
    simp only [Γ.mul_inv _ hx.1, Δ.mul_inv _ hx.2]

theorem FinGroup.length_prod (Γ : FinGroup G) (Δ : FinGroup H) :
    (Γ.prod Δ).elems.length = Γ.elems.length * Δ.elems.length := by
  show (pairList Γ.elems Δ.elems).length = _
  unfold pairList
  induction Γ.elems with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

end Prod

/-! ## 4. Actions on a finite poset and on its order ideals -/

section Subsets
variable {β : Type} [BEq β] [LawfulBEq β]

/-- All sublists (= subsets, listed in the order of `P`). -/
def subs : List β → List (List β)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem mem_subs : ∀ {P A : List β}, A ∈ subs P ↔ A.Sublist P
  | [], A => by simp [subs]
  | a :: l, A => by
    simp only [subs, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨A', h, rfl⟩)
      · exact (mem_subs.mp h).cons a
      · exact (mem_subs.mp h).cons_cons a
    · intro h
      cases h with
      | cons _ h => exact Or.inl (mem_subs.mpr h)
      | cons_cons _ h => exact Or.inr ⟨_, mem_subs.mpr h, rfl⟩

theorem nodup_subs : ∀ {P : List β}, P.Nodup → (subs P).Nodup
  | [], _ => by simp [subs]
  | a :: l, h => by
    rw [List.nodup_cons] at h
    simp only [subs]
    rw [List.nodup_append]
    refine ⟨nodup_subs h.2, nodup_map_on (nodup_subs h.2) (fun _ _ _ _ e => (List.cons.inj e).2),
      ?_⟩
    intro A hA B hB hAB
    obtain ⟨B', _, rfl⟩ := List.mem_map.mp hB
    subst hAB
    exact h.1 ((mem_subs.mp hA).subset List.mem_cons_self)

/-- A sublist of a duplicate-free list is recovered from its members. -/
theorem filter_mem_of_sublist {A P : List β} (h : A.Sublist P) (hP : P.Nodup) :
    P.filter (fun x => A.contains x) = A := by
  induction h with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hP
    have ha : ¬ (l₁.contains a = true) := fun e => hP.1 (h.subset (List.contains_iff_mem.mp e))
    rw [List.filter_cons]; simp only [ha]; exact ih hP.2
  | @cons_cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hP
    have : (a :: l₁).contains a = true := by simp
    rw [List.filter_cons]; simp only [this, ite_true]
    conv => rhs; rw [← ih hP.2]
    congr 1
    apply List.filter_congr
    intro x hx
    have hxa : x ≠ a := fun e => hP.1 (e ▸ hx)
    simp [hxa]

theorem eq_of_mem_iff {A A' P : List β} (h : A.Sublist P) (h' : A'.Sublist P) (hP : P.Nodup)
    (he : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := by
  rw [← filter_mem_of_sublist h hP, ← filter_mem_of_sublist h' hP]
  apply List.filter_congr
  intro x _
  simp [he x]

/-- Order ideals (down-sets) of `(P, le)`: `y ≤ x ∈ A` with `y ∈ P` forces `y ∈ A`. -/
def IsIdeal (P : List β) (le : β → β → Bool) (A : List β) : Prop :=
  ∀ x ∈ A, ∀ y ∈ P, le y x = true → y ∈ A

def isIdeal (P : List β) (le : β → β → Bool) (A : List β) : Bool :=
  A.all fun x => P.all fun y => !le y x || A.contains y

theorem isIdeal_iff {P A : List β} {le : β → β → Bool} :
    isIdeal P le A = true ↔ IsIdeal P le A := by
  simp only [isIdeal, IsIdeal, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem]
  constructor
  · intro h x hx y hy hle
    rcases h x hx y hy with h | h
    · rw [hle] at h; exact absurd h (by decide)
    · exact h
  · intro h x hx y hy
    cases hle : le y x
    · exact Or.inl rfl
    · exact Or.inr (h x hx y hy hle)

/-- The order ideals of `(P, le)`, each listed as a sublist of `P`. -/
def ideals (P : List β) (le : β → β → Bool) : List (List β) := (subs P).filter (isIdeal P le)

theorem mem_ideals {P A : List β} {le : β → β → Bool} :
    A ∈ ideals P le ↔ A.Sublist P ∧ IsIdeal P le A := by
  simp [ideals, mem_subs, isIdeal_iff]

theorem nodup_ideals {P : List β} (hP : P.Nodup) (le : β → β → Bool) : (ideals P le).Nodup :=
  List.Pairwise.filter _ (nodup_subs hP)

end Subsets

/-- A finite group acting on a finite set `P` by automorphisms of a relation `le`. -/
structure PosetAction {G : Type} (Γ : FinGroup G) (β : Type) where
  P : List β
  le : β → β → Bool
  act : G → β → β
  nodup : P.Nodup
  maps : ∀ g ∈ Γ.elems, ∀ x ∈ P, act g x ∈ P
  act_one : ∀ x ∈ P, act Γ.one x = x
  act_mul : ∀ g ∈ Γ.elems, ∀ h ∈ Γ.elems, ∀ x ∈ P, act (Γ.mul g h) x = act g (act h x)
  le_act : ∀ g ∈ Γ.elems, ∀ x ∈ P, ∀ y ∈ P, le (act g x) (act g y) = le x y

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

theorem inv_act {g : G} (hg : g ∈ Γ.elems) {x : β} (hx : x ∈ X.P) :
    X.act (Γ.inv g) (X.act g x) = x := by
  rw [← X.act_mul _ (Γ.inv_mem _ hg) _ hg x hx, Γ.inv_mul _ hg, X.act_one x hx]

theorem act_inv {g : G} (hg : g ∈ Γ.elems) {x : β} (hx : x ∈ X.P) :
    X.act g (X.act (Γ.inv g) x) = x := by
  rw [← X.act_mul _ hg _ (Γ.inv_mem _ hg) x hx, Γ.mul_inv _ hg, X.act_one x hx]

theorem act_inj {g : G} (hg : g ∈ Γ.elems) {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P)
    (h : X.act g x = X.act g y) : x = y := by
  rw [← X.inv_act hg hx, ← X.inv_act hg hy, h]

/-- The induced action on subsets: `g·A = {g a : a ∈ A}`, listed as a sublist of `P`. -/
def actSet (g : G) (A : List β) : List β := X.P.filter fun x => A.any fun a => X.act g a == x

theorem mem_actSet {g : G} {A : List β} {x : β} :
    x ∈ X.actSet g A ↔ x ∈ X.P ∧ ∃ a ∈ A, X.act g a = x := by
  simp [actSet]

theorem actSet_sublist (g : G) (A : List β) : (X.actSet g A).Sublist X.P := List.filter_sublist

/-- **(a)** The action maps order ideals to order ideals ... -/
theorem actSet_isIdeal {g : G} (hg : g ∈ Γ.elems) {A : List β} (hA : A ⊆ X.P)
    (hI : IsIdeal X.P X.le A) : IsIdeal X.P X.le (X.actSet g A) := by
  intro x hx y hy hle
  obtain ⟨_, a, ha, rfl⟩ := X.mem_actSet.mp hx
  have hi := Γ.inv_mem _ hg
  have hy' : X.act (Γ.inv g) y ∈ X.P := X.maps _ hi y hy
  have : X.le (X.act (Γ.inv g) y) a = true := by
    rw [← X.le_act g hg _ hy' a (hA ha), X.act_inv hg hy]; exact hle
  exact X.mem_actSet.mpr ⟨hy, _, hI a ha _ hy' this, X.act_inv hg hy⟩

/-- **(a)** ... and preserves their size. -/
theorem length_actSet {g : G} (hg : g ∈ Γ.elems) {A : List β} (hA : A.Sublist X.P) :
    (X.actSet g A).length = A.length := by
  have hAn : A.Nodup := hA.nodup X.nodup
  have hsn : (X.actSet g A).Nodup := (X.actSet_sublist g A).nodup X.nodup
  have hinj : ∀ a ∈ A, ∀ b ∈ A, X.act g a = X.act g b → a = b :=
    fun a ha b hb => X.act_inj hg (hA.subset ha) (hA.subset hb)
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := X.act (Γ.inv g)) hsn ?_ ?_
    · intro x hx
      obtain ⟨_, a, ha, rfl⟩ := X.mem_actSet.mp hx
      rw [X.inv_act hg (hA.subset ha)]; exact ha
    · intro x hx y hy e
      exact X.act_inj (Γ.inv_mem _ hg) (X.mem_actSet.mp hx).1 (X.mem_actSet.mp hy).1 e
  · refine length_le_of_injOn (f := X.act g) hAn ?_ hinj
    intro a ha
    exact X.mem_actSet.mpr ⟨X.maps g hg a (hA.subset ha), a, ha, rfl⟩

/-- A cheaper test for `g·A = A` (used to evaluate `|Fix g|` on the examples). -/
def stableB (g : G) (A : List β) : Bool := A.all fun a => A.contains (X.act g a)

theorem actSet_eq_iff_stableB {g : G} (hg : g ∈ Γ.elems) {A : List β} (hA : A.Sublist X.P) :
    X.actSet g A = A ↔ X.stableB g A = true := by
  have hsub : X.actSet g A ⊆ A ↔ X.stableB g A = true := by
    simp only [stableB, List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro h a ha; exact h (X.mem_actSet.mpr ⟨X.maps g hg a (hA.subset ha), a, ha, rfl⟩)
    · intro h x hx
      obtain ⟨_, a, ha, rfl⟩ := X.mem_actSet.mp hx
      exact h a ha
  rw [← hsub]
  constructor
  · intro h; rw [h]; exact List.Subset.refl _
  · intro h
    have hn : (X.actSet g A).Nodup := (X.actSet_sublist g A).nodup X.nodup
    have h2 := subset_of_length_le hn h (by rw [X.length_actSet hg hA]; exact Nat.le_refl _)
    exact eq_of_mem_iff (X.actSet_sublist g A) hA X.nodup fun x => ⟨fun hx => h hx, fun hx => h2 hx⟩

/-- The action of `G` on the order ideals of `P`, as a `FinAction`. -/
def idealAction : FinAction Γ (List β) where
  xs := ideals X.P X.le
  act := X.actSet
  nodup := nodup_ideals X.nodup X.le
  stable := fun g hg A hA => by
    obtain ⟨hs, hI⟩ := mem_ideals.mp hA
    exact mem_ideals.mpr ⟨X.actSet_sublist g A, X.actSet_isIdeal hg hs.subset hI⟩
  act_one := fun A hA => by
    have hs := (mem_ideals.mp hA).1
    refine eq_of_mem_iff (X.actSet_sublist _ A) hs X.nodup fun x => ?_
    rw [X.mem_actSet]
    constructor
    · rintro ⟨hx, a, ha, rfl⟩; rw [X.act_one a (hs.subset ha)]; exact ha
    · intro hx; exact ⟨hs.subset hx, x, hx, X.act_one x (hs.subset hx)⟩
  act_mul := fun g hg h hh A hA => by
    have hs := (mem_ideals.mp hA).1
    refine eq_of_mem_iff (X.actSet_sublist _ A) (X.actSet_sublist _ _) X.nodup fun x => ?_
    simp only [X.mem_actSet]
    constructor
    · rintro ⟨hx, a, ha, rfl⟩
      refine ⟨hx, X.act h a, ⟨X.maps h hh a (hs.subset ha), a, ha, rfl⟩, ?_⟩
      rw [X.act_mul g hg h hh a (hs.subset ha)]
    · rintro ⟨hx, _, ⟨_, a, ha, rfl⟩, rfl⟩
      exact ⟨hx, a, ha, X.act_mul g hg h hh a (hs.subset ha)⟩

/-- **(c)** Burnside's lemma for the action on order ideals:
`|G| · #(orbits on J(P)) = Σ_g #(ideals fixed by g)`. -/
theorem burnside_ideals :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => fixCount X.actSet g (ideals X.P X.le)).sum :=
  burnside X.idealAction

/-- `|Fix g|` on `J(P)` via the cheaper test `stableB`. -/
theorem fixCount_ideals {g : G} (hg : g ∈ Γ.elems) :
    fixCount X.actSet g (ideals X.P X.le) = ((ideals X.P X.le).filter (X.stableB g)).length := by
  unfold fixCount
  congr 1
  apply List.filter_congr
  intro A hA
  have hs := (mem_ideals.mp hA).1
  rw [Bool.eq_iff_iff, beq_iff_eq, X.actSet_eq_iff_stableB hg hs]

/-- **(c)** Burnside on `J(P)`, with `|Fix g|` computed by `stableB`. -/
theorem burnside_ideals_stableB :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => ((ideals X.P X.le).filter (X.stableB g)).length).sum := by
  rw [X.burnside_ideals]; exact sum_map_congr fun g hg => X.fixCount_ideals hg

/-! ### (b) Fixed ideals and the orbit quotient of a single element -/

/-- `iter g k = g^k` on points. -/
def iter (g : G) : Nat → β → β
  | 0, x => x
  | k + 1, x => X.act g (iter g k x)

/-- `y` is in the `⟨g⟩`-orbit of `x`. -/
def OrbRel (g : G) (x y : β) : Prop := ∃ k, X.iter g k x = y

/-- The order of the quotient `P/⟨g⟩`: the orbit of `x` is below the orbit of `y`. -/
def QLe (g : G) (x y : β) : Prop := ∃ k l, X.le (X.iter g k x) (X.iter g l y) = true

variable {X} {g : G} (hg : g ∈ Γ.elems)
include hg

theorem iter_mem : ∀ (k : Nat) {x : β}, x ∈ X.P → X.iter g k x ∈ X.P
  | 0, _, hx => hx
  | k + 1, _, hx => X.maps g hg _ (iter_mem k hx)

omit hg in
theorem iter_add (m : Nat) : ∀ (n : Nat) (x : β), X.iter g (m + n) x = X.iter g m (X.iter g n x)
  | 0, _ => rfl
  | n + 1, x => by
    show X.act g (X.iter g (m + n) x) = X.iter g m (X.act g (X.iter g n x))
    rw [iter_add m n x]
    clear iter_add
    induction m with
    | zero => rfl
    | succ m ih => show X.act g (X.act g (X.iter g m (X.iter g n x))) = X.act g (X.iter g m _); rw [ih]

theorem le_iter (k : Nat) {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P) :
    X.le (X.iter g k x) (X.iter g k y) = X.le x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show X.le (X.act g _) (X.act g _) = _
    rw [X.le_act g hg _ (iter_mem hg k hx) _ (iter_mem hg k hy), ih]

theorem iter_inj (k : Nat) {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P)
    (h : X.iter g k x = X.iter g k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (X.act_inj hg (iter_mem hg k hx) (iter_mem hg k hy) h)

/-- Every point has finite `⟨g⟩`-orbit: `g^n x = x` for some `n ≥ 1` (pigeonhole). -/
theorem exists_period {x : β} (hx : x ∈ X.P) : ∃ n, 0 < n ∧ X.iter g n x = x := by
  refine Classical.byContradiction fun hno => ?_
  have hinj : ∀ a ∈ List.range (X.P.length + 1), ∀ b ∈ List.range (X.P.length + 1),
      X.iter g a x = X.iter g b x → a = b := by
    intro a _ b _ e
    refine Classical.byContradiction fun hab => ?_
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have e' : X.iter g a x = X.iter g a (X.iter g (b - a) x) := by
        rw [e, ← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
      exact hno ⟨b - a, by omega, (iter_inj hg a hx (iter_mem hg _ hx) e').symm⟩
    · have e' : X.iter g b x = X.iter g b (X.iter g (a - b) x) := by
        rw [← e, ← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt h)]
      exact hno ⟨a - b, by omega, (iter_inj hg b hx (iter_mem hg _ hx) e').symm⟩
  have := length_le_of_injOn (l₂ := X.P) List.nodup_range
    (fun a _ => iter_mem hg a hx) hinj
  simp at this; omega

theorem iter_mul_period {n : Nat} {x : β} (hn : X.iter g n x = x) :
    ∀ m, X.iter g (n * m) x = x
  | 0 => rfl
  | m + 1 => by rw [Nat.mul_succ, Nat.add_comm, iter_add, iter_mul_period hn m, hn]

/-- Moving inside an orbit: from `g^b y` one reaches any `g^c y` by a power of `g`. -/
theorem shift {y : β} (hy : y ∈ X.P) (b c : Nat) :
    ∃ m, X.iter g m (X.iter g b y) = X.iter g c y := by
  obtain ⟨n, hn, hper⟩ := exists_period hg hy
  refine ⟨c + (n - 1) * b, ?_⟩
  rw [← iter_add]
  have : c + (n - 1) * b + b = c + n * b := by
    have : n = (n - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  rw [this, iter_add, iter_mul_period hg hper]

/-- **(b)** `A` is fixed by `g` iff it is `g`-saturated. -/
theorem actSet_eq_iff {A : List β} (hA : A.Sublist X.P) :
    X.actSet g A = A ↔ ∀ x ∈ X.P, (x ∈ A ↔ X.act g x ∈ A) := by
  constructor
  · intro h x hx
    constructor
    · intro ha
      rw [← h]; exact X.mem_actSet.mpr ⟨X.maps g hg x hx, x, ha, rfl⟩
    · intro ha
      rw [← h] at ha
      obtain ⟨_, a, ha', e⟩ := X.mem_actSet.mp ha
      rw [← X.act_inj hg (hA.subset ha') hx e]; exact ha'
  · intro h
    refine eq_of_mem_iff (X.actSet_sublist g A) hA X.nodup fun x => ?_
    rw [X.mem_actSet]
    constructor
    · rintro ⟨_, a, ha, rfl⟩; exact (h a (hA.subset ha)).mp ha
    · intro hx
      have hxP := hA.subset hx
      have hi := X.maps _ (Γ.inv_mem _ hg) x hxP
      refine ⟨hxP, X.act (Γ.inv g) x, (h _ hi).mpr ?_, X.act_inv hg hxP⟩
      rw [X.act_inv hg hxP]; exact hx

/-- **(b)** `g`-saturated = union of `⟨g⟩`-orbits. -/
theorem saturated_iff_orbits {A : List β} :
    (∀ x ∈ X.P, (x ∈ A ↔ X.act g x ∈ A)) ↔
      ∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A) := by
  constructor
  · rintro h x hx _ ⟨k, rfl⟩
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact ih.trans (h _ (iter_mem hg k hx))
  · intro h x hx
    exact h x hx _ ⟨1, rfl⟩

/-- **(b)** A union of `⟨g⟩`-orbits is an order ideal of `P` iff it is down-closed for
the quotient order of `P/⟨g⟩`. -/
theorem isIdeal_iff_quotient {A : List β} (hA : A ⊆ X.P)
    (hsat : ∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) :
    IsIdeal X.P X.le A ↔ ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A := by
  constructor
  · rintro hI x hx y hy ⟨k, l, hle⟩
    have h1 : X.iter g l y ∈ A := (hsat y (hA hy) _ ⟨l, rfl⟩).mp hy
    have h2 := hI _ h1 _ (iter_mem hg k hx) hle
    exact (hsat x hx _ ⟨k, rfl⟩).mpr h2
  · intro h x hx y hy hle
    exact h y hy x hx ⟨0, 0, hle⟩

/-- **(b)** The ideals fixed by `g` are exactly the unions of `⟨g⟩`-orbits that are
down-closed for the quotient order, i.e. the ideals of `P/⟨g⟩`. -/
theorem fixed_ideal_iff {A : List β} (hA : A.Sublist X.P) :
    (X.actSet g A = A ∧ IsIdeal X.P X.le A) ↔
      ((∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
        ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A) := by
  rw [actSet_eq_iff hg hA, saturated_iff_orbits hg]
  constructor
  · rintro ⟨hs, hI⟩; exact ⟨hs, (isIdeal_iff_quotient hg hA.subset hs).mp hI⟩
  · rintro ⟨hs, hq⟩; exact ⟨hs, (isIdeal_iff_quotient hg hA.subset hs).mpr hq⟩

/-! The quotient relation is an order on orbits (the paper's "Es un orden"),
assuming `le` is a partial order on `P`. -/

variable (hrefl : ∀ x ∈ X.P, X.le x x = true)
  (htrans : ∀ x ∈ X.P, ∀ y ∈ X.P, ∀ z ∈ X.P, X.le x y = true → X.le y z = true → X.le x z = true)
  (hanti : ∀ x ∈ X.P, ∀ y ∈ X.P, X.le x y = true → X.le y x = true → x = y)

omit hg in
include hrefl in
theorem qle_refl {x : β} (hx : x ∈ X.P) : X.QLe g x x := ⟨0, 0, hrefl x hx⟩

include htrans in
theorem qle_trans {x y z : β} (hx : x ∈ X.P) (hy : y ∈ X.P) (hz : z ∈ X.P)
    (h₁ : X.QLe g x y) (h₂ : X.QLe g y z) : X.QLe g x z := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  obtain ⟨m, hm⟩ := shift hg hy b c
  refine ⟨m + a, d, htrans _ (iter_mem hg _ hx) _ (iter_mem hg c hy) _ (iter_mem hg d hz) ?_ hcd⟩
  rw [iter_add, ← hm, le_iter hg m (iter_mem hg a hx) (iter_mem hg b hy)]
  exact hab

include hrefl htrans hanti in
/-- Antisymmetry: orbits below each other coincide. -/
theorem qle_antisymm {x y : β} (hx : x ∈ X.P) (hy : y ∈ X.P)
    (h₁ : X.QLe g x y) (h₂ : X.QLe g y x) : X.OrbRel g x y := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  -- bring the second inequality to start at `g^b y`
  obtain ⟨m, hm⟩ := shift hg hy c b
  have hcd' : X.le (X.iter g b y) (X.iter g (m + d) x) = true := by
    rw [← hm, iter_add, le_iter hg m (iter_mem hg c hy) (iter_mem hg d hx)]; exact hcd
  -- `p = g^a x ≤ g^b y ≤ g^j p`
  have hp : X.iter g a x ∈ X.P := iter_mem hg a hx
  obtain ⟨j, hj⟩ := shift hg hx a (m + d)
  have hpj : X.le (X.iter g a x) (X.iter g j (X.iter g a x)) = true := by
    rw [hj]; exact htrans _ hp _ (iter_mem hg b hy) _ (iter_mem hg _ hx) hab hcd'
  -- `g^j p ≤ g^(kj) p` for all `k ≥ 1`
  have chain : ∀ k, X.le (X.iter g j (X.iter g a x)) (X.iter g (j * (k + 1)) (X.iter g a x)) = true := by
    intro k
    induction k with
    | zero => rw [Nat.mul_one]; exact hrefl _ (iter_mem hg j hp)
    | succ k ih =>
      have step : X.le (X.iter g (j * (k + 1)) (X.iter g a x))
          (X.iter g (j * (k + 1 + 1)) (X.iter g a x)) = true := by
        have e1 : X.iter g (j * (k + 1 + 1)) (X.iter g a x) =
            X.iter g (j * (k + 1)) (X.iter g j (X.iter g a x)) := by
          rw [Nat.mul_succ j (k + 1), iter_add]
        rw [e1, le_iter hg _ hp (iter_mem hg j hp)]
        exact hpj
      exact htrans _ (iter_mem hg j hp) _ (iter_mem hg _ hp) _ (iter_mem hg _ hp) ih step
  obtain ⟨n, hn, hper⟩ := exists_period hg hp
  have hback := chain (n - 1)
  rw [show n - 1 + 1 = n by omega, Nat.mul_comm, iter_mul_period hg hper] at hback
  have hfix : X.iter g j (X.iter g a x) = X.iter g a x :=
    hanti _ (iter_mem hg j hp) _ hp hback hpj
  -- now `p ≤ g^b y ≤ p`, so `g^b y = g^a x`
  have hyb : X.le (X.iter g b y) (X.iter g a x) = true := by
    rw [← hfix, hj]; exact hcd'
  have heq : X.iter g a x = X.iter g b y := hanti _ hp _ (iter_mem hg b hy) hab hyb
  obtain ⟨k, hk⟩ := shift hg hy b 0
  exact ⟨k + a, by rw [iter_add, heq, hk]; rfl⟩

end PosetAction

/-! ## 4'. The quotient poset `P/⟨g⟩` and `|Fix g| = |J(P/⟨g⟩)|` (new in this file)

`P/⟨g⟩` is built as in the paper: its elements are the `⟨g⟩`-orbits of `P`, each
listed as the sublist `{y ∈ P : ∃ k, g^k x = y}` of `P` (`orbit`; `OrbRel` is an
equivalence on `P`, `orbRel_symm`, `orbRel_trans`), without repetitions
(`quot`), ordered by `O ≤ O' :⟺ ∃ p ∈ O, p' ∈ O', p ≤ p'` (`quotLe`); its
ideals are `ideals (X.quot g) (quotLe X.le)`. The bijection `Fix(g) ≅ J(P/⟨g⟩)`
is `toQuot` (a fixed ideal ↦ the orbits it contains) with inverse `ofQuot`
(a set of orbits ↦ their union). -/

section Complement
variable {β : Type} [BEq β] [LawfulBEq β]

/-- The complement `R ∖ A`, listed as a sublist of `R`. -/
def compl (R A : List β) : List β := R.filter fun x => !A.contains x

theorem mem_compl {R A : List β} {x : β} : x ∈ compl R A ↔ x ∈ R ∧ x ∉ A := by
  simp [compl]

/-- The complement of an ideal is an ideal of the opposite relation. -/
theorem compl_mem_ideals {R A : List β} {r : β → β → Bool} (hA : A ∈ ideals R r) :
    compl R A ∈ ideals R (fun a b => r b a) := by
  have hI := (mem_ideals.mp hA).2
  refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
  intro x hx y hy hle
  obtain ⟨hxR, hxA⟩ := mem_compl.mp hx
  exact mem_compl.mpr ⟨hy, fun hyA => hxA (hI y hyA x hxR hle)⟩

theorem compl_compl {R A : List β} (hR : R.Nodup) (hA : A.Sublist R) :
    compl R (compl R A) = A := by
  refine eq_of_mem_iff List.filter_sublist hA hR fun x => ?_
  rw [mem_compl, mem_compl]
  constructor
  · rintro ⟨hx, h⟩; exact Classical.byContradiction fun hn => h ⟨hx, hn⟩
  · intro hx; exact ⟨hA.subset hx, fun h => h.2 hx⟩

/-- `|J(R^op)| = |J(R)|`, via `A ↦ R ∖ A`. -/
theorem length_ideals_flip {R : List β} (hR : R.Nodup) (r : β → β → Bool) :
    (ideals R (fun a b => r b a)).length = (ideals R r).length := by
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := compl R) (nodup_ideals hR _)
      (fun A hA => compl_mem_ideals (r := fun a b => r b a) hA) fun A hA B hB e => ?_
    rw [← compl_compl hR (mem_ideals.mp hA).1, ← compl_compl hR (mem_ideals.mp hB).1, e]
  · refine length_le_of_injOn (f := compl R) (nodup_ideals hR _)
      (fun A hA => compl_mem_ideals hA) fun A hA B hB e => ?_
    rw [← compl_compl hR (mem_ideals.mp hA).1, ← compl_compl hR (mem_ideals.mp hB).1, e]

end Complement

/-- The order of a quotient: `O ≤ O'` iff some `p ∈ O` is `≤` some `p' ∈ O'`. -/
def quotLe {β : Type} (le : β → β → Bool) (O O' : List β) : Bool :=
  O.any fun p => O'.any fun p' => le p p'

theorem quotLe_iff {β : Type} {le : β → β → Bool} {O O' : List β} :
    quotLe le O O' = true ↔ ∃ p ∈ O, ∃ p' ∈ O', le p p' = true := by
  simp [quotLe]

/-- The quotient order of the opposite relation is the opposite of the quotient order. -/
theorem quotLe_flip {β : Type} (le : β → β → Bool) (O O' : List β) :
    quotLe (fun a b => le b a) O O' = quotLe le O' O := by
  apply Bool.eq_iff_iff.mpr
  rw [quotLe_iff, quotLe_iff]
  constructor <;> rintro ⟨p, hp, q, hq, h⟩ <;> exact ⟨q, hq, p, hp, h⟩

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

open Classical in
/-- The `⟨g⟩`-orbit of `x`: `{y ∈ P : ∃ k, g^k x = y}`, listed as a sublist of `P`. -/
noncomputable def orbit (g : G) (x : β) : List β := X.P.filter fun y => decide (X.OrbRel g x y)

/-- `P/⟨g⟩`: the set of `⟨g⟩`-orbits of `P`, without repetitions. -/
noncomputable def quot (g : G) : List (List β) := dedup (X.P.map (X.orbit g))

/-- `Fix(g)`: the ideals of `P` fixed by `g` (`fixCount` is its length). -/
def fixIdeals (g : G) : List (List β) := (ideals X.P X.le).filter fun A => X.actSet g A == A

/-- A fixed set ↦ the set of orbits it contains. -/
noncomputable def toQuot (g : G) (A : List β) : List (List β) :=
  (X.quot g).filter fun O => O.all fun x => A.contains x

/-- A set of orbits ↦ its union, listed as a sublist of `P`. -/
def ofQuot (Os : List (List β)) : List β := X.P.filter fun x => Os.any fun O => O.contains x

theorem mem_orbit {g : G} {x y : β} : y ∈ X.orbit g x ↔ y ∈ X.P ∧ X.OrbRel g x y := by
  simp [orbit]

theorem mem_quot {g : G} {O : List β} : O ∈ X.quot g ↔ ∃ x ∈ X.P, X.orbit g x = O := by
  rw [quot, mem_dedup, List.mem_map]

theorem nodup_quot (g : G) : (X.quot g).Nodup := nodup_dedup _

theorem mem_fixIdeals {g : G} {A : List β} :
    A ∈ X.fixIdeals g ↔ A ∈ ideals X.P X.le ∧ X.actSet g A = A := by
  simp [fixIdeals]

theorem mem_toQuot {g : G} {A O : List β} :
    O ∈ X.toQuot g A ↔ O ∈ X.quot g ∧ ∀ x ∈ O, x ∈ A := by
  simp [toQuot]

theorem mem_ofQuot {Os : List (List β)} {x : β} :
    x ∈ X.ofQuot Os ↔ x ∈ X.P ∧ ∃ O ∈ Os, x ∈ O := by
  simp [ofQuot]

variable {X} {g : G}

theorem self_mem_orbit {x : β} (hx : x ∈ X.P) : x ∈ X.orbit g x := X.mem_orbit.mpr ⟨hx, 0, rfl⟩

theorem orbit_mem_quot {x : β} (hx : x ∈ X.P) : X.orbit g x ∈ X.quot g :=
  X.mem_quot.mpr ⟨x, hx, rfl⟩

theorem quot_sub {O : List β} (hO : O ∈ X.quot g) : O ⊆ X.P := by
  obtain ⟨x, _, rfl⟩ := X.mem_quot.mp hO
  intro y hy; exact (X.mem_orbit.mp hy).1

theorem orbRel_trans {x y z : β} (h₁ : X.OrbRel g x y) (h₂ : X.OrbRel g y z) : X.OrbRel g x z := by
  obtain ⟨k, rfl⟩ := h₁; obtain ⟨l, rfl⟩ := h₂
  exact ⟨l + k, iter_add l k x⟩

variable (hg : g ∈ Γ.elems)
include hg

/-- On a finite set the forward orbit relation is symmetric (an equivalence). -/
theorem orbRel_symm {x y : β} (hx : x ∈ X.P) (h : X.OrbRel g x y) : X.OrbRel g y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := shift hg hx k 0
  exact ⟨m, hm⟩

theorem orbit_eq {x y : β} (hx : x ∈ X.P) (h : X.OrbRel g x y) : X.orbit g x = X.orbit g y := by
  apply List.filter_congr
  intro z _
  rw [decide_eq_decide]
  exact ⟨fun hz => orbRel_trans (orbRel_symm hg hx h) hz, fun hz => orbRel_trans h hz⟩

/-- Every orbit is the orbit of each of its points. -/
theorem eq_orbit_of_mem {O : List β} (hO : O ∈ X.quot g) {y : β} (hy : y ∈ O) :
    O = X.orbit g y := by
  obtain ⟨x, hx, rfl⟩ := X.mem_quot.mp hO
  exact orbit_eq hg hx (X.mem_orbit.mp hy).2

/-- A point is in the union of a set of orbits iff its orbit belongs to the set. -/
theorem mem_ofQuot_iff {Os : List (List β)} (hOs : Os ⊆ X.quot g) {x : β} (hx : x ∈ X.P) :
    x ∈ X.ofQuot Os ↔ X.orbit g x ∈ Os := by
  rw [X.mem_ofQuot]
  constructor
  · rintro ⟨_, O, hO, hxO⟩; rw [← eq_orbit_of_mem hg (hOs hO) hxO]; exact hO
  · intro h; exact ⟨hx, _, h, self_mem_orbit hx⟩

/-- `Fix(g)` = the sublists of `P` that are unions of orbits and down-closed for the
quotient order (`fixed_ideal_iff`). -/
theorem mem_fixIdeals_iff {A : List β} :
    A ∈ X.fixIdeals g ↔ A.Sublist X.P ∧ (∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
      ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A := by
  rw [X.mem_fixIdeals, mem_ideals]
  constructor
  · rintro ⟨⟨hs, hI⟩, hf⟩; exact ⟨hs, (fixed_ideal_iff hg hs).mp ⟨hf, hI⟩⟩
  · rintro ⟨hs, h⟩
    obtain ⟨hf, hI⟩ := (fixed_ideal_iff hg hs).mpr h
    exact ⟨⟨hs, hI⟩, hf⟩

/-- `toQuot` maps `Fix(g)` into `J(P/⟨g⟩)`. -/
theorem toQuot_mem {A : List β} (hA : A ∈ X.fixIdeals g) :
    X.toQuot g A ∈ ideals (X.quot g) (quotLe X.le) := by
  obtain ⟨_, hsat, -⟩ := (mem_fixIdeals_iff hg).mp hA
  have hI := (mem_ideals.mp (X.mem_fixIdeals.mp hA).1).2
  refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
  intro O' hO' O hO hle
  have hO'A := (X.mem_toQuot.mp hO').2
  obtain ⟨p, hp, p', hp', hpp⟩ := quotLe_iff.mp hle
  have hpP := quot_sub hO hp
  have hpA : p ∈ A := hI p' (hO'A p' hp') p hpP hpp
  refine X.mem_toQuot.mpr ⟨hO, fun q hq => ?_⟩
  rw [eq_orbit_of_mem hg hO hp] at hq
  exact (hsat p hpP q (X.mem_orbit.mp hq).2).mp hpA

/-- `ofQuot` maps `J(P/⟨g⟩)` into `Fix(g)`. -/
theorem ofQuot_mem {Os : List (List β)} (hOs : Os ∈ ideals (X.quot g) (quotLe X.le)) :
    X.ofQuot Os ∈ X.fixIdeals g := by
  obtain ⟨hs, hI⟩ := mem_ideals.mp hOs
  have hsub := hs.subset
  refine (mem_fixIdeals_iff hg).mpr ⟨List.filter_sublist, ?_, ?_⟩
  · intro x hx y hxy
    have hy : y ∈ X.P := by obtain ⟨k, rfl⟩ := hxy; exact iter_mem hg k hx
    rw [mem_ofQuot_iff hg hsub hx, mem_ofQuot_iff hg hsub hy, orbit_eq hg hx hxy]
  · intro x hx y hy hq
    have hyP := (X.mem_ofQuot.mp hy).1
    rw [mem_ofQuot_iff hg hsub hyP] at hy
    rw [mem_ofQuot_iff hg hsub hx]
    obtain ⟨k, l, hkl⟩ := hq
    refine hI _ hy _ (orbit_mem_quot hx) (quotLe_iff.mpr ⟨_, ?_, _, ?_, hkl⟩)
    · exact X.mem_orbit.mpr ⟨iter_mem hg k hx, k, rfl⟩
    · exact X.mem_orbit.mpr ⟨iter_mem hg l hyP, l, rfl⟩

/-- `ofQuot ∘ toQuot = id` on `Fix(g)`: a fixed ideal is the union of the orbits it
contains. -/
theorem ofQuot_toQuot {A : List β} (hA : A ∈ X.fixIdeals g) : X.ofQuot (X.toQuot g A) = A := by
  obtain ⟨hs, hsat, -⟩ := (mem_fixIdeals_iff hg).mp hA
  have hsub : X.toQuot g A ⊆ X.quot g := fun O hO => (X.mem_toQuot.mp hO).1
  refine eq_of_mem_iff List.filter_sublist hs X.nodup fun x => ?_
  constructor
  · intro hx
    have hxP := (X.mem_ofQuot.mp hx).1
    rw [mem_ofQuot_iff hg hsub hxP] at hx
    exact (X.mem_toQuot.mp hx).2 x (self_mem_orbit hxP)
  · intro hx
    have hxP := hs.subset hx
    rw [mem_ofQuot_iff hg hsub hxP]
    exact X.mem_toQuot.mpr
      ⟨orbit_mem_quot hxP, fun y hy => (hsat x hxP y (X.mem_orbit.mp hy).2).mp hx⟩

/-- `toQuot ∘ ofQuot = id` on `J(P/⟨g⟩)`: the orbits contained in a union of orbits
are those of the union. -/
theorem toQuot_ofQuot {Os : List (List β)} (hOs : Os ∈ ideals (X.quot g) (quotLe X.le)) :
    X.toQuot g (X.ofQuot Os) = Os := by
  have hs := (mem_ideals.mp hOs).1
  refine eq_of_mem_iff List.filter_sublist hs (X.nodup_quot g) fun O => ?_
  rw [X.mem_toQuot]
  constructor
  · rintro ⟨hO, h⟩
    obtain ⟨x, hx, rfl⟩ := X.mem_quot.mp hO
    exact (mem_ofQuot_iff hg hs.subset hx).mp (h x (self_mem_orbit hx))
  · intro hO
    exact ⟨hs.subset hO, fun y hy => X.mem_ofQuot.mpr ⟨quot_sub (hs.subset hO) hy, O, hO, hy⟩⟩

/-- **`Fix(g) ≅ J(P/⟨g⟩)`**, the explicit bijection: `toQuot` and `ofQuot` map each
set into the other and are mutually inverse. -/
theorem fix_quot_bijection :
    (∀ A ∈ X.fixIdeals g, X.toQuot g A ∈ ideals (X.quot g) (quotLe X.le)) ∧
    (∀ Os ∈ ideals (X.quot g) (quotLe X.le), X.ofQuot Os ∈ X.fixIdeals g) ∧
    (∀ A ∈ X.fixIdeals g, X.ofQuot (X.toQuot g A) = A) ∧
    (∀ Os ∈ ideals (X.quot g) (quotLe X.le), X.toQuot g (X.ofQuot Os) = Os) :=
  ⟨fun _ h => toQuot_mem hg h, fun _ h => ofQuot_mem hg h,
   fun _ h => ofQuot_toQuot hg h, fun _ h => toQuot_ofQuot hg h⟩

/-- **`|Fix(g)| = |J(P/⟨g⟩)|`** for every `g ∈ G`. -/
theorem fixCount_eq_quot :
    fixCount X.actSet g (ideals X.P X.le) = (ideals (X.quot g) (quotLe X.le)).length := by
  show (X.fixIdeals g).length = _
  have hn : (X.fixIdeals g).Nodup := (nodup_ideals X.nodup X.le).filter _
  have hn' := nodup_ideals (X.nodup_quot g) (quotLe X.le)
  apply Nat.le_antisymm
  · refine length_le_of_injOn hn (fun A hA => toQuot_mem hg hA) fun A hA B hB e => ?_
    rw [← ofQuot_toQuot hg hA, ← ofQuot_toQuot hg hB, e]
  · refine length_le_of_injOn hn' (fun Os h => ofQuot_mem hg h) fun A hA B hB e => ?_
    rw [← toQuot_ofQuot hg hA, ← toQuot_ofQuot hg hB, e]

end PosetAction

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

/-- **Burnside with quotients**: `|G| · #(orbits on J(P)) = Σ_g |J(P/⟨g⟩)|`. -/
theorem burnside_quot :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum := by
  rw [X.burnside_ideals]; exact sum_map_congr fun _ hg => fixCount_eq_quot hg

/-- **Burnside with quotients**, division form:
`#(orbits on J(P)) = (1/|G|) Σ_g |J(P/⟨g⟩)|`. -/
theorem orbitCount_eq_div :
    orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum / Γ.elems.length := by
  rw [← X.burnside_quot]
  exact (Nat.mul_div_cancel_left _ (List.length_pos_of_mem Γ.one_mem)).symm

end PosetAction


/-! ## 5. Trees: `G = Aut V(S) × Aut V(T)` acting on the shuffle lattice

The definitions below up to `vertices_nodup` are copied verbatim from
`ShuffleSemantics.lean` (which copies them from `ShuffleLattice.lean`). -/

inductive Tree where
  | node : List Tree → Tree

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

def size : Tree → Nat
  | node cs => 1 + sumList (cs.map size)

theorem le_sumList_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ sumList l
  | _ :: _, List.Mem.head _ => by simp [sumList]
  | _ :: _, List.Mem.tail _ h => by
    have := le_sumList_of_mem h
    simp [sumList]; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [size]; omega

/-- The recursion of Hoffbeck–Moerdijk Prop. 3.1 (thesis Prop. 4.4). -/
def sh : Tree → Tree → Nat
  | node ss, node ts =>
    prodList (ss.map fun s => sh s (node ts)) + prodList (ts.map fun t => sh (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-! ## Vertices as paths from the root -/

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- The vertices of a tree, as paths of child indices from the root. -/
def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)

theorem head_of_mem_withIdx : ∀ {i : Nat} {Vs : List (List Vertex)} {v : Vertex},
    v ∈ withIdx i Vs → ∃ k w, v = k :: w ∧ i ≤ k
  | i, V :: Vs, v, h => by
    simp only [withIdx, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, _, rfl⟩ | h
    · exact ⟨i, w, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx h
      exact ⟨k, w, rfl, by omega⟩

theorem ne_nil_of_mem_withIdx {i : Nat} {Vs : List (List Vertex)} {v : Vertex}
    (h : v ∈ withIdx i Vs) : v ≠ [] := by
  obtain ⟨k, w, rfl, _⟩ := head_of_mem_withIdx h
  simp

/-- `i :: s` is a vertex of the forest `V :: Vs` (indexed from `i`) iff `s ∈ V`. -/
theorem cons_mem_withIdx {i : Nat} {V : List Vertex} {Vs : List (List Vertex)} {s : Vertex} :
    i :: s ∈ withIdx i (V :: Vs) ↔ s ∈ V := by
  simp only [withIdx, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨w, hw, he⟩ | h)
    · cases he; exact hw
    · obtain ⟨k, w, he, hk⟩ := head_of_mem_withIdx h
      cases he; omega
  · intro h; exact Or.inl ⟨s, h, rfl⟩

/-- Vertices of two different child subtrees are never comparable. -/
theorem sep_withIdx {i : Nat} {V : List Vertex} {Vs : List (List Vertex)} :
    ∀ s ∈ V.map (i :: ·), ∀ s' ∈ withIdx (i + 1) Vs, ¬ s' <+: s ∧ ¬ s <+: s' := by
  intro s hs s' hs'
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hs'
  constructor <;> intro h <;> rw [List.cons_prefix_cons] at h <;> omega

/-! ## Admissible subsets -/

abbrev Shuffle := List (Vertex × Vertex)

/-- `A ⊆ VS × VT`, down-closed in the first coordinate, up-closed in the second. -/
structure AdmissibleF (VS VT : List Vertex) (A : Shuffle) : Prop where
  sub  : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT
  down : ∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A
  up   : ∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A

/-- The admissible subsets of `V(S) × V(T)`: the "shuffles" of the lattice theorem. -/
def Admissible (S T : Tree) (A : Shuffle) : Prop :=
  AdmissibleF (vertices S) (vertices T) A

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne] at h
  exact h.imp fun hab he => hab (hf _ _ he)


theorem withIdx_nodup : ∀ (i : Nat) (Vs : List (List Vertex)), (∀ V ∈ Vs, V.Nodup) →
    (withIdx i Vs).Nodup
  | _, [], _ => List.nodup_nil
  | i, V :: Vs, h => by
    rw [withIdx, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (h V List.mem_cons_self),
      withIdx_nodup (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW)), ?_⟩
    intro a ha b hb hab
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hb
    cases hab; omega

/-- Vertices are listed without repetition. -/
theorem vertices_nodup : ∀ T : Tree, (vertices T).Nodup
  | node cs => by
    rw [vertices, List.nodup_cons]
    refine ⟨fun h => ne_nil_of_mem_withIdx h rfl, withIdx_nodup 0 _ ?_⟩
    intro V hV
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    exact vertices_nodup c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc

/-- The order of `V(T)` (`v ≤ w` iff `v` is on the path from the root to `w`). -/
def pre (v w : Vertex) : Bool := v.isPrefixOf w

theorem pre_iff {v w : Vertex} : pre v w = true ↔ v <+: w := List.isPrefixOf_iff_prefix

/-- `Aut V(T)`: all order automorphisms of the vertex poset, as image lists. -/
def autV (T : Tree) : FinGroup (List Vertex) := autGroup (vertices_nodup T) pre

/-- The elements of `autV T` are exactly the bijections of `V(T)` that preserve and
reflect the order. -/
theorem mem_autV {T : Tree} {p : List Vertex} :
    p ∈ (autV T).elems ↔ p.Perm (vertices T) ∧ ∀ a ∈ vertices T, ∀ b ∈ vertices T,
      (app (vertices T) p a <+: app (vertices T) p b ↔ a <+: b) := by
  rw [autV, mem_autGroup]
  refine and_congr Iff.rfl ⟨fun h a ha b hb => ?_, fun h a ha b hb => ?_⟩
  · rw [← pre_iff, ← pre_iff, h a ha b hb]
  · apply Bool.eq_iff_iff.mpr
    rw [pre_iff, pre_iff]; exact h a ha b hb

/-- `G = Aut V(S) × Aut V(T)`. -/
def shGroup (S T : Tree) : FinGroup (List Vertex × List Vertex) := (autV S).prod (autV T)

/-- The cells `V(S) × V(T)`. -/
def cells (S T : Tree) : List (Vertex × Vertex) := pairList (vertices S) (vertices T)

/-- `q ≤ p` iff `q.1 ≤ p.1` in `V(S)` and `p.2 ≤ q.2` in `V(T)`: the order of
`V(S) × V(T)^op`, whose ideals are the admissible sets. -/
def cle (q p : Vertex × Vertex) : Bool := pre q.1 p.1 && pre p.2 q.2

/-- `(α, β)·(v, w) = (α v, β w)`. -/
def actCell (S T : Tree) (g : List Vertex × List Vertex) (x : Vertex × Vertex) : Vertex × Vertex :=
  (app (vertices S) g.1 x.1, app (vertices T) g.2 x.2)

theorem mem_shGroup {S T : Tree} {g : List Vertex × List Vertex} :
    g ∈ (shGroup S T).elems ↔ g.1 ∈ (autV S).elems ∧ g.2 ∈ (autV T).elems := mem_pairList

theorem mem_cells {S T : Tree} {x : Vertex × Vertex} :
    x ∈ cells S T ↔ x.1 ∈ vertices S ∧ x.2 ∈ vertices T := mem_pairList

/-- The action of `G` on the poset `V(S) × V(T)^op`. -/
def shAction (S T : Tree) : PosetAction (shGroup S T) (Vertex × Vertex) where
  P := cells S T
  le := cle
  act := actCell S T
  nodup := nodup_pairList (vertices_nodup T) (vertices_nodup S)
  maps := fun g hg x hx => by
    obtain ⟨h1, h2⟩ := mem_shGroup.mp hg
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    exact mem_cells.mpr ⟨app_mem (vertices_nodup S) (mem_autV.mp h1).1 x1,
      app_mem (vertices_nodup T) (mem_autV.mp h2).1 x2⟩
  act_one := fun x hx => by
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    show (app _ (vertices S) x.1, app _ (vertices T) x.2) = x
    rw [app_self (vertices_nodup S) x1, app_self (vertices_nodup T) x2]
  act_mul := fun g hg h hh x hx => by
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    show (app _ (mulP _ g.1 h.1) x.1, app _ (mulP _ g.2 h.2) x.2) = _
    rw [app_mulP (vertices_nodup S) x1, app_mulP (vertices_nodup T) x2]; rfl
  le_act := fun g hg x hx y hy => by
    obtain ⟨h1, h2⟩ := mem_shGroup.mp hg
    obtain ⟨x1, x2⟩ := mem_cells.mp hx
    obtain ⟨y1, y2⟩ := mem_cells.mp hy
    have e1 := ((autGroup_le (vertices_nodup S)).mp h1).2 _ x1 _ y1
    have e2 := ((autGroup_le (vertices_nodup T)).mp h2).2 _ y2 _ x2
    simp only [cle, actCell]
    rw [e1, e2]
where
  autGroup_le {B : List Vertex} (hB : B.Nodup) {p : List Vertex} :
      p ∈ (autGroup hB pre).elems ↔ p.Perm B ∧ ∀ a ∈ B, ∀ b ∈ B,
        pre (app B p a) (app B p b) = pre a b := mem_autGroup hB

/-- Admissible sets (the shuffles, by the lattice theorem) are exactly the order
ideals of `V(S) × V(T)^op`. -/
theorem admissible_iff_ideal (S T : Tree) (A : Shuffle) :
    Admissible S T A ↔ A ⊆ cells S T ∧ IsIdeal (cells S T) cle A := by
  constructor
  · intro h
    refine ⟨fun p hp => mem_cells.mpr (h.sub p hp), ?_⟩
    intro x hx y hy hle
    simp only [cle, Bool.and_eq_true, pre_iff] at hle
    have hy' := mem_cells.mp hy
    have h1 : (y.1, x.2) ∈ A := h.down x hx y.1 hy'.1 hle.1
    exact h.up _ h1 y.2 hy'.2 hle.2
  · rintro ⟨hsub, hI⟩
    refine ⟨fun p hp => mem_cells.mp (hsub hp), ?_, ?_⟩
    · intro p hp s' hs' hpre
      have hp' := mem_cells.mp (hsub hp)
      exact hI p hp (s', p.2) (mem_cells.mpr ⟨hs', hp'.2⟩)
        (by simp [cle, pre_iff, hpre])
    · intro p hp t' ht' hpre
      have hp' := mem_cells.mp (hsub hp)
      exact hI p hp (p.1, t') (mem_cells.mpr ⟨hp'.1, ht'⟩)
        (by simp [cle, pre_iff, hpre])

/-- The listed ideals are the admissible sets (each as a sublist of `cells S T`). -/
theorem mem_ideals_cells {S T : Tree} {A : Shuffle} :
    A ∈ ideals (cells S T) cle ↔ A.Sublist (cells S T) ∧ Admissible S T A := by
  rw [mem_ideals, admissible_iff_ideal]
  exact ⟨fun ⟨h, hI⟩ => ⟨h, h.subset, hI⟩, fun ⟨h, _, hI⟩ => ⟨h, hI⟩⟩

theorem cle_refl : ∀ x ∈ cells S T, cle x x = true := by
  intro x _; simp [cle, pre_iff]

theorem cle_trans : ∀ x ∈ cells S T, ∀ y ∈ cells S T, ∀ z ∈ cells S T,
    cle x y = true → cle y z = true → cle x z = true := by
  intro x _ y _ z _ h₁ h₂
  simp only [cle, Bool.and_eq_true, pre_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem cle_antisymm : ∀ x ∈ cells S T, ∀ y ∈ cells S T,
    cle x y = true → cle y x = true → x = y := by
  intro x _ y _ h₁ h₂
  simp only [cle, Bool.and_eq_true, pre_iff] at h₁ h₂
  have a := h₁.1.eq_of_length (Nat.le_antisymm h₁.1.length_le h₂.1.length_le)
  have b := h₂.2.eq_of_length (Nat.le_antisymm h₂.2.length_le h₁.2.length_le)
  exact Prod.ext a b

/-- **Proposition `prop:burnside`, counting form.** With `G = Aut V(S) × Aut V(T)`
acting on the shuffle lattice (admissible sets = ideals of `V(S) × V(T)^op`),
`|Aut V(S)| · |Aut V(T)| · #orbits = Σ_{g ∈ G} |Fix g|`. -/
theorem burnside_shuffles (S T : Tree) :
    (autV S).elems.length * (autV T).elems.length *
        orbitCount (shGroup S T).elems (shAction S T).actSet (ideals (cells S T) cle) =
      ((shGroup S T).elems.map fun g =>
        fixCount (shAction S T).actSet g (ideals (cells S T) cle)).sum := by
  rw [← FinGroup.length_prod]
  exact (shAction S T).burnside_ideals

/-- **Proposition `prop:burnside`, fixed points.** For `g ∈ G`, an admissible set `A`
is fixed by `g` iff it is a union of `⟨g⟩`-orbits of cells that is down-closed for the
quotient order of `P/⟨g⟩`, i.e. an ideal of `P/⟨g⟩`; and that quotient relation is a
partial order on orbits. -/
theorem fixed_shuffle_iff {S T : Tree} {g : List Vertex × List Vertex}
    (hg : g ∈ (shGroup S T).elems) {A : Shuffle} (hA : A ∈ ideals (cells S T) cle) :
    (shAction S T).actSet g A = A ↔
      ((∀ x ∈ cells S T, ∀ y, (shAction S T).OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
        ∀ x ∈ cells S T, ∀ y ∈ A, (shAction S T).QLe g x y → x ∈ A) := by
  obtain ⟨hs, hI⟩ := mem_ideals.mp hA
  have := PosetAction.fixed_ideal_iff (X := shAction S T) hg hs
  exact ⟨fun h => this.mp ⟨h, hI⟩, fun h => (this.mpr h).1⟩

/-- `burnside_shuffles` with `|Fix g|` computed by the cheaper test `stableB`. -/
theorem burnside_shuffles_stableB (S T : Tree) :
    (autV S).elems.length * (autV T).elems.length *
        orbitCount (shGroup S T).elems (shAction S T).actSet (ideals (cells S T) cle) =
      ((shGroup S T).elems.map fun g =>
        ((ideals (cells S T) cle).filter ((shAction S T).stableB g)).length).sum := by
  rw [← FinGroup.length_prod]
  exact (shAction S T).burnside_ideals_stableB

/-- The number of `G`-orbits of shuffles (admissible sets). -/
def orbits (S T : Tree) : Nat :=
  orbitCount (shGroup S T).elems (shAction S T).actSet (ideals (cells S T) cle)

/-- `(#shuffles, |G|, Σ_g |Fix g|)`, computed. -/
def tableData (S T : Tree) : Nat × Nat × Nat :=
  let J := ideals (cells S T) cle
  (J.length, (shGroup S T).elems.length,
    ((shGroup S T).elems.map fun g => (J.filter ((shAction S T).stableB g)).length).sum)

/-- Reading the number of orbits off the computed data, by Burnside. -/
theorem orbits_of_tableData {S T : Tree} {n k o : Nat} (h : tableData S T = (n, k, k * o))
    (hk : 0 < k) : orbits S T = o := by
  have hb : (shGroup S T).elems.length * orbits S T =
      ((shGroup S T).elems.map fun g =>
        ((ideals (cells S T) cle).filter ((shAction S T).stableB g)).length).sum :=
    (shAction S T).burnside_ideals_stableB
  simp only [tableData, Prod.mk.injEq] at h
  obtain ⟨_, h1, h2⟩ := h
  rw [h1, h2] at hb
  exact Nat.eq_of_mul_eq_mul_left hk hb

theorem quotient_order {S T : Tree} {g : List Vertex × List Vertex}
    (hg : g ∈ (shGroup S T).elems) {x y z : Vertex × Vertex}
    (hx : x ∈ cells S T) (hy : y ∈ cells S T) (hz : z ∈ cells S T) :
    (shAction S T).QLe g x x ∧
    ((shAction S T).QLe g x y → (shAction S T).QLe g y z → (shAction S T).QLe g x z) ∧
    ((shAction S T).QLe g x y → (shAction S T).QLe g y x → (shAction S T).OrbRel g x y) :=
  ⟨PosetAction.qle_refl (X := shAction S T) cle_refl hx,
   PosetAction.qle_trans hg cle_trans hx hy hz,
   PosetAction.qle_antisymm hg cle_refl cle_trans cle_antisymm hx hy⟩


/-! ### `prop:burnside` with the paper's quotients (new in this file)

The paper's poset is `P = V(S)^op × V(T)` (`ple`), the opposite of the order
`cle` whose ideals are the admissible sets. The orbits of `⟨g⟩` do not depend on
the order, the quotient order of `P` is the opposite of that of `cle`
(`quotLe_flip`), and `|J(R^op)| = |J(R)|` (`length_ideals_flip`). -/

/-- The order of the paper's `P = V(S)^op × V(T)`. -/
def ple (p q : Vertex × Vertex) : Bool := cle q p

theorem quotLe_ple : quotLe ple = fun O O' => quotLe cle O' O :=
  funext fun O => funext fun O' => quotLe_flip cle O O'

/-- **`|Fix(g)| = |J(P/⟨g⟩)|`** for shuffles: the number of admissible sets fixed by
`g ∈ G` is the number of ideals of the paper's quotient `P/⟨g⟩`. -/
theorem fixCount_shuffles {S T : Tree} {g : List Vertex × List Vertex}
    (hg : g ∈ (shGroup S T).elems) :
    fixCount (shAction S T).actSet g (ideals (cells S T) cle) =
      (ideals ((shAction S T).quot g) (quotLe ple)).length := by
  refine (PosetAction.fixCount_eq_quot (X := shAction S T) hg).trans ?_
  rw [quotLe_ple, length_ideals_flip ((shAction S T).nodup_quot g)]
  rfl

/-- **Proposition `prop:burnside`**, counting form with quotients:
`|G| · #(orbits of shuffles) = Σ_{g ∈ G} |J(P/⟨g⟩)|`. -/
theorem burnside_shuffles_quot (S T : Tree) :
    (shGroup S T).elems.length * orbits S T =
      ((shGroup S T).elems.map fun g => (ideals ((shAction S T).quot g) (quotLe ple)).length).sum := by
  refine ((shAction S T).burnside_ideals).trans ?_
  exact sum_map_congr fun _ hg => fixCount_shuffles hg

/-- **Proposition `prop:burnside`**: `#(orbits of shuffles) = (1/|G|) Σ_{g ∈ G} |J(P/⟨g⟩)|`,
with `|G| = |Aut V(S)| · |Aut V(T)|`. -/
theorem prop_burnside (S T : Tree) :
    orbits S T =
      ((shGroup S T).elems.map fun g => (ideals ((shAction S T).quot g) (quotLe ple)).length).sum /
        ((autV S).elems.length * (autV T).elems.length) := by
  rw [← FinGroup.length_prod, ← burnside_shuffles_quot]
  exact (Nat.mul_div_cancel_left _ (List.length_pos_of_mem (shGroup S T).one_mem)).symm

end Tree

end ShuffleBurnside2
