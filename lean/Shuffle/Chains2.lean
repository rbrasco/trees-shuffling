import Shuffle.Chains2B
import ShuffleChains

/-!
# `Shuffle.Chains2`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleChains2.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleChainBounds.lean`
* `ShuffleChains2.lean`
* `ShuffleCorrelationTrees.lean`
-/

section

namespace Tree

/-! ## A. Linear extensions of a finite relation, abstractly

`ext r xs` counts the orderings of the list `xs` in which `y` comes before `x`
whenever `r y x` (for `y ≠ x`), by choosing a minimal first element. -/

section Abstract
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem ite_pos' {c : Prop} [Decidable c] {a b : Nat} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {c : Prop} [Decidable c] {a b : Nat} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem sumList_filter_ite (p : α → Bool) (g : α → Nat) :
    ∀ l : List α, sumList ((l.filter p).map g) = sumList (l.map fun x => if p x then g x else 0)
  | [] => rfl
  | x :: l => by
    by_cases h : p x = true
    · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, sumList, sumList_filter_ite p g l]
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.map_cons, sumList,
        sumList_filter_ite p g l, Nat.zero_add]

theorem sumList_map_congr {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    sumList (l.map f) = sumList (l.map g) := by
  rw [List.map_congr_left h]

theorem sumList_map_le {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    sumList (l.map f) ≤ sumList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, sumList]
    have := h x List.mem_cons_self
    have := sumList_map_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

theorem sumList_swap {β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList (l1.map fun x => sumList (l2.map fun y => f x y)) =
      sumList (l2.map fun y => sumList (l1.map fun x => f x y)) := by
  induction l1 with
  | nil => simp only [List.map_nil, sumList]; exact (sumList_map_zero _ (fun _ => rfl) l2).symm
  | cons x l1 ih =>
    simp only [List.map_cons, sumList, ih]
    exact (sumList_map_add (fun y => f x y) (fun y => sumList (l1.map fun x => f x y)) l2).symm

theorem sumList_map_zero_on {f : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x = 0) →
    sumList (l.map f) = 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, sumList, h x List.mem_cons_self,
      sumList_map_zero_on (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem ite_sumList (c : Bool) (l : List α) (g : α → Nat) :
    (if c = true then sumList (l.map g) else 0) = sumList (l.map fun y => if c = true then g y else 0) := by
  by_cases h : c = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (sumList_map_zero _ (fun _ => rfl) l).symm

theorem isMinB_iff {r : α → α → Bool} {xs : List α} {x : α} :
    isMinB r xs x = true ↔ ∀ y ∈ xs, y ≠ x → r y x = false := by
  simp only [isMinB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro h y hy hne; exact (h y hy).resolve_left hne
  · intro h y hy; by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr (h y hy e)

theorem mem_del {x y : α} {xs : List α} : y ∈ del x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp [del, List.mem_filter]

theorem del_comm (x y : α) (xs : List α) : del x (del y xs) = del y (del x xs) := by
  simp only [del, List.filter_filter]
  apply List.filter_congr
  intro z _; simp only [Bool.and_comm]

theorem length_del {x : α} {xs : List α} (hnd : xs.Nodup) (h : x ∈ xs) :
    (del x xs).length + 1 = xs.length := length_filter_ne x xs hnd h

theorem del_nodup (x : α) {xs : List α} (h : xs.Nodup) : (del x xs).Nodup := nodup_filter _ h

theorem ext_eq (r : α → α → Bool) (xs : List α) :
    ext r xs = if xs = [] then 1 else
      sumList ((xs.filter (isMinB r xs)).map fun x => ext r (del x xs)) := by
  rw [ext]
  split
  · rfl
  · congr 1
    exact List.attach_map_val (f := fun x => ext r (del x xs))

theorem ext_nil (r : α → α → Bool) : ext r [] = 1 := by rw [ext_eq]; rfl

theorem ext_sum (r : α → α → Bool) {xs : List α} (h : xs ≠ []) :
    ext r xs = sumList (xs.map fun x => if isMinB r xs x then ext r (del x xs) else 0) := by
  rw [ext_eq, ite_neg' h, sumList_filter_ite]

theorem ext_singleton (r : α → α → Bool) (a : α) : ext r [a] = 1 := by
  rw [ext_sum r (List.cons_ne_nil a [])]
  have h1 : isMinB r [a] a = true := isMinB_iff.mpr fun y hy hne => absurd (List.mem_singleton.mp hy) hne
  have h2 : del a [a] = [] := by simp [del]
  simp [h1, h2, ext_nil, sumList]

theorem ext_congr_rel {r r' : α → α → Bool} (h : ∀ a b, r a b = r' a b) (xs : List α) :
    ext r xs = ext r' xs := by
  have : r = r' := funext fun a => funext fun b => h a b
  subst this; rfl

/-- `ext` only depends on the list up to permutation. -/
theorem ext_perm (r : α → α → Bool) : ∀ (n : Nat) (xs ys : List α), xs.length = n → xs.Perm ys →
    ext r xs = ext r ys := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs ys hn hp
  have hmin : isMinB r xs = isMinB r ys := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [isMinB_iff]
    exact ⟨fun h y hy => h y (hp.mem_iff.mpr hy), fun h y hy => h y (hp.mem_iff.mp hy)⟩
  rw [ext_eq, ext_eq]
  by_cases hx : xs = []
  · subst hx; have := List.Perm.nil_eq hp; subst this; rfl
  · have hy : ys ≠ [] := fun e => hx (List.Perm.eq_nil (e ▸ hp))
    rw [ite_neg' hx, ite_neg' hy, hmin]
    rw [sumList_map_congr (g := fun x => ext r (del x ys)) (fun x hxm => ?_)]
    · exact sumList_map_perm _ (hp.filter _)
    · have hxm' := (List.mem_filter.mp hxm).1
      exact ih _ (hn ▸ length_del_lt hxm') _ _ rfl (hp.filter _)

/-- `ext` is invariant under relabelling by an injective map. -/
theorem ext_map {β : Type} [DecidableEq β] (r : β → β → Bool) (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) : ∀ (n : Nat) (xs : List α), xs.length = n →
    ext r (xs.map f) = ext (fun a b => r (f a) (f b)) xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn
  have hmin : ∀ x, isMinB r (xs.map f) (f x) = isMinB (fun a b => r (f a) (f b)) xs x := by
    intro x
    simp only [isMinB, List.all_map]
    congr 1; funext y
    simp only [Function.comp]
    by_cases e : y = x
    · subst e; simp
    · have : f y ≠ f x := fun h => e (hf _ _ h)
      simp [e, this]
  have hdel : ∀ x, del (f x) (xs.map f) = (del x xs).map f := by
    intro x
    simp only [del, List.filter_map]
    congr 1
    apply List.filter_congr
    intro y _
    simp only [Function.comp, ne_eq, decide_not]
    by_cases e : y = x
    · subst e; simp
    · have : f y ≠ f x := fun h => e (hf _ _ h)
      simp [e, this]
  rw [ext_eq, ext_eq]
  by_cases hx : xs = []
  · subst hx; rfl
  · have hx' : xs.map f ≠ [] := by simpa using hx
    rw [ite_neg' hx, ite_neg' hx', List.filter_map, List.map_map]
    have : (isMinB r (xs.map f) ∘ f) = isMinB (fun a b => r (f a) (f b)) xs := funext hmin
    rw [this]
    apply sumList_map_congr
    intro x hxm
    simp only [Function.comp, hdel]
    exact ih _ (hn ▸ length_del_lt (List.mem_filter.mp hxm).1) _ rfl

theorem sumList_del (x : α) (l : List α) (h : α → Nat) :
    sumList ((del x l).map h) = sumList (l.map fun y => if decide (y ≠ x) = true then h y else 0) :=
  sumList_filter_ite _ h l

theorem ite3 (c d m : Bool) (e : Nat) :
    (if c = true then (if d = true then (if m = true then e else 0) else 0) else 0) =
      if (c && (m && d)) = true then e else 0 := by
  cases c <;> cases d <;> cases m <;> rfl

theorem min_swap (r : α → α → Bool) {xs : List α} {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) :
    (isMinB r xs x && (isMinB (fun a b => r b a) (del x xs) y && decide (y ≠ x))) =
      (isMinB (fun a b => r b a) xs y && (isMinB r (del y xs) x && decide (x ≠ y))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, isMinB_iff, mem_del]
  constructor
  · rintro ⟨h1, h2, hne⟩
    refine ⟨fun z hz hzy => ?_, fun z ⟨hz, _⟩ hzx => h1 z hz hzx, fun e => hne e.symm⟩
    by_cases e : z = x
    · subst e; exact h1 y hy hne
    · exact h2 z ⟨hz, e⟩ hzy
  · rintro ⟨h1, h2, hne⟩
    refine ⟨fun z hz hzx => ?_, fun z ⟨hz, _⟩ hzy => h1 z hz hzy, fun e => hne e.symm⟩
    by_cases e : z = y
    · subst e; exact h1 x hx hne
    · exact h2 z ⟨hz, e⟩ hzx

/-- **Duality**: a finite relation and its opposite have the same number of
linear extensions (on a list without repetitions). -/
theorem ext_flip (r : α → α → Bool) : ∀ (n : Nat) (xs : List α), xs.length = n → xs.Nodup →
    ext r xs = ext (fun a b => r b a) xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn hnd
  by_cases hsmall : xs.length ≤ 1
  · match xs, hsmall with
    | [], _ => rw [ext_nil, ext_nil]
    | [a], _ => rw [ext_singleton, ext_singleton]
  have hne : xs ≠ [] := fun e => hsmall (by simp [e])
  have hdne : ∀ x ∈ xs, del x xs ≠ [] := by
    intro x hx e
    have := length_del hnd hx
    rw [e] at this; simp at this; omega
  have hlt : ∀ x ∈ xs, (del x xs).length < n := fun x hx => hn ▸ length_del_lt hx
  have hlt2 : ∀ x ∈ xs, ∀ y, (del y (del x xs)).length < n := fun x hx y =>
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (hlt x hx)
  have hL : ext r xs = sumList (xs.map fun x => sumList (xs.map fun y =>
      if (isMinB r xs x && (isMinB (fun a b => r b a) (del x xs) y && decide (y ≠ x))) = true then
        ext (fun a b => r b a) (del y (del x xs)) else 0)) := by
    rw [ext_sum r hne]
    apply sumList_map_congr
    intro x hx
    rw [ih _ (hlt x hx) _ rfl (del_nodup _ hnd), ext_sum _ (hdne x hx), sumList_del, ite_sumList]
    apply sumList_map_congr
    intro y _
    exact ite3 _ _ _ _
  have hR : ext (fun a b => r b a) xs = sumList (xs.map fun y => sumList (xs.map fun x =>
      if (isMinB (fun a b => r b a) xs y && (isMinB r (del y xs) x && decide (x ≠ y))) = true then
        ext (fun a b => r b a) (del y (del x xs)) else 0)) := by
    rw [ext_sum _ hne]
    apply sumList_map_congr
    intro y hy
    rw [← ih _ (hlt y hy) _ rfl (del_nodup _ hnd), ext_sum r (hdne y hy), sumList_del, ite_sumList]
    apply sumList_map_congr
    intro x hx
    rw [ite3, del_comm x y, ih _ (hlt2 x hx y) _ rfl (del_nodup _ (del_nodup _ hnd))]
  rw [hL, hR, sumList_swap]
  apply sumList_map_congr
  intro y hy
  apply sumList_map_congr
  intro x hx
  rw [min_swap r hx hy]

end Abstract

section Abstract2
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem ite_mul_right (c : Bool) (a b : Nat) :
    (if c = true then a else 0) * b = if c = true then a * b else 0 := by
  cases c <;> simp

theorem del_append_of_not_mem {x : α} {X Y : List α} (h : x ∉ Y) : del x (X ++ Y) = del x X ++ Y := by
  simp only [del, List.filter_append]
  congr 1
  exact List.filter_eq_self.mpr fun y hy => by simp; intro e; subst e; exact h hy

/-- **Concatenation**: if nothing in `Y` must precede anything in `X`, listing an
extension of `X` and then one of `Y` is an extension of `X ++ Y`. -/
theorem ext_append_ge (r : α → α → Bool) : ∀ (n : Nat) (X Y : List α), X.length = n →
    (∀ x ∈ X, x ∉ Y) → (∀ y ∈ Y, ∀ x ∈ X, r y x = false) → ext r X * ext r Y ≤ ext r (X ++ Y) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro X Y hn hdis hr
  by_cases hX : X = []
  · subst hX; simp [ext_nil]
  have hXY : X ++ Y ≠ [] := by simp [hX]
  rw [ext_sum r hX, ext_sum r hXY, List.map_append, sumList_append]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [← sumList_map_mul_right]
  apply sumList_map_le
  intro x hx
  rw [ite_mul_right]
  by_cases hm : isMinB r X x = true
  · have hm' : isMinB r (X ++ Y) x = true := by
      rw [isMinB_iff] at hm ⊢
      intro z hz hne
      rcases List.mem_append.mp hz with hz | hz
      · exact hm z hz hne
      · exact hr z hz x hx
    rw [ite_pos' hm, ite_pos' hm', del_append_of_not_mem (hdis x hx)]
    exact ih _ (hn ▸ length_del_lt hx) _ _ rfl (fun z hz => hdis z (mem_del.mp hz).1)
      (fun y hy z hz => hr y hy z (mem_del.mp hz).1)
  · simp [hm]

theorem sumList_le_of_nodup {β : Type} [DecidableEq β] (P : β → Bool) (b : β) (g : Nat) :
    ∀ ys : List β, ys.Nodup →
      sumList (ys.map fun y => if (P y && decide (b = y)) = true then g else 0) ≤ g
  | [], _ => Nat.zero_le _
  | y :: ys, hnd => by
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, sumList]
    by_cases e : b = y
    · subst e
      have : sumList (ys.map fun y => if (P y && decide (b = y)) = true then g else 0) = 0 :=
        sumList_map_zero_on fun z hz => by
          have : b ≠ z := fun e => hy (e ▸ hz)
          simp [this]
      rw [this]; split <;> omega
    · simp only [e, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact sumList_le_of_nodup P b g ys hys

/-- The fibre of `ρ` over `y`. -/
def fib {β : Type} [DecidableEq β] (ρ : α → β) (y : β) (xs : List α) : List α :=
  xs.filter fun a => decide (ρ a = y)

theorem perm_del_fib {β : Type} [DecidableEq β] (ρ : α → β) (y : β) (xs : List α) {a : α}
    (ha : ρ a = y) :
    (del a xs).Perm (del a (fib ρ y xs) ++ xs.filter fun z => decide (ρ z ≠ y)) := by
  have h := List.filter_append_perm (fun z => decide (ρ z = y)) (del a xs)
  have h1 : (del a xs).filter (fun z => decide (ρ z = y)) = del a (fib ρ y xs) := by
    simp only [del, fib, List.filter_filter]
    apply List.filter_congr; intro z _; simp only [Bool.and_comm]
  have h2 : (del a xs).filter (fun z => !decide (ρ z = y)) = xs.filter fun z => decide (ρ z ≠ y) := by
    simp only [del, List.filter_filter]
    apply List.filter_congr; intro z _
    by_cases e : ρ z = y
    · simp [e]
    · have : z ≠ a := fun h => e (h ▸ ha)
      simp [e, this]
  rw [h1, h2] at h
  exact h.symm

/-- **Row by row**: if `ρ` is monotone to a relation `rb` on `ys` and each
fibre has at least `c` extensions, then listing the fibres along an extension
of `ys`, each in one of its own extensions, gives `c ^ |ys| · ext rb ys`
distinct extensions. -/
theorem ext_fiber_ge {β : Type} [DecidableEq β] (r : α → α → Bool) (rb : β → β → Bool)
    (ρ : α → β) (c : Nat) (hcomp : ∀ a b, r a b = true → ρ a ≠ ρ b → rb (ρ a) (ρ b) = true) :
    ∀ (n : Nat) (ys : List β) (xs : List α), ys.length = n → ys.Nodup → (∀ a ∈ xs, ρ a ∈ ys) →
      (∀ y ∈ ys, fib ρ y xs ≠ [] ∧ c ≤ ext r (fib ρ y xs)) → c ^ n * ext rb ys ≤ ext r xs := by
  intro n
  induction n with
  | zero =>
    intro ys xs hn _ hxs _
    have hys : ys = [] := List.eq_nil_of_length_eq_zero hn
    subst hys
    have : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using hxs a ha
    subst this; simp [ext_nil]
  | succ n ih =>
    intro ys xs hn hnd hxs hfib
    have hys : ys ≠ [] := fun e => by simp [e] at hn
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ys hys
    have hxne : xs ≠ [] := by
      intro e; apply (hfib y0 hy0).1; simp [fib, e]
    -- one block
    have hblock : ∀ y ∈ ys, isMinB rb ys y = true →
        ext r (fib ρ y xs) * ext r (xs.filter fun z => decide (ρ z ≠ y)) ≤
          sumList ((fib ρ y xs).map fun a => if isMinB r xs a = true then ext r (del a xs) else 0) := by
      intro y hy hmin
      have hno : ∀ b ∈ xs.filter (fun z => decide (ρ z ≠ y)), ∀ a, ρ a = y → r b a = false := by
        intro b hb a hay
        cases h : r b a
        · rfl
        · have hb' := List.mem_filter.mp hb
          have hne : ρ b ≠ y := by simpa using hb'.2
          have h3 := hcomp b a h (by rw [hay]; exact hne)
          rw [hay] at h3
          have h4 := (isMinB_iff.mp hmin) (ρ b) (hxs b hb'.1) hne
          rw [h3] at h4; exact absurd h4 (by simp)
      rw [ext_sum r (hfib y hy).1, ← sumList_map_mul_right]
      apply sumList_map_le
      intro a ha
      have hay : ρ a = y := by simpa [fib] using (List.mem_filter.mp ha).2
      have hax : a ∈ xs := (List.mem_filter.mp ha).1
      rw [ite_mul_right]
      by_cases hm : isMinB r (fib ρ y xs) a = true
      · have hm' : isMinB r xs a = true := by
          rw [isMinB_iff] at hm ⊢
          intro z hz hne
          by_cases e : ρ z = y
          · exact hm z (List.mem_filter.mpr ⟨hz, by simpa using e⟩) hne
          · exact hno z (List.mem_filter.mpr ⟨hz, by simpa using e⟩) a hay
        rw [ite_pos' hm, ite_pos' hm', ext_perm r _ _ _ rfl (perm_del_fib ρ y xs hay)]
        refine ext_append_ge r _ _ _ rfl ?_ ?_
        · intro z hz hz'
          have h1 : ρ z = y := by
            have := (mem_del.mp hz).1; simpa [fib] using (List.mem_filter.mp this).2
          have h2 : ρ z ≠ y := by simpa using (List.mem_filter.mp hz').2
          exact h2 h1
        · intro b hb z hz
          have := (mem_del.mp hz).1
          exact hno b hb z (by simpa [fib] using (List.mem_filter.mp this).2)
      · simp [hm]
    -- sum over the minimal `y`
    have hsum : sumList (ys.map fun y => if isMinB rb ys y = true then
          ext r (fib ρ y xs) * ext r (xs.filter fun z => decide (ρ z ≠ y)) else 0) ≤ ext r xs := by
      refine Nat.le_trans (sumList_map_le (g := fun y => sumList (xs.map fun a =>
        if (isMinB rb ys y && decide (ρ a = y)) = true then
          (if isMinB r xs a = true then ext r (del a xs) else 0) else 0)) ?_) ?_
      · intro y hy
        by_cases hm : isMinB rb ys y = true
        · rw [ite_pos' hm]
          refine Nat.le_trans (hblock y hy hm) (Nat.le_of_eq ?_)
          unfold fib
          rw [sumList_filter_ite]
          apply sumList_map_congr; intro a _; simp [hm]
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.zero_le]
      · rw [sumList_swap, ext_sum r hxne]
        apply sumList_map_le
        intro a _
        exact sumList_le_of_nodup (isMinB rb ys) (ρ a) _ ys hnd
    refine Nat.le_trans ?_ hsum
    rw [ext_sum rb hys, ← sumList_map_mul_left]
    apply sumList_map_le
    intro y hy
    by_cases hm : isMinB rb ys y = true
    · rw [ite_pos' hm, ite_pos' hm, Nat.pow_succ, Nat.mul_comm (c ^ n) c, Nat.mul_assoc]
      apply Nat.mul_le_mul (hfib y hy).2
      have hlen : (del y ys).length = n := by have := length_del hnd hy; omega
      refine ih (del y ys) _ hlen (del_nodup _ hnd) ?_ ?_
      · intro a ha
        have ha' := List.mem_filter.mp ha
        exact mem_del.mpr ⟨hxs a ha'.1, by simpa using ha'.2⟩
      · intro y' hy'
        have hne : y' ≠ y := (mem_del.mp hy').2
        have : fib ρ y' (xs.filter fun z => decide (ρ z ≠ y)) = fib ρ y' xs := by
          simp only [fib, List.filter_filter]
          apply List.filter_congr; intro z _
          by_cases e : ρ z = y'
          · simp [e, hne]
          · simp [e]
        rw [this]; exact hfib y' (mem_del.mp hy').1
    · simp [hm]

end Abstract2

/-! ## B. `linExtCount` as an abstract count

`Qr c d` says that cell `c` must be added before cell `d`: `c ≤ d` in
`V(S) × V(T)^op` (Lean's admissible sets are its down-sets). -/

theorem mem_remaining {S T : Tree} {A : List Cell} {c : Cell} :
    c ∈ remaining S T A ↔ c ∈ cells S T ∧ c ∉ A := by
  simp [remaining, List.mem_filter]

/-- Adding a remaining cell keeps admissibility iff it is minimal among the remaining cells. -/
theorem adm_cons_iff {S T : Tree} {A : List Cell} {p : Cell} (hA : Admissible S T A)
    (hp : p ∈ cells S T) :
    Admissible S T (p :: A) ↔ ∀ c ∈ remaining S T A, c ≠ p → Qr c p = false := by
  constructor
  · intro h c hc hne
    cases hq : Qr c p
    · rfl
    · exfalso
      simp only [Qr, Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hcc, hcA⟩ := mem_remaining.mp hc
      have hc' := mem_cells.mp hcc
      have h1 := h.down p List.mem_cons_self c.1 hc'.1 hq.1
      have h2 := h.up _ h1 c.2 hc'.2 hq.2
      rcases List.mem_cons.mp h2 with e | e
      · exact hne e
      · exact hcA e
  · intro h
    have hp' := mem_cells.mp hp
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with e | e
      · subst e; exact hp'
      · exact hA.sub q e
    · intro q hq s' hs' hpre
      rcases List.mem_cons.mp hq with e | e
      · subst e
        by_cases e1 : (s', q.2) = q
        · rw [e1]; exact List.mem_cons_self
        by_cases e2 : (s', q.2) ∈ A
        · exact List.mem_cons_of_mem _ e2
        exfalso
        have := h (s', q.2) (mem_remaining.mpr ⟨mem_cells.mpr ⟨hs', hp'.2⟩, e2⟩) e1
        simp [Qr, hpre] at this
      · exact List.mem_cons_of_mem _ (hA.down q e s' hs' hpre)
    · intro q hq t' ht' hpre
      rcases List.mem_cons.mp hq with e | e
      · subst e
        by_cases e1 : (q.1, t') = q
        · rw [e1]; exact List.mem_cons_self
        by_cases e2 : (q.1, t') ∈ A
        · exact List.mem_cons_of_mem _ e2
        exfalso
        have := h (q.1, t') (mem_remaining.mpr ⟨mem_cells.mpr ⟨hp'.1, ht'⟩, e2⟩) e1
        simp [Qr, hpre] at this
      · exact List.mem_cons_of_mem _ (hA.up q e t' ht' hpre)

theorem admissibleB_cons_eq {S T : Tree} {A : List Cell} {p : Cell} (hA : Admissible S T A)
    (hp : p ∈ cells S T) :
    admissibleB (vertices S) (vertices T) (p :: A) = isMinB Qr (remaining S T A) p := by
  apply Bool.eq_iff_iff.mpr
  rw [admissibleB_iff, isMinB_iff]
  exact adm_cons_iff hA hp

theorem linExtFrom_eq_ext (S T : Tree) (A : List Cell) (hA : Admissible S T A) :
    linExtFrom S T A = ext Qr (remaining S T A) := by
  refine linExtFrom_unique S T (Admissible S T) (fun A => ext Qr (remaining S T A)) ?_ ?_ A hA
  · intro A p _ _ h; exact admissibleB_iff.mp h
  · intro A hA
    rw [ext_eq]
    split
    · rfl
    · congr 1
      rw [List.filter_congr (q := isMinB Qr (remaining S T A)) (fun p hp =>
        admissibleB_cons_eq hA (mem_remaining.mp hp).1)]
      apply List.map_congr_left
      intro p _
      rw [remaining_cons]; rfl

/-- `e(S,T)` is the number of linear extensions of the cells under `Qr`. -/
theorem linExtCount_eq_ext (S T : Tree) : linExtCount S T = ext Qr (cells S T) := by
  rw [linExtCount, linExtFrom_eq_ext S T [] (admissible_nil S T)]
  congr 1
  exact List.filter_eq_self.mpr fun c _ => by simp

/-! ## G. Knuth's hook formula for `e(S, C)` -/

section Abstract4
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem del_append_left {y : α} {X Y : List α} (h : y ∉ X) : del y (X ++ Y) = X ++ del y Y := by
  simp only [del, List.filter_append]
  congr 1
  exact List.filter_eq_self.mpr fun x hx => by simp; intro e; subst e; exact h hx

/-- **Disjoint union**: if no relation links `X` and `Y`, the extensions of
`X ++ Y` are the shuffles of one of `X` and one of `Y`:
`e(X ⊔ Y) · |X|! · |Y|! = (|X| + |Y|)! · e(X) · e(Y)`. -/
theorem ext_append_indep (r : α → α → Bool) : ∀ (N : Nat) (X Y : List α),
    X.length + Y.length = N → X.Nodup → Y.Nodup → (∀ x ∈ X, x ∉ Y) →
    (∀ x ∈ X, ∀ y ∈ Y, r x y = false ∧ r y x = false) →
    ext r (X ++ Y) * (fact X.length * fact Y.length) =
      fact (X.length + Y.length) * (ext r X * ext r Y) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro X Y hN hX hY hdis hr
  by_cases hX0 : X = []
  · subst hX0; simp [ext_nil, fact, Nat.mul_comm]
  by_cases hY0 : Y = []
  · subst hY0; simp [ext_nil, fact, Nat.mul_comm]
  obtain ⟨p, hp⟩ : ∃ p, X.length = p + 1 := ⟨X.length - 1, by
    have := List.length_pos_iff.mpr hX0; omega⟩
  obtain ⟨q, hq⟩ : ∃ q, Y.length = q + 1 := ⟨Y.length - 1, by
    have := List.length_pos_iff.mpr hY0; omega⟩
  have hXY : X ++ Y ≠ [] := by simp [hX0]
  rw [ext_sum r hXY, List.map_append, sumList_append, Nat.add_mul, hp, hq]
  have hmX : ∀ x ∈ X, isMinB r (X ++ Y) x = isMinB r X x := by
    intro x hx
    apply Bool.eq_iff_iff.mpr
    simp only [isMinB_iff, List.mem_append]
    constructor
    · intro h z hz hne; exact h z (Or.inl hz) hne
    · intro h z hz hne
      rcases hz with hz | hz
      · exact h z hz hne
      · exact (hr x hx z hz).2
  have hmY : ∀ y ∈ Y, isMinB r (X ++ Y) y = isMinB r Y y := by
    intro y hy
    apply Bool.eq_iff_iff.mpr
    simp only [isMinB_iff, List.mem_append]
    constructor
    · intro h z hz hne; exact h z (Or.inr hz) hne
    · intro h z hz hne
      rcases hz with hz | hz
      · exact (hr z hz y hy).1
      · exact h z hz hne
  have h1 : sumList (X.map fun x => if isMinB r (X ++ Y) x = true then ext r (del x (X ++ Y)) else 0)
      * (fact (p + 1) * fact (q + 1)) = (p + 1) * fact (p + (q + 1)) * (ext r X * ext r Y) := by
    rw [← sumList_map_mul_right]
    rw [sumList_map_congr (g := fun x => (if isMinB r X x = true then ext r (del x X) else 0) *
      ((p + 1) * fact (p + (q + 1)) * ext r Y)) ?_]
    · rw [sumList_map_mul_right, ← ext_sum r hX0]; ac_rfl
    · intro x hx
      rw [hmX x hx, del_append_of_not_mem (hdis x hx)]
      by_cases hm : isMinB r X x = true
      · rw [ite_pos' hm, ite_pos' hm]
        have hl : (del x X).length = p := by have := length_del hX hx; omega
        have := ih _ (by omega) (del x X) Y rfl (del_nodup _ hX) hY
          (fun z hz => hdis z (mem_del.mp hz).1) (fun z hz w hw => hr z (mem_del.mp hz).1 w hw)
        rw [hl, hq] at this
        show ext r (del x X ++ Y) * ((p + 1) * fact p * fact (q + 1)) = _
        calc ext r (del x X ++ Y) * ((p + 1) * fact p * fact (q + 1))
            = (p + 1) * (ext r (del x X ++ Y) * (fact p * fact (q + 1))) := by ac_rfl
          _ = (p + 1) * (fact (p + (q + 1)) * (ext r (del x X) * ext r Y)) := by rw [this]
          _ = _ := by ac_rfl
      · simp [hm]
  have h2 : sumList (Y.map fun y => if isMinB r (X ++ Y) y = true then ext r (del y (X ++ Y)) else 0)
      * (fact (p + 1) * fact (q + 1)) = (q + 1) * fact (p + 1 + q) * (ext r X * ext r Y) := by
    rw [← sumList_map_mul_right]
    rw [sumList_map_congr (g := fun y => (if isMinB r Y y = true then ext r (del y Y) else 0) *
      ((q + 1) * fact (p + 1 + q) * ext r X)) ?_]
    · rw [sumList_map_mul_right, ← ext_sum r hY0]; ac_rfl
    · intro y hy
      have hyX : y ∉ X := fun h => hdis y h hy
      rw [hmY y hy, del_append_left hyX]
      by_cases hm : isMinB r Y y = true
      · rw [ite_pos' hm, ite_pos' hm]
        have hl : (del y Y).length = q := by have := length_del hY hy; omega
        have := ih _ (by omega) X (del y Y) rfl hX (del_nodup _ hY)
          (fun z hz hz' => hdis z hz (mem_del.mp hz').1) (fun z hz w hw => hr z hz w (mem_del.mp hw).1)
        rw [hl, hp] at this
        show ext r (X ++ del y Y) * (fact (p + 1) * ((q + 1) * fact q)) = _
        calc ext r (X ++ del y Y) * (fact (p + 1) * ((q + 1) * fact q))
            = (q + 1) * (ext r (X ++ del y Y) * (fact (p + 1) * fact q)) := by ac_rfl
          _ = (q + 1) * (fact (p + 1 + q) * (ext r X * ext r (del y Y))) := by rw [this]
          _ = _ := by ac_rfl
      · simp [hm]
  rw [h1, h2]
  have e1 : p + (q + 1) = p + q + 1 := by omega
  have e2 : p + 1 + q = p + q + 1 := by omega
  have e3 : p + 1 + (q + 1) = p + q + 1 + 1 := by omega
  rw [e1, e2, e3]
  show _ = (p + q + 1 + 1) * fact (p + q + 1) * _
  rw [← Nat.add_mul, ← Nat.add_mul]
  congr 2

end Abstract4

end Tree
end
