/-!
# Maximal chains of the shuffle lattice: the star against `L_2` (Lean 4 core, no Mathlib)

Self-contained. The definitions and lemmas in the first part are **copied
literally** from `ShuffleSemantics.lean` (`C`, `L` from `ShuffleFamilies.lean`;
`ShuffleSemantics.lean` itself copies from `ShuffleLattice.lean`): trees, `sumList`,
`sumList_append`, vertices as root paths, `Admissible`, `C`, `L`, `St`, cells,
`admissible_nil`, `remaining`, `remaining_lt` (with its two filter lemmas),
`admissibleB`, `admissibleB_iff`,
`linExtFrom`, `linExtCount`. The enclosing namespace is the same
(`ShuffleSemantics`); everything after the heading "New material" is new.

`linExtCount S T` counts the linear extensions of `V(S) × V(T)^op` (Lean's
admissible sets are down-closed in `S` and up-closed in `T`), which by
`maxChainCount_eq_linExtCount` (in `ShuffleSemantics.lean`) is the number of
maximal chains of the shuffle lattice, i.e. the paper's `e(S,T)`.
Note `L n` has `n + 1` vertices, so `L 1` is the paper's `L_2`.

Proved here (new):
* `linExtFrom_unique`: any function satisfying the defining recursion of
  `linExtFrom` on a class of admissible states closed under steps equals it;
* `E3_closed : E3 u v * 2^u = (2u+v)!`, `E2_back` (the "last element"
  recursion) and `E2_closed : E2 a 0 = 2^a (a!)^2`;
* `linExtFrom_St_L1`: for every admissible `A`, `linExtFrom (St a) (L 1) A`
  is the explicit `val a A` (an `E2`/`E3` value of the counts of `A`);
* **`linExtCount_St_L1 : linExtCount (St a) (L 1) = 2^a * (a! * a!)`**, i.e.
  `e(St_a, L_2) = 2^a (a!)^2` for every `a`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in `example`s.
-/

namespace ShuffleSemantics

inductive Tree where
  | node : List Tree → Tree

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs


theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- The vertices of a tree, as paths of child indices from the root. -/
def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)


abbrev Shuffle := List (Vertex × Vertex)

/-- `A ⊆ VS × VT`, down-closed in the first coordinate, up-closed in the second. -/
structure AdmissibleF (VS VT : List Vertex) (A : Shuffle) : Prop where
  sub  : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT
  down : ∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A
  up   : ∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A

/-- The admissible subsets of `V(S) × V(T)`: the "shuffles" of the lattice theorem. -/
def Admissible (S T : Tree) (A : Shuffle) : Prop :=
  AdmissibleF (vertices S) (vertices T) A


/-- The corolla / single vertex. -/
def C : Tree := node []

/-- The linear tree with `n+1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

/-- The star: a root with `m` vertices above it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

abbrev Cell := Vertex × Vertex

def pairs : List Vertex → List Vertex → List Cell
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => (s, t)) ++ pairs ss ts

theorem mem_pairs {ss ts : List Vertex} {p : Cell} :
    p ∈ pairs ss ts ↔ p.1 ∈ ss ∧ p.2 ∈ ts := by
  induction ss with
  | nil => simp [pairs]
  | cons s ss ih =>
    simp only [pairs, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
      · exact Or.inr ⟨h1, h2⟩

/-- All cells `V(S) × V(T)`: the top element of the lattice. -/
def cells (S T : Tree) : List Cell := pairs (vertices S) (vertices T)

theorem mem_cells {S T : Tree} {p : Cell} :
    p ∈ cells S T ↔ p.1 ∈ vertices S ∧ p.2 ∈ vertices T := mem_pairs


/-- The cells not yet in `A`. -/
def remaining (S T : Tree) (A : List Cell) : List Cell :=
  (cells S T).filter fun c => decide (c ∉ A)

theorem length_filter_mono {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (xs.filter f).length ≤ (xs.filter g).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := length_filter_mono f g h xs
    by_cases hf : f x = true
    · have hg := h x hf
      simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
    · by_cases hg : g x = true
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem length_filter_lt {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (∃ x ∈ xs, g x = true ∧ f x = false) →
      (xs.filter f).length < (xs.filter g).length
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: xs, ⟨y, hy, hgy, hfy⟩ => by
    rcases List.mem_cons.mp hy with hyx | hy
    · rw [hyx] at hgy hfy
      have hf : ¬ f x = true := by simp [hfy]
      simp only [List.filter_cons, hf, hgy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := length_filter_mono f g h xs; omega
    · have ih := length_filter_lt f g h xs ⟨y, hy, hgy, hfy⟩
      by_cases hf : f x = true
      · have hg := h x hf
        simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
      · by_cases hg : g x = true
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem remaining_lt {S T : Tree} {A : List Cell} {p : Cell} (hp : p ∈ cells S T) (hpA : p ∉ A) :
    (remaining S T (p :: A)).length < (remaining S T A).length :=
  length_filter_lt _ _
    (fun c hc => by
      simp only [decide_eq_true_iff] at hc ⊢
      exact fun h => hc (List.mem_cons_of_mem _ h))
    (cells S T) ⟨p, hp, by simp [hpA], by simp⟩
/-! ### Computable counts -/

/-- Decidable admissibility. -/
def admissibleB (VS VT : List Vertex) (A : Shuffle) : Bool :=
  A.all (fun p => decide (p.1 ∈ VS ∧ p.2 ∈ VT)) &&
  A.all (fun p => VS.all fun s' => decide (s' <+: p.1 → (s', p.2) ∈ A)) &&
  A.all (fun p => VT.all fun t' => decide (p.2 <+: t' → (p.1, t') ∈ A))

theorem admissibleB_iff {VS VT : List Vertex} {A : Shuffle} :
    admissibleB VS VT A = true ↔ AdmissibleF VS VT A := by
  simp only [admissibleB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Number of linear extensions extending the admissible set `A` of already
placed cells, by adding one admissible cell at a time (= number of maximal
chains from `A` to ⊤, by `covers_iff`). -/
def linExtFrom (S T : Tree) (A : List Cell) : Nat :=
  if remaining S T A = [] then 1 else
  sumList (((remaining S T A).filter fun p => admissibleB (vertices S) (vertices T) (p :: A)).attach.map
    fun x => linExtFrom S T (x.1 :: A))
termination_by (remaining S T A).length
decreasing_by
  have hp' := List.mem_filter.mp x.2
  have hpr := List.mem_filter.mp hp'.1
  exact remaining_lt hpr.1 (by simpa using hpr.2)

/-- The number of linear extensions of `V(S) × V(T)^op` = maximal chains of
the shuffle lattice. -/
def linExtCount (S T : Tree) : Nat := linExtFrom S T []

theorem admissible_nil (S T : Tree) : Admissible S T [] where
  sub := fun _ hp => absurd hp List.not_mem_nil
  down := fun _ hp => absurd hp List.not_mem_nil
  up := fun _ hp => absurd hp List.not_mem_nil




/-! # New material -/

/-! ## A. Arithmetic -/

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Forward count of the linear extensions of `u` disjoint 2-chains and `v`
isolated points (the next element is a bottom of a 2-chain, `u` choices, or an
isolated point, `v` choices). -/
def E3 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, v + 1 => (v + 1) * E3 0 v
  | u + 1, 0 => (u + 1) * E3 u 1
  | u + 1, v + 1 => (u + 1) * E3 u (v + 2) + (v + 1) * E3 (u + 1) v
termination_by u v => (u, v)

/-- Forward count for the poset `{ρ} ∪ (u 2-chains) ∪ (w points)` in which `ρ`
lies below the top of every 2-chain and below every point. -/
def E2 : Nat → Nat → Nat
  | 0, w => E3 0 w
  | u + 1, w => E3 (u + 1) w + (u + 1) * E2 u (w + 1)

/-- `E3 u v = (2u+v)!/2^u`. -/
theorem E3_closed : ∀ u v, E3 u v * 2 ^ u = fact (2 * u + v)
  | 0, 0 => by simp [E3, fact]
  | 0, v + 1 => by
    have ih := E3_closed 0 v
    simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add] at ih ⊢
    rw [E3, fact, ih]
  | u + 1, 0 => by
    have ih := E3_closed u 1
    rw [E3, show 2 * (u + 1) + 0 = (2 * u + 1) + 1 by omega, fact, ← ih, Nat.pow_succ]
    grind
  | u + 1, v + 1 => by
    have ih1 := E3_closed u (v + 2)
    have ih2 := E3_closed (u + 1) v
    rw [E3, show 2 * (u + 1) + (v + 1) = (2 * u + v + 2) + 1 by omega, fact]
    rw [show 2 * (u + 1) + v = 2 * u + v + 2 by omega] at ih2
    rw [show 2 * u + (v + 2) = 2 * u + v + 2 by omega] at ih1
    rw [Nat.pow_succ] at ih2 ⊢
    grind
termination_by u v => (u, v)

theorem E3_pos (u v : Nat) : 0 < E3 u v := by
  have h := E3_closed u v
  have h1 := fact_pos (2 * u + v)
  rw [← h] at h1
  exact Nat.pos_of_mul_pos_right h1

theorem eq_of_mul_pow {x y u : Nat} (h : x * 2 ^ u = y * 2 ^ u) : x = y :=
  Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u) h

/-- Backward recursion for `E3`, adding one point. -/
theorem E3_succ_right (u v : Nat) : E3 u (v + 1) = (2 * u + v + 1) * E3 u v := by
  apply eq_of_mul_pow (u := u)
  rw [E3_closed, Nat.mul_assoc, E3_closed, show 2 * u + (v + 1) = (2 * u + v) + 1 by omega, fact]

/-- Backward recursions for `E3` (the last element is a point or the top of a
2-chain whose bottom can be anywhere). -/
theorem E3_back0 (u : Nat) : E3 (u + 1) 0 = (u + 1) * (2 * u + 1) * E3 u 0 := by
  rw [E3, E3_succ_right, Nat.mul_assoc]

theorem E3_back (u v : Nat) :
    E3 (u + 1) (v + 1) = (v + 1) * E3 (u + 1) v + (u + 1) * (2 * u + v + 2) * E3 u (v + 1) := by
  rw [E3, E3_succ_right u (v + 1), show 2 * u + (v + 1) + 1 = 2 * u + v + 2 by omega]
  grind

/-- The "last element" recursion for `E2` (the last element is the top of a
2-chain, whose bottom can be anywhere, or a point). -/
theorem E2_back : ∀ u, E2 (u + 1) 0 = (u + 1) * (2 * u + 2) * E2 u 0 ∧
    ∀ w, E2 (u + 1) (w + 1) = (w + 1) * E2 (u + 1) w + (u + 1) * (2 * u + w + 3) * E2 u (w + 1)
  | 0 => by
    refine ⟨?_, fun w => ?_⟩
    · simp only [E2]
      have := E3_back0 0; have := E3_succ_right 0 0; grind
    · simp only [E2]
      have := E3_back 0 w; have := E3_succ_right 0 (w + 1); have := E3_succ_right 0 w; grind
  | u + 1 => by
    obtain ⟨-, ih⟩ := E2_back u
    refine ⟨?_, fun w => ?_⟩
    · have h1 := ih 0
      have hX : E2 (u + 1) 0 = E3 (u + 1) 0 + (u + 1) * E2 u 1 := rfl
      have hL : E2 (u + 2) 0 = E3 (u + 2) 0 + (u + 2) * E2 (u + 1) 1 := rfl
      have hb : E3 (u + 2) 0 = (u + 2) * (2 * u + 3) * E3 (u + 1) 0 := E3_back0 (u + 1)
      rw [hL, h1]
      clear ih h1 hL
      grind
    · have h1 := ih (w + 1)
      have hX : E2 (u + 1) (w + 1) = E3 (u + 1) (w + 1) + (u + 1) * E2 u (w + 2) := rfl
      have hL : E2 (u + 2) (w + 1) = E3 (u + 2) (w + 1) + (u + 2) * E2 (u + 1) (w + 2) := rfl
      have hR : E2 (u + 2) w = E3 (u + 2) w + (u + 2) * E2 (u + 1) (w + 1) := rfl
      have hb := E3_back (u + 1) w
      rw [hL, hR, h1]
      clear ih h1 hL hR
      grind

/-- `E2 a 0 = 2^a (a!)^2`. -/
theorem E2_closed : ∀ a, E2 a 0 = 2 ^ a * (fact a * fact a)
  | 0 => by simp [E2, E3, fact]
  | a + 1 => by
    rw [(E2_back a).1, E2_closed a, Nat.pow_succ, fact]
    grind

/-! ## B. Uniqueness for the recursion of `linExtFrom` -/

/-- Any function `F` satisfying the defining recursion of `linExtFrom` on a class
of states `P` closed under the admissible steps agrees with `linExtFrom` there. -/
theorem linExtFrom_unique (S T : Tree) (P : List Cell → Prop) (F : List Cell → Nat)
    (hstep : ∀ A p, P A → p ∈ remaining S T A →
      admissibleB (vertices S) (vertices T) (p :: A) = true → P (p :: A))
    (hrec : ∀ A, P A → F A = if remaining S T A = [] then 1 else
      sumList (((remaining S T A).filter fun p => admissibleB (vertices S) (vertices T) (p :: A)).map
        fun p => F (p :: A))) :
    ∀ A, P A → linExtFrom S T A = F A := by
  intro A hA
  induction h : (remaining S T A).length using Nat.strongRecOn generalizing A with
  | _ n ih =>
    rw [linExtFrom, hrec A hA]
    split
    · rfl
    · congr 1
      rw [← List.attach_map_val (f := fun p => F (p :: A))]
      apply List.map_congr_left
      intro x _
      have hx := List.mem_filter.mp x.2
      have hr := List.mem_filter.mp hx.1
      have hlt := remaining_lt (S := S) (T := T) (A := A) hr.1 (by simpa using hr.2)
      exact ih _ (h ▸ hlt) (x.1 :: A) (hstep A x.1 hA hx.1 hx.2) rfl

/-! ## C. The star `St a` against `L 1` (the paper's `L_2`) -/

theorem vertices_C : vertices (node []) = [[]] := by rw [vertices]; rfl

theorem withIdx_rep : ∀ (i a : Nat),
    withIdx i ((List.replicate a (node [])).map vertices) = (List.range' i a).map fun j => [j]
  | _, 0 => rfl
  | i, a + 1 => by
    rw [List.replicate_succ, List.map_cons, withIdx, withIdx_rep (i + 1) a, List.range'_succ,
      vertices_C]
    rfl

theorem vertices_St (a : Nat) : vertices (St a) = [] :: (List.range a).map fun i => [i] := by
  rw [St, vertices, withIdx_rep 0 a, List.range_eq_range']

theorem vertices_L1 : vertices (L 1) = [[], [0]] := by
  show vertices (node [node []]) = _
  rw [vertices]; simp [vertices_C, withIdx]

theorem mem_vertices_St {a : Nat} {s : Vertex} :
    s ∈ vertices (St a) ↔ s = [] ∨ ∃ i, i < a ∧ s = [i] := by
  rw [vertices_St]
  simp only [List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, rfl⟩

theorem prefix_singleton {s : Vertex} {i : Nat} : s <+: [i] ↔ s = [] ∨ s = [i] := by
  rw [List.prefix_cons_iff]
  constructor
  · rintro (h | ⟨t, rfl, ht⟩)
    · exact Or.inl h
    · rw [List.prefix_nil.mp ht]; exact Or.inr rfl
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨[], rfl, List.nil_prefix⟩

/-- The four kinds of cells (Lean orientation: admissible sets are down-closed in
`S`, up-closed in `T`, so `r1` comes first). -/
def r1 : Cell := ([], [0])
def r2 : Cell := ([], [])
def x1 (i : Nat) : Cell := ([i], [0])
def x2 (i : Nat) : Cell := ([i], [])

/-- Admissibility of `p :: A`, for admissible `A`, only needs checking at `p`. -/
theorem admissible_cons_iff {S T : Tree} {A : Shuffle} {p : Cell} (hA : Admissible S T A) :
    Admissible S T (p :: A) ↔ (p.1 ∈ vertices S ∧ p.2 ∈ vertices T) ∧
      (∀ s' ∈ vertices S, s' <+: p.1 → (s', p.2) ∈ p :: A) ∧
      (∀ t' ∈ vertices T, p.2 <+: t' → (p.1, t') ∈ p :: A) := by
  constructor
  · intro h
    exact ⟨h.sub p List.mem_cons_self, h.down p List.mem_cons_self, h.up p List.mem_cons_self⟩
  · rintro ⟨hs, hd, hu⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hs
      · exact hA.sub q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hd
      · exact fun s' hs' hp => List.mem_cons_of_mem _ (hA.down q hq s' hs' hp)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hu
      · exact fun t' ht' hp => List.mem_cons_of_mem _ (hA.up q hq t' ht' hp)

section star
variable {a : Nat}

abbrev Adm (a : Nat) (A : Shuffle) : Prop := Admissible (St a) (L 1) A

theorem mem_vertices_L1 {t : Vertex} : t ∈ vertices (L 1) ↔ t = [] ∨ t = [0] := by
  rw [vertices_L1]; simp

theorem r1_mem_of_mem {A : Shuffle} (hA : Adm a A) {p : Cell} (hp : p ∈ A) : r1 ∈ A := by
  obtain ⟨_, ht⟩ := hA.sub p hp
  have h1 := hA.down p hp [] (mem_vertices_St.mpr (Or.inl rfl)) List.nil_prefix
  have h2 := hA.up _ h1 [0] (mem_vertices_L1.mpr (Or.inr rfl)) (by
    rcases mem_vertices_L1.mp ht with h | h <;> rw [h]
    · exact List.nil_prefix
    · exact List.prefix_refl _)
  exact h2

theorem r2_mem_of_x2 {A : Shuffle} (hA : Adm a A) {i : Nat} (h : x2 i ∈ A) : r2 ∈ A :=
  hA.down _ h [] (mem_vertices_St.mpr (Or.inl rfl)) List.nil_prefix

theorem x1_mem_of_x2 {A : Shuffle} (hA : Adm a A) {i : Nat} (h : x2 i ∈ A) : x1 i ∈ A :=
  hA.up _ h [0] (mem_vertices_L1.mpr (Or.inr rfl)) List.nil_prefix

theorem adm_r1 {A : Shuffle} (hA : Adm a A) : Adm a (r1 :: A) := by
  dsimp only [Adm]; rw [admissible_cons_iff hA]
  refine ⟨⟨mem_vertices_St.mpr (Or.inl rfl), mem_vertices_L1.mpr (Or.inr rfl)⟩, ?_, ?_⟩
  · intro s' _ hp
    rw [show r1.1 = [] from rfl, List.prefix_nil] at hp
    rw [hp]; exact List.mem_cons_self
  · intro t' ht' hp
    rcases mem_vertices_L1.mp ht' with rfl | rfl
    · exact absurd (List.prefix_nil.mp hp) (by simp [r1])
    · exact List.mem_cons_self

theorem adm_r2 {A : Shuffle} (hA : Adm a A) : Adm a (r2 :: A) ↔ r1 ∈ A := by
  dsimp only [Adm]; rw [admissible_cons_iff hA]
  constructor
  · rintro ⟨_, _, hu⟩
    have := hu [0] (mem_vertices_L1.mpr (Or.inr rfl)) List.nil_prefix
    rcases List.mem_cons.mp this with h | h
    · simp [r2] at h
    · exact h
  · intro h1
    refine ⟨⟨mem_vertices_St.mpr (Or.inl rfl), mem_vertices_L1.mpr (Or.inl rfl)⟩, ?_, ?_⟩
    · intro s' _ hp
      rw [show r2.1 = [] from rfl, List.prefix_nil] at hp
      rw [hp]; exact List.mem_cons_self
    · intro t' ht' _
      rcases mem_vertices_L1.mp ht' with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h1

theorem adm_x1 {A : Shuffle} (hA : Adm a A) {i : Nat} (hi : i < a) :
    Adm a (x1 i :: A) ↔ r1 ∈ A := by
  dsimp only [Adm]; rw [admissible_cons_iff hA]
  constructor
  · rintro ⟨_, hd, _⟩
    have := hd [] (mem_vertices_St.mpr (Or.inl rfl)) List.nil_prefix
    rcases List.mem_cons.mp this with h | h
    · simp [x1] at h
    · exact h
  · intro h1
    refine ⟨⟨mem_vertices_St.mpr (Or.inr ⟨i, hi, rfl⟩), mem_vertices_L1.mpr (Or.inr rfl)⟩, ?_, ?_⟩
    · intro s' _ hp
      rcases prefix_singleton.mp hp with rfl | rfl
      · exact List.mem_cons_of_mem _ h1
      · exact List.mem_cons_self
    · intro t' ht' hp
      rcases mem_vertices_L1.mp ht' with rfl | rfl
      · exact absurd (List.prefix_nil.mp hp) (by simp [x1])
      · exact List.mem_cons_self

theorem adm_x2 {A : Shuffle} (hA : Adm a A) {i : Nat} (hi : i < a) :
    Adm a (x2 i :: A) ↔ r2 ∈ A ∧ x1 i ∈ A := by
  dsimp only [Adm]; rw [admissible_cons_iff hA]
  constructor
  · rintro ⟨_, hd, hu⟩
    have h2 := hd [] (mem_vertices_St.mpr (Or.inl rfl)) List.nil_prefix
    have h3 := hu [0] (mem_vertices_L1.mpr (Or.inr rfl)) List.nil_prefix
    rcases List.mem_cons.mp h2 with h | h
    · simp [x2] at h
    rcases List.mem_cons.mp h3 with h' | h'
    · simp [x2] at h'
    exact ⟨h, h'⟩
  · rintro ⟨h2, h3⟩
    refine ⟨⟨mem_vertices_St.mpr (Or.inr ⟨i, hi, rfl⟩), mem_vertices_L1.mpr (Or.inl rfl)⟩, ?_, ?_⟩
    · intro s' _ hp
      rcases prefix_singleton.mp hp with rfl | rfl
      · exact List.mem_cons_of_mem _ h2
      · exact List.mem_cons_self
    · intro t' ht' _
      rcases mem_vertices_L1.mp ht' with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h3

end star

/-! ### Counting over `range` -/

/-- `Σ_{i<n} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumList_map_range (f : Nat → Nat) : ∀ n, sumList ((List.range n).map f) = sumRange f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumList_append, sumList_map_range f n]
    simp [sumList, sumRange]

theorem sumRange_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by simp only [sumRange, sumRange_add f g n]; omega

/-- Number of `i < n` with `P i`. -/
def cnt (P : Nat → Prop) [DecidablePred P] (n : Nat) : Nat :=
  sumRange (fun i => if P i then 1 else 0) n

theorem cnt_congr {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] (n : Nat)
    (h : ∀ i, i < n → (P i ↔ Q i)) : cnt P n = cnt Q n :=
  sumRange_congr n fun i hi => by
    by_cases hp : P i
    · rw [ite_eq_left hp, ite_eq_left ((h i hi).mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hq => hp ((h i hi).mpr hq))]

theorem sumRange_ite (P : Nat → Prop) [DecidablePred P] (c : Nat) :
    ∀ n, sumRange (fun i => if P i then c else 0) n = c * cnt P n
  | 0 => rfl
  | n + 1 => by
    simp only [cnt, sumRange] at *
    rw [sumRange_ite P c n]
    unfold cnt
    by_cases h : P n <;> simp [h, Nat.mul_add]

theorem cnt_add_not (P : Nat → Prop) [DecidablePred P] :
    ∀ n, cnt P n + cnt (fun i => ¬ P i) n = n
  | 0 => rfl
  | n + 1 => by
    have ih := cnt_add_not P n
    simp only [cnt, sumRange] at *
    by_cases h : P n
    · rw [ite_eq_left h, ite_eq_right (fun h' => h' h)]; omega
    · rw [ite_eq_right h, ite_eq_left h]; omega

theorem cnt_le (P : Nat → Prop) [DecidablePred P] (n : Nat) : cnt P n ≤ n := by
  have := cnt_add_not P n; omega

theorem cnt_not (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    cnt (fun i => ¬ P i) n = n - cnt P n := by
  have := cnt_add_not P n; omega

theorem cnt_eq_zero (P : Nat → Prop) [DecidablePred P] :
    ∀ n, (∀ i, i < n → ¬ P i) → cnt P n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cnt, sumRange] at *
    rw [ite_eq_right (h n (by omega))]
    exact cnt_eq_zero P n (fun i hi => h i (by omega))

theorem cnt_full (P : Nat → Prop) [DecidablePred P] (n : Nat) (h : cnt P n = n) :
    ∀ i, i < n → P i := by
  intro i hi
  apply Classical.byContradiction
  intro hP
  have h1 := cnt_add_not P n
  have h2 : cnt (fun i => ¬ P i) n ≠ 0 := by
    clear h1 h
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [cnt, sumRange] at *
      by_cases hin : i = n
      · subst hin; rw [ite_eq_left hP]; omega
      · have := ih (by omega); omega
  omega

theorem cnt_or_eq (P : Nat → Prop) [DecidablePred P] {i : Nat} (hP : ¬ P i) :
    ∀ n, i < n → cnt (fun j => j = i ∨ P j) n = cnt P n + 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [cnt, sumRange]
    by_cases hin : i = n
    · subst hin
      have : cnt (fun j => j = i ∨ P j) i = cnt P i :=
        cnt_congr i (fun j hj => ⟨fun h => h.resolve_left (by omega), Or.inr⟩)
      unfold cnt at this
      rw [this, ite_eq_left (Or.inl rfl), ite_eq_right hP]
    · have ih := cnt_or_eq P hP n (by omega)
      unfold cnt at ih
      rw [ih]
      by_cases hPn : P n
      · rw [ite_eq_left (Or.inr hPn), ite_eq_left hPn]
      · rw [ite_eq_right (by rintro (h | h); exact hin h.symm; exact hPn h), ite_eq_right hPn]

theorem cnt_diff (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    ∀ n, (∀ i, i < n → Q i → P i) → cnt (fun i => P i ∧ ¬ Q i) n + cnt Q n = cnt P n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := cnt_diff P Q n (fun i hi => h i (by omega))
    simp only [cnt, sumRange] at *
    by_cases hq : Q n
    · have hp := h n (by omega) hq
      simp [hq, hp]; omega
    · by_cases hp : P n <;> simp [hq, hp] <;> omega

/-! ### Sums over the cells -/

theorem sumList_pairs (f : Cell → Nat) : ∀ ss ts : List Vertex,
    sumList ((pairs ss ts).map f) = sumList (ss.map fun s => sumList (ts.map fun t => f (s, t)))
  | [], _ => rfl
  | s :: ss, ts => by
    rw [pairs, List.map_append, sumList_append, List.map_map, sumList_pairs f ss ts]
    rfl

theorem sumList_cells_St (a : Nat) (f : Cell → Nat) :
    sumList ((cells (St a) (L 1)).map f) =
      f r2 + f r1 + sumRange (fun i => f (x2 i) + f (x1 i)) a := by
  rw [cells, sumList_pairs, vertices_St, vertices_L1, List.map_cons, List.map_map]
  simp only [sumList]
  rw [← sumList_map_range]
  simp [r1, r2, x1, x2, Function.comp_def, Nat.add_assoc, sumList]

theorem sumList_filter_map {α : Type} (q : α → Bool) (g : α → Nat) :
    ∀ l : List α, sumList ((l.filter q).map g) = sumList (l.map fun x => if q x then g x else 0)
  | [] => rfl
  | x :: l => by
    by_cases hq : q x = true
    · simp [hq, sumList, sumList_filter_map q g l]
    · simp [hq, sumList, sumList_filter_map q g l]

theorem mem_cells_St {a : Nat} {c : Cell} :
    c ∈ cells (St a) (L 1) ↔ c = r1 ∨ c = r2 ∨ ∃ i, i < a ∧ (c = x1 i ∨ c = x2 i) := by
  rw [mem_cells, mem_vertices_St, mem_vertices_L1]
  obtain ⟨s, t⟩ := c
  simp only [r1, r2, x1, x2, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | ⟨i, hi, rfl⟩, rfl | rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr ⟨i, hi, rfl⟩, Or.inr rfl⟩
    · exact ⟨Or.inr ⟨i, hi, rfl⟩, Or.inl rfl⟩

theorem remaining_eq_nil_iff {S T : Tree} {A : List Cell} :
    remaining S T A = [] ↔ ∀ c ∈ cells S T, c ∈ A := by
  rw [remaining, List.filter_eq_nil_iff]
  simp

/-! ### The state of an admissible set and its value -/

/-- Number of `i < a` with `x1 i ∈ A`, resp. `x2 i ∈ A`. -/
def k1 (a : Nat) (A : Shuffle) : Nat := cnt (fun i => x1 i ∈ A) a
def k2 (a : Nat) (A : Shuffle) : Nat := cnt (fun i => x2 i ∈ A) a

/-- The predicted number of linear extensions above `A`. -/
def val (a : Nat) (A : Shuffle) : Nat :=
  if r1 ∈ A then
    (if r2 ∈ A then E3 (a - k1 a A) (k1 a A - k2 a A) else E2 (a - k1 a A) (k1 a A))
  else E2 a 0

theorem k1_cons_x1 {a i : Nat} {A : Shuffle} (hi : i < a) (hx : x1 i ∉ A) :
    k1 a (x1 i :: A) = k1 a A + 1 := by
  unfold k1
  rw [← cnt_or_eq (fun j => x1 j ∈ A) hx a hi]
  exact cnt_congr a (fun j _ => by simp [x1])

theorem k1_cons_other {a : Nat} {A : Shuffle} {c : Cell} (hc : ∀ j, x1 j ≠ c) :
    k1 a (c :: A) = k1 a A :=
  cnt_congr a (fun j _ => by simp [hc j])

theorem k2_cons_x2 {a i : Nat} {A : Shuffle} (hi : i < a) (hx : x2 i ∉ A) :
    k2 a (x2 i :: A) = k2 a A + 1 := by
  unfold k2
  rw [← cnt_or_eq (fun j => x2 j ∈ A) hx a hi]
  exact cnt_congr a (fun j _ => by simp [x2])

theorem k2_cons_other {a : Nat} {A : Shuffle} {c : Cell} (hc : ∀ j, x2 j ≠ c) :
    k2 a (c :: A) = k2 a A :=
  cnt_congr a (fun j _ => by simp [hc j])

theorem k2_le_k1 {a : Nat} {A : Shuffle} (hA : Adm a A) :
    cnt (fun i => x1 i ∈ A ∧ ¬ x2 i ∈ A) a + k2 a A = k1 a A :=
  cnt_diff _ _ a (fun _ _ h => x1_mem_of_x2 hA h)

theorem E3_fwd (u v : Nat) (h : ¬ (u = 0 ∧ v = 0)) :
    E3 u v = u * E3 (u - 1) (v + 1) + v * E3 u (v - 1) := by
  match u, v with
  | 0, 0 => exact absurd ⟨rfl, rfl⟩ h
  | 0, v + 1 => simp [E3]
  | u + 1, 0 => simp [E3]
  | u + 1, v + 1 => simp [E3]

theorem not_mem_cons_of {c p : Cell} {A : Shuffle} (hne : c ≠ p) (h : c ∉ A) : c ∉ p :: A :=
  fun hm => (List.mem_cons.mp hm).elim hne h

/-- The step test of `linExtFrom`, read through the admissibility criterion. -/
theorem step_ite {a : Nat} {A : Shuffle} {c : Cell} {R : Prop} [Decidable R]
    (h : Adm a (c :: A) ↔ R) (v : Nat) :
    (if (admissibleB (vertices (St a)) (vertices (L 1)) (c :: A) && decide (c ∉ A)) = true
      then v else 0) = if R ∧ c ∉ A then v else 0 := by
  have key : ((admissibleB (vertices (St a)) (vertices (L 1)) (c :: A) && decide (c ∉ A)) = true)
      ↔ (R ∧ c ∉ A) := by
    rw [Bool.and_eq_true, admissibleB_iff, decide_eq_true_iff]
    exact and_congr_left' h
  by_cases h1 : R ∧ c ∉ A
  · rw [ite_eq_left (key.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 (key.mp h)), ite_eq_right h1]

/-- `val` satisfies the recursion of `linExtFrom`. -/
theorem val_rec {a : Nat} {A : Shuffle} (hA : Adm a A) :
    val a A = if remaining (St a) (L 1) A = [] then 1 else
      sumList (((remaining (St a) (L 1) A).filter fun p =>
        admissibleB (vertices (St a)) (vertices (L 1)) (p :: A)).map fun p => val a (p :: A)) := by
  split
  · rename_i hnil
    have hall := remaining_eq_nil_iff.mp hnil
    have h1 : r1 ∈ A := hall _ (mem_cells_St.mpr (Or.inl rfl))
    have h2 : r2 ∈ A := hall _ (mem_cells_St.mpr (Or.inr (Or.inl rfl)))
    have hk1 : k1 a A = a := by
      have := cnt_add_not (fun i => x1 i ∈ A) a
      rw [cnt_eq_zero (fun i => ¬ x1 i ∈ A) a (fun i hi h => h (hall _ (mem_cells_St.mpr
        (Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩)))))] at this
      exact this
    have hk2 : k2 a A = a := by
      have := cnt_add_not (fun i => x2 i ∈ A) a
      rw [cnt_eq_zero (fun i => ¬ x2 i ∈ A) a (fun i hi h => h (hall _ (mem_cells_St.mpr
        (Or.inr (Or.inr ⟨i, hi, Or.inr rfl⟩)))))] at this
      exact this
    rw [val, ite_eq_left h1, ite_eq_left h2, hk1, hk2, Nat.sub_self]
    simp [E3]
  · rename_i hne
    rw [remaining, List.filter_filter, sumList_filter_map, sumList_cells_St,
      step_ite (adm_r2 hA), step_ite (iff_true_intro (adm_r1 hA))]
    rw [sumRange_congr a (g := fun i =>
      (if (r2 ∈ A ∧ x1 i ∈ A) ∧ x2 i ∉ A then val a (x2 i :: A) else 0) +
      (if r1 ∈ A ∧ x1 i ∉ A then val a (x1 i :: A) else 0))
      (fun i hi => by rw [step_ite (adm_x2 hA hi), step_ite (adm_x1 hA hi)]),
      sumRange_add]
    by_cases h1 : r1 ∈ A
    · by_cases h2 : r2 ∈ A
      · -- both roots placed: a pending top `x2 i` or a fresh bottom `x1 i`
        have e2 : sumRange (fun i => if (r2 ∈ A ∧ x1 i ∈ A) ∧ x2 i ∉ A then val a (x2 i :: A) else 0) a
            = E3 (a - k1 a A) (k1 a A - (k2 a A + 1)) * cnt (fun i => x1 i ∈ A ∧ ¬ x2 i ∈ A) a := by
          rw [← sumRange_ite]
          apply sumRange_congr a
          intro i hi
          by_cases hc : x1 i ∈ A ∧ ¬ x2 i ∈ A
          · rw [ite_eq_left ⟨⟨h2, hc.1⟩, hc.2⟩, ite_eq_left hc, val, ite_eq_left (List.mem_cons_of_mem _ h1),
              ite_eq_left (List.mem_cons_of_mem _ h2), k2_cons_x2 hi hc.2,
              k1_cons_other (fun j => by simp [x1, x2])]
          · rw [ite_eq_right (fun h => hc ⟨h.1.2, h.2⟩), ite_eq_right hc]
        have e1 : sumRange (fun i => if r1 ∈ A ∧ x1 i ∉ A then val a (x1 i :: A) else 0) a
            = E3 (a - (k1 a A + 1)) (k1 a A + 1 - k2 a A) * cnt (fun i => ¬ x1 i ∈ A) a := by
          rw [← sumRange_ite]
          apply sumRange_congr a
          intro i hi
          by_cases hc : x1 i ∈ A
          · rw [ite_eq_right (fun h => h.2 hc), ite_eq_right (fun h => h hc)]
          · rw [ite_eq_left ⟨h1, hc⟩, ite_eq_left hc, val, ite_eq_left (List.mem_cons_of_mem _ h1),
              ite_eq_left (List.mem_cons_of_mem _ h2), k1_cons_x1 hi hc,
              k2_cons_other (fun j => by simp [x1, x2])]
        rw [e1, e2, cnt_not]
        have hd := k2_le_k1 hA
        have hle := cnt_le (fun i => x1 i ∈ A) a
        have hall : a - k1 a A = 0 → k1 a A - k2 a A = 0 → False := by
          intro ha hk
          apply hne
          apply remaining_eq_nil_iff.mpr
          have l1 := cnt_le (fun i => x1 i ∈ A) a
          have l2 := cnt_le (fun i => x2 i ∈ A) a
          unfold k1 at ha hk; unfold k2 at hk
          have f1 := cnt_full (fun i => x1 i ∈ A) a (by omega)
          have f2 := cnt_full (fun i => x2 i ∈ A) a (by omega)
          intro c hc
          rcases mem_cells_St.mp hc with rfl | rfl | ⟨i, hi, rfl | rfl⟩
          · exact h1
          · exact h2
          · exact f1 i hi
          · exact f2 i hi
        rw [ite_eq_right (by simp [h2]), ite_eq_right (by simp [h1]), val, ite_eq_left h1, ite_eq_left h2]
        unfold k1 at *; unfold k2 at *
        generalize cnt (fun i => x1 i ∈ A ∧ ¬ x2 i ∈ A) a = d at *
        generalize cnt (fun i => x1 i ∈ A) a = m at *
        generalize cnt (fun i => x2 i ∈ A) a = k at *
        rw [E3_fwd (a - m) (m - k) (fun h => hall h.1 h.2)]
        rw [show a - m - 1 = a - (m + 1) by omega, show m - k + 1 = m + 1 - k by omega,
          show m - k - 1 = m - (k + 1) by omega, show d = m - k by omega]
        grind
      · -- `r1` placed, `r2` not: `r2` or a fresh bottom `x1 i`
        have hk2 : k2 a A = 0 := cnt_eq_zero _ a (fun i _ h => h2 (r2_mem_of_x2 hA h))
        have e2 : sumRange (fun i => if (r2 ∈ A ∧ x1 i ∈ A) ∧ x2 i ∉ A then val a (x2 i :: A) else 0) a
            = 0 * cnt (fun _ => False) a := by
          rw [← sumRange_ite]
          exact sumRange_congr a (fun i _ => by rw [ite_eq_right (fun h => h2 h.1.1), ite_eq_right id])
        have e1 : sumRange (fun i => if r1 ∈ A ∧ x1 i ∉ A then val a (x1 i :: A) else 0) a
            = E2 (a - (k1 a A + 1)) (k1 a A + 1) * cnt (fun i => ¬ x1 i ∈ A) a := by
          rw [← sumRange_ite]
          apply sumRange_congr a
          intro i hi
          by_cases hc : x1 i ∈ A
          · rw [ite_eq_right (fun h => h.2 hc), ite_eq_right (fun h => h hc)]
          · rw [ite_eq_left ⟨h1, hc⟩, ite_eq_left hc, val, ite_eq_left (List.mem_cons_of_mem _ h1),
              ite_eq_right (not_mem_cons_of (by simp [x1, r2]) h2), k1_cons_x1 hi hc]
        rw [e1, e2, cnt_not, ite_eq_left ⟨h1, h2⟩, ite_eq_right (by simp [h1]), val, ite_eq_left h1,
          ite_eq_right h2, val, ite_eq_left (List.mem_cons_of_mem _ h1), ite_eq_left List.mem_cons_self,
          k1_cons_other (fun j => by simp [x1, r2]), k2_cons_other (fun j => by simp [x2, r2]), hk2]
        have hle := cnt_le (fun i => x1 i ∈ A) a
        unfold k1
        generalize cnt (fun i => x1 i ∈ A) a = m at *
        rcases Nat.eq_zero_or_pos (a - m) with h0 | hpos
        · rw [h0, show a - (m + 1) = 0 by omega]; simp [E2]
        · obtain ⟨u, hu⟩ : ∃ u, a - m = u + 1 := ⟨a - m - 1, by omega⟩
          rw [hu, show a - (m + 1) = u by omega, E2]
          grind
    · -- nothing placed: only `r1`
      have hnone : ∀ p, p ∉ A := fun p hp => h1 (r1_mem_of_mem hA hp)
      have hk1 : k1 a A = 0 := cnt_eq_zero _ a (fun i _ h => hnone _ h)
      have e2 : sumRange (fun i => if (r2 ∈ A ∧ x1 i ∈ A) ∧ x2 i ∉ A then val a (x2 i :: A) else 0) a
          = 0 * cnt (fun _ => False) a := by
        rw [← sumRange_ite]
        exact sumRange_congr a (fun i _ => by rw [ite_eq_right (fun h => hnone _ h.1.1), ite_eq_right id])
      have e1 : sumRange (fun i => if r1 ∈ A ∧ x1 i ∉ A then val a (x1 i :: A) else 0) a
          = 0 * cnt (fun _ => False) a := by
        rw [← sumRange_ite]
        exact sumRange_congr a (fun i _ => by rw [ite_eq_right (fun h => h1 h.1), ite_eq_right id])
      rw [e1, e2, ite_eq_right (fun h => h1 h.1), ite_eq_left ⟨trivial, h1⟩, val, ite_eq_right h1, val,
        ite_eq_left List.mem_cons_self, ite_eq_right (by simp [r1, r2, hnone]),
        k1_cons_other (fun j => by simp [x1, r1]), hk1]
      simp

/-- **Main lemma.** On admissible sets, `linExtFrom` is `val`. -/
theorem linExtFrom_St_L1 (a : Nat) (A : Shuffle) (hA : Adm a A) : linExtFrom (St a) (L 1) A = val a A :=
  linExtFrom_unique (St a) (L 1) (Adm a) (val a)
    (fun _ _ _ _ hp => admissibleB_iff.mp hp) (fun _ hA => val_rec hA) A hA

/-- **Theorem.** `e(St_a, L_2) = 2^a (a!)^2`: the shuffle lattice of the star with
`a` vertices over the root and the linear tree with two vertices has
`2^a (a!)^2` maximal chains. (`L 1` is the paper's `L_2`.) -/
theorem linExtCount_St_L1 (a : Nat) : linExtCount (St a) (L 1) = 2 ^ a * (fact a * fact a) := by
  rw [linExtCount, linExtFrom_St_L1 a [] (admissible_nil (St a) (L 1)), val, ite_eq_right (by simp)]
  exact E2_closed a

/-! ## Sanity checks (evaluated) -/

example : (List.range 6).map (fun a => E2 a 0) = [1, 2, 16, 288, 9216, 460800] := by
  native_decide
example : linExtCount (St 2) (L 1) = 16 := by native_decide
example : linExtCount (St 3) (L 1) = 288 := by native_decide
example : linExtCount (St 2) (St 2) = 1064 := by native_decide
example : linExtCount (St 2) (L 2) = 192 := by native_decide

end Tree
end ShuffleSemantics
