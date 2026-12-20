/-!
# Lower bounds for maximal chains: `prop:cadenasprod` and `prop:qcorrelacion`
(Lean 4 core, no Mathlib)

Self-contained (no imports). The blocks before the heading "New material" are
**copied literally** (namespace renamed to `ShuffleChainBounds`) from:

* `ShuffleChains2.lean`, namespace `ShuffleSemantics`: everything from
  `inductive Tree` to `linExtCount_ge_cols` (trees, vertices as root paths,
  cells, `linExtFrom`, `linExtCount`, the abstract count `ext` of §A, §B
  `linExtCount_eq_ext`, §C `linExtCount_comm`, §D `pre`, `linExtCount_C`,
  `linExtCount_ge_rows`); section `Abstract4` of §G (`ext_append_indep`,
  `ext_cons_bot`); `choose`, `choose_eq_zero`, `choose_mul_fact` (from its
  `ShuffleGrowth` block); `pre_cons`, `ext_pre_map`;
* `ShuffleCorrelation.lean`: section `Lift` (`lift`, `lift_mono`,
  `lift_weight`, `lift_inj`, …), placed in the sub-namespace `Corr`.

`linExtCount S T` is the paper's `e(S,T)` (it counts the linear extensions of
`V(S) × V(T)^op`, the opposite of `P_{S,T}`); `ext Qr (pairs VS W)` is the same
count for any list of vertices `VS` and `W`, and `ext pre W` is `e(W, C)`.

New material:
* §1 `lema:bosques`(ii): `choose_mul_le` (`C(A,a) C(B,b) ≤ C(A+B,a+b)`),
  `choose_pow_le` (`C(n,k)^m ≤ C(mn,mk)`), `multinom`, `multinom_mul_fact`,
  **`multinom_pow_le : multinom ns ^ a ≤ multinom (ns.map (a * ·))`**,
  `binom_fact_le` (the binary case multiplied out).
* §3 `lema:bosques`(i) `bosques_i_cells`, `bosques_i_C` (two components),
  (iii) `bosques_iii`; the induction `bound_root`, `bound_append`,
  `bound_forest`, `bound_tree`; **`linExtCount_ge_prod : linExtCount S C ^ n_T *
  linExtCount T C ^ n_S ≤ linExtCount S T`** (`prop:cadenasprod`), with the
  forest version `forest_ge_prod` and `ext_ge_prod` (any vertex list `VS`).
* §4 `prop:qcorrelacion`: `Amaps le D k` lists the order-preserving maps
  `D → ℕ` of weight `k`, `coefA` counts them (coefficients of `A_D(t)`),
  `seriesProd c us k` is the coefficient of `t^k` in `∏_{u ∈ us} C(t^u)`;
  **`qcorrelacion`**: `seriesProd (coefA leQ Q) (upSizes le X) k ≤
  coefA (prodLe le leQ) (prodL X Q) k` for every `k` and all finite posets,
  proved by counting through the injection `(g_a) ↦ ∑_{a ≤ v} g_a(q)`
  (`length_le_of_inj`); `qcorrelacion_trunc` (sums up to degree `N`),
  `qcorrelacion_tree` (`X = V(S)`, `Q = V(T)`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in `example`s.
-/

namespace ShuffleChainBounds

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


theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne] at h
  exact h.imp fun hab he => hab (hf _ _ he)

theorem root_mem_vertices (T : Tree) : [] ∈ vertices T := by
  cases T with
  | node cs => rw [vertices.eq_1]; exact List.mem_cons_self


theorem sumList_map_mul_right (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => f x * k) = sumList (l.map f) * k
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_right f k xs, Nat.add_mul]

theorem sumList_map_mul_left (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_left f k xs, Nat.mul_add]


theorem sumList_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_add f g l]; omega

theorem sumList_map_zero {α : Type} (f : α → Nat) (h : ∀ x, f x = 0) :
    ∀ l : List α, sumList (l.map f) = 0
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, h x, sumList_map_zero f h l]


theorem length_withIdx : ∀ (i : Nat) (Vs : List (List Vertex)),
    (withIdx i Vs).length = sumList (Vs.map List.length)
  | _, [] => rfl
  | i, V :: Vs => by
    simp only [withIdx, List.length_append, List.length_map, List.map_cons, sumList,
      length_withIdx (i + 1) Vs]

/-- `|V(T)| = T.size`. -/
theorem length_vertices : ∀ T : Tree, (vertices T).length = T.size
  | node cs => by
    rw [vertices, List.length_cons, length_withIdx, List.map_map, size, Nat.add_comm]
    congr 2
    apply List.map_congr_left
    intro c hc
    exact length_vertices c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc


theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, hl => by
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    refine ⟨fun hm => ?_, nodup_map_on f l
      (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hl⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he
    rw [this] at hb; exact ha hb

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


theorem sumList_perm {l l' : List Nat} (h : l.Perm l') : sumList l = sumList l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2


theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem pairs_nodup : ∀ (ss ts : List Vertex), ss.Nodup → ts.Nodup → (pairs ss ts).Nodup
  | [], _, _, _ => List.nodup_nil
  | s :: ss, ts, hs, ht => by
    obtain ⟨hs1, hs2⟩ := List.nodup_cons.mp hs
    rw [pairs, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => by cases e; rfl) ht, pairs_nodup ss ts hs2 ht, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_pairs.mp hb).1
    rw [← hab] at this; exact hs1 this

theorem cells_nodup (S T : Tree) : (cells S T).Nodup :=
  pairs_nodup _ _ (vertices_nodup S) (vertices_nodup T)

theorem length_filter_ne {α : Type} [DecidableEq α] (p : α) :
    ∀ l : List α, l.Nodup → p ∈ l → (l.filter fun c => decide (c ≠ p)).length + 1 = l.length
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, hnd, hp => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with e | e
    · subst e
      have : l.filter (fun c => decide (c ≠ p)) = l :=
        List.filter_eq_self.mpr fun c hc => by
          simp only [decide_eq_true_eq]; intro e; subst e; exact ha hc
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, this, List.length_cons]
    · have hne : a ≠ p := fun e => ha (e ▸ ‹p ∈ l›)
      have := length_filter_ne p l hl e
      simp only [List.filter_cons, hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.length_cons]
      simp only [ne_eq] at this
      omega

theorem remaining_cons (S T : Tree) (A : List Cell) (p : Cell) :
    remaining S T (p :: A) = (remaining S T A).filter fun c => decide (c ≠ p) := by
  unfold remaining
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  simp only [List.mem_cons, not_or, Bool.decide_and, ne_eq]


theorem sumList_map_perm {α : Type} (g : α → Nat) {l l' : List α} (h : l.Perm l') :
    sumList (l.map g) = sumList (l'.map g) :=
  sumList_perm (h.map g)


def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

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


/-! # New material -/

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

/-- `x` is minimal in `xs` for the precedence relation `r` (`r y x`: `y` before `x`). -/
def isMinB (r : α → α → Bool) (xs : List α) (x : α) : Bool :=
  xs.all fun y => decide (y = x) || !(r y x)

theorem isMinB_iff {r : α → α → Bool} {xs : List α} {x : α} :
    isMinB r xs x = true ↔ ∀ y ∈ xs, y ≠ x → r y x = false := by
  simp only [isMinB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro h y hy hne; exact (h y hy).resolve_left hne
  · intro h y hy; by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr (h y hy e)

/-- Remove `x` (all its copies) from `xs`. -/
def del (x : α) (xs : List α) : List α := xs.filter fun y => decide (y ≠ x)

theorem mem_del {x y : α} {xs : List α} : y ∈ del x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp [del, List.mem_filter]

theorem del_comm (x y : α) (xs : List α) : del x (del y xs) = del y (del x xs) := by
  simp only [del, List.filter_filter]
  apply List.filter_congr
  intro z _; simp only [Bool.and_comm]

theorem length_del_lt {x : α} {xs : List α} (h : x ∈ xs) : (del x xs).length < xs.length := by
  have := length_filter_lt (fun y => decide (y ≠ x)) (fun _ => true) (fun _ _ => rfl) xs
    ⟨x, h, rfl, by simp⟩
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at this

theorem length_del {x : α} {xs : List α} (hnd : xs.Nodup) (h : x ∈ xs) :
    (del x xs).length + 1 = xs.length := length_filter_ne x xs hnd h

theorem del_nodup (x : α) {xs : List α} (h : xs.Nodup) : (del x xs).Nodup := nodup_filter _ h

/-- The number of linear extensions of `xs` for the precedence `r`. -/
def ext (r : α → α → Bool) (xs : List α) : Nat :=
  if xs = [] then 1 else
  sumList ((xs.filter (isMinB r xs)).attach.map fun x => ext r (del x.1 xs))
termination_by xs.length
decreasing_by exact length_del_lt (List.mem_filter.mp x.2).1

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

def Qr (c d : Cell) : Bool := decide (c.1 <+: d.1) && decide (d.2 <+: c.2)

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

/-! ## C. Symmetry `e(S,T) = e(T,S)` -/

/-- **Prop. `prop:cadenasgen`(i)**: `e(S,T) = e(T,S)`. -/
theorem linExtCount_comm (S T : Tree) : linExtCount S T = linExtCount T S := by
  rw [linExtCount_eq_ext, linExtCount_eq_ext]
  have hperm : (cells T S).Perm ((cells S T).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup (cells_nodup T S)
      (nodup_map_of_inj (fun a b h => by simpa using h) (cells_nodup S T))).mpr
    intro c
    simp only [List.mem_map, mem_cells]
    constructor
    · intro h; exact ⟨c.swap, by simpa using h.symm, by simp⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨hd.2, hd.1⟩
  rw [ext_perm Qr _ _ _ rfl hperm,
    ext_map Qr Prod.swap (fun a b h => by simpa using h) _ _ rfl,
    ext_flip Qr _ _ rfl (cells_nodup S T)]
  apply ext_congr_rel
  intro a b
  simp only [Qr, Prod.fst_swap, Prod.snd_swap, Bool.and_comm]

/-! ## D. `e(S,C)` and the row-by-row lower bound -/

/-- The prefix order on vertices (`v ≤ v'` in `V(S)`: `v` is an ancestor of `v'`). -/
def pre (a b : Vertex) : Bool := decide (a <+: b)

theorem pairs_C (ss : List Vertex) : pairs ss [[]] = ss.map fun s => (s, []) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [pairs, ih]

/-- `e(S,C)` is the number of linear extensions of `V(S)`. -/
theorem linExtCount_C (S : Tree) : linExtCount S C = ext pre (vertices S) := by
  rw [linExtCount_eq_ext, cells, C, vertices_C, pairs_C,
    ext_map Qr (fun s => (s, ([] : Vertex))) (fun a b h => by simpa using h) _ _ rfl]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

theorem ext_fib_cells (S T : Tree) {t : Vertex} (ht : t ∈ vertices T) :
    ext Qr (fib Prod.snd t (cells S T)) = linExtCount S C := by
  have hperm : (fib Prod.snd t (cells S T)).Perm ((vertices S).map fun s => (s, t)) := by
    apply (List.perm_ext_iff_of_nodup (nodup_filter _ (cells_nodup S T))
      (nodup_map_of_inj (fun a b h => by simpa using h) (vertices_nodup S))).mpr
    intro c
    simp only [List.mem_filter, mem_cells, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨c.1, h1, by rw [← h3]⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨hs, ht⟩, rfl⟩
  rw [ext_perm Qr _ _ _ rfl hperm,
    ext_map Qr (fun s => (s, t)) (fun a b h => by simpa using h) _ _ rfl, linExtCount_C]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

/-- **Prop. `prop:cadenasgen`(iii)**, first inequality:
`e(S,T) ≥ e(T,C) · e(S,C)^{n_T}`. -/
theorem linExtCount_ge_rows (S T : Tree) :
    linExtCount T C * linExtCount S C ^ (vertices T).length ≤ linExtCount S T := by
  have h := ext_fiber_ge Qr (fun t t' => pre t' t) Prod.snd (linExtCount S C)
    (fun a b hab _ => by simp only [Qr, Bool.and_eq_true] at hab; simpa [pre] using hab.2)
    _ (vertices T) (cells S T) rfl (vertices_nodup T)
    (fun a ha => (mem_cells.mp ha).2)
    (fun t ht => ⟨fun e => by
        have : (([] : Vertex), t) ∈ fib Prod.snd t (cells S T) :=
          List.mem_filter.mpr ⟨mem_cells.mpr ⟨root_mem_vertices S, ht⟩, by simp⟩
        rw [e] at this; exact absurd this List.not_mem_nil,
      Nat.le_of_eq (ext_fib_cells S T ht).symm⟩)
  rw [← ext_flip pre _ _ rfl (vertices_nodup T), ← linExtCount_C, ← linExtCount_eq_ext] at h
  rw [Nat.mul_comm]; exact h

/-- **Prop. `prop:cadenasgen`(iii)**, second inequality:
`e(S,T) ≥ e(S,C) · e(T,C)^{n_S}`. -/
theorem linExtCount_ge_cols (S T : Tree) :
    linExtCount S C * linExtCount T C ^ (vertices S).length ≤ linExtCount S T := by
  rw [linExtCount_comm S T]; exact linExtCount_ge_rows T S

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

/-- A bottom element can be removed. -/
theorem ext_cons_bot (r : α → α → Bool) {x : α} {W : List α} (hx : x ∉ W)
    (h : ∀ w ∈ W, r x w = true ∧ r w x = false) : ext r (x :: W) = ext r W := by
  rw [ext_sum r (List.cons_ne_nil _ _), List.map_cons, sumList]
  have hmx : isMinB r (x :: W) x = true := by
    rw [isMinB_iff]; intro y hy hne
    rcases List.mem_cons.mp hy with e | e
    · exact absurd e hne
    · exact (h y e).2
  have hdel : del x (x :: W) = W := by
    simp only [del, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact List.filter_eq_self.mpr fun w hw => by simp; intro e; subst e; exact hx hw
  have hrest : sumList (W.map fun y => if isMinB r (x :: W) y = true then ext r (del y (x :: W)) else 0)
      = 0 := by
    apply sumList_map_zero_on
    intro w hw
    have : isMinB r (x :: W) w = false := by
      cases hm : isMinB r (x :: W) w
      · rfl
      · have := (isMinB_iff.mp hm) x List.mem_cons_self (fun e => hx (e ▸ hw))
        rw [(h w hw).1] at this; exact absurd this (by simp)
    simp [this]
  rw [hrest, ite_pos' hmx, hdel, Nat.add_zero]

end Abstract4

namespace Corr

/-! ## New material: the lifting injection -/

section Lift

variable {α β : Type}

/-- `lift V le g v q = ∑_{a ∈ V, a ≤ v} g a q`. -/
def lift (V : List α) (le : α → α → Bool) (g : α → β → Nat) (v : α) (q : β) : Nat :=
  sumList ((V.filter fun a => le a v).map fun a => g a q)

theorem sumList_map_le {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    sumList (l.map f) ≤ sumList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sumList_map_le (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, sumList]; omega

theorem sumList_map_lt {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (∃ x ∈ l, f x < g x) → sumList (l.map f) < sumList (l.map g)
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: l, h, ⟨y, hy, hlt⟩ => by
    have h1 := h x List.mem_cons_self
    have h2 := sumList_map_le (l := l) (f := f) (g := g)
      (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, sumList]
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := sumList_map_lt (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hlt⟩
      omega

/-- Splitting a filtered sum along a finer predicate. -/
theorem sumList_filter_split (p p' : α → Bool) (f : α → Nat)
    (hpp : ∀ x, p x = true → p' x = true) : ∀ l : List α,
    sumList ((l.filter p').map f) =
      sumList ((l.filter p).map f) + sumList ((l.filter fun x => p' x && !p x).map f)
  | [] => rfl
  | x :: l => by
    have ih := sumList_filter_split p p' f hpp l
    by_cases hp : p x = true
    · have hp' := hpp x hp
      simp only [List.filter_cons, hp, hp', ↓reduceIte, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, List.map_cons, sumList]
      omega
    · have hpf : p x = false := by simpa using hp
      by_cases hp' : p' x = true
      · simp only [List.filter_cons, hpf, hp', Bool.not_false, Bool.and_true, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, sumList]
        omega
      · have hpf' : p' x = false := by simpa using hp'
        simp only [List.filter_cons, hpf, hpf', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Monotonicity along `V`: `a ≤ v ≤ v'` is a transitive condition. -/
theorem lift_row_mono {V : List α} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (g : α → β → Nat) {v v' : α} (hvv : le v v' = true) (q : β) :
    lift V le g v q ≤ lift V le g v' q := by
  unfold lift
  rw [sumList_filter_split (fun a => le a v) (fun a => le a v') (fun a => g a q)
    (fun a ha => htrans a v v' ha hvv) V]
  omega

/-- Strict monotonicity along `V` when the new summand `g v' q` is positive. -/
theorem lift_row_strict {V : List α} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (g : α → β → Nat) {v v' : α} (hvv : le v v' = true) (hnot : le v' v = false)
    (hv' : v' ∈ V) (hrefl : le v' v' = true) {q : β} (hpos : 0 < g v' q) :
    lift V le g v q < lift V le g v' q := by
  unfold lift
  rw [sumList_filter_split (fun a => le a v) (fun a => le a v') (fun a => g a q)
    (fun a ha => htrans a v v' ha hvv) V]
  have hm : g v' q ∈ (V.filter fun x => le x v' && !le x v).map fun a => g a q :=
    List.mem_map.mpr ⟨v', List.mem_filter.mpr ⟨hv', by simp [hrefl, hnot]⟩, rfl⟩
  have := le_sumList_of_mem hm
  omega

/-- Monotonicity along the second factor. -/
theorem lift_col_mono {V : List α} {le : α → α → Bool} {g : α → β → Nat} {q q' : β}
    (h : ∀ a ∈ V, g a q ≤ g a q') (v : α) : lift V le g v q ≤ lift V le g v q' :=
  sumList_map_le (fun a ha => h a (List.mem_filter.mp ha).1)

/-- Strict monotonicity along the second factor. -/
theorem lift_col_strict {V : List α} {le : α → α → Bool} {g : α → β → Nat} {q q' : β}
    (h : ∀ a ∈ V, g a q ≤ g a q') {v : α} (hv : v ∈ V) (hrefl : le v v = true)
    (hlt : g v q < g v q') : lift V le g v q < lift V le g v q' :=
  sumList_map_lt (fun a ha => h a (List.mem_filter.mp ha).1)
    ⟨v, List.mem_filter.mpr ⟨hv, hrefl⟩, hlt⟩

/-- **The lifting is order-preserving on the product** `V × W`, as soon as every
`g a` is order-preserving on `W`. -/
theorem lift_mono {V : List α} {W : List β} {le : α → α → Bool} {leQ : β → β → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) {g : α → β → Nat}
    (hg : ∀ a ∈ V, ∀ q ∈ W, ∀ q' ∈ W, leQ q q' = true → g a q ≤ g a q')
    {v v' : α} {q q' : β} (hq : q ∈ W) (hq' : q' ∈ W)
    (hvv : le v v' = true) (hqq : leQ q q' = true) :
    lift V le g v q ≤ lift V le g v' q' :=
  Nat.le_trans (lift_row_mono htrans g hvv q)
    (lift_col_mono (fun a ha => hg a ha q hq q' hq' hqq) v')

theorem sumList_count (p : α → Bool) (c : Nat) : ∀ l : List α,
    sumList (l.map fun v => if p v = true then c else 0) = (l.filter p).length * c
  | [] => by simp [sumList]
  | x :: l => by
    have ih := sumList_count p c l
    by_cases hx : p x = true
    · simp only [List.map_cons, sumList, hx, ↓reduceIte, List.filter_cons, List.length_cons,
        ih, Nat.succ_mul]
      omega
    · have hxf : p x = false := by simpa using hx
      simp only [List.map_cons, sumList, hxf, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        ih, Nat.zero_add]

/-- Double counting: `∑_{v ∈ V} ∑_{a ∈ W, r a v} g a = ∑_{a ∈ W} |{v ∈ V : r a v}| g a`. -/
theorem sumList_swap (r : α → α → Bool) (g : α → Nat) (V : List α) : ∀ W : List α,
    sumList (V.map fun v => sumList ((W.filter fun a => r a v).map g)) =
      sumList (W.map fun a => (V.filter (r a)).length * g a)
  | [] => by
    simp only [List.filter_nil, List.map_nil]
    exact sumList_map_zero _ (fun _ => rfl) V
  | a :: W => by
    have ih := sumList_swap r g V W
    have h1 : ∀ v, sumList (((a :: W).filter fun b => r b v).map g) =
        (if r a v = true then g a else 0) + sumList ((W.filter fun b => r b v).map g) := by
      intro v
      by_cases h : r a v = true
      · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, sumList]
      · have hf : r a v = false := by simpa using h
        simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [List.map_congr_left (fun v _ => h1 v), sumList_map_add, sumList_count, ih]
    simp only [List.map_cons, sumList]

/-- **Weight identity**: `∑_v lift g v q = ∑_a |{v ∈ V : a ≤ v}| · g a q`. -/
theorem lift_weight (V : List α) (le : α → α → Bool) (g : α → β → Nat) (q : β) :
    sumList (V.map fun v => lift V le g v q) =
      sumList (V.map fun a => (V.filter (le a)).length * g a q) :=
  sumList_swap le (fun a => g a q) V V

/-- Isolating one summand of a filtered sum over a list without repetitions. -/
theorem sumList_filter_remove [DecidableEq α] (p : α → Bool) (f : α → Nat) {v : α}
    (hp : p v = true) : ∀ {l : List α}, l.Nodup → v ∈ l →
    sumList ((l.filter p).map f) =
      f v + sumList ((l.filter fun a => p a && decide (a ≠ v)).map f)
  | [], _, hv => absurd hv List.not_mem_nil
  | x :: xs, hnd, hv => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hxv : x = v
    · subst hxv
      have hc : (xs.filter fun a => p a && decide (a ≠ x)) = xs.filter p := by
        apply List.filter_congr
        intro a ha
        have : a ≠ x := fun e => hx (e ▸ ha)
        simp [this]
      simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, sumList, ne_eq,
        not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, hc]
    · have hv' : v ∈ xs := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm hxv
        · exact h
      have ih := sumList_filter_remove p f hp hxs hv'
      by_cases hpx : p x = true
      · simp only [List.filter_cons, hpx, ↓reduceIte, ne_eq, hxv, not_false_eq_true,
          decide_true, Bool.and_self, List.map_cons, sumList, ih]
        omega
      · have hpf : p x = false := by simpa using hpx
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ih

/-- **Injectivity** (Möbius inversion): on a finite poset, `g` is determined by
`lift g`. -/
theorem lift_inj [DecidableEq α] {V : List α} {le : α → α → Bool} (hnd : V.Nodup)
    (hrefl : ∀ a, le a a = true) (hanti : ∀ a b, le a b = true → le b a = true → a = b)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {g g' : α → β → Nat} (h : ∀ v ∈ V, ∀ q, lift V le g v q = lift V le g' v q) :
    ∀ v ∈ V, ∀ q, g v q = g' v q := by
  suffices H : ∀ k, ∀ v ∈ V, (V.filter fun a => le a v).length ≤ k → ∀ q, g v q = g' v q from
    fun v hv => H _ v hv (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro v hv hk
    have hm : v ∈ V.filter fun a => le a v := List.mem_filter.mpr ⟨hv, hrefl v⟩
    have := List.length_pos_of_mem hm
    omega
  | succ k ih =>
    intro v hv hk q
    have e1 := sumList_filter_remove (fun a => le a v) (fun a => g a q) (hrefl v) hnd hv
    have e2 := sumList_filter_remove (fun a => le a v) (fun a => g' a q) (hrefl v) hnd hv
    have hs : sumList ((V.filter fun a => le a v && decide (a ≠ v)).map fun a => g a q) =
        sumList ((V.filter fun a => le a v && decide (a ≠ v)).map fun a => g' a q) := by
      congr 1
      apply List.map_congr_left
      intro a ha
      obtain ⟨haV, hav⟩ := List.mem_filter.mp ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hav
      have hva : le v a = false := by
        cases hb : le v a with
        | false => rfl
        | true => exact absurd (hanti a v hav.1 hb) hav.2
      have hlt : (V.filter fun x => le x a).length < (V.filter fun x => le x v).length :=
        length_filter_lt _ _ (fun x hx => htrans x a v hx hav.1) V ⟨v, hv, hrefl v, hva⟩
      exact ih a haV (by omega) q
    have := h v hv q
    unfold lift at this
    omega

end Lift

end Corr

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, i + 1 => choose n i + choose n (i + 1)

theorem choose_eq_zero : ∀ n i, n < i → choose n i = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i + 1, h => by
    rw [choose, choose_eq_zero n i (by omega), choose_eq_zero n (i + 1) (by omega)]

theorem choose_mul_fact : ∀ n i, i ≤ n → choose n i * fact i * fact (n - i) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, i + 1, h => by
    rw [choose, show n + 1 - (i + 1) = n - i by omega]
    by_cases hin : i = n
    · subst hin
      rw [choose_eq_zero i (i + 1) (by omega), Nat.add_zero]
      have hc : choose i i * fact i = fact i := by
        have := choose_mul_fact i i (Nat.le_refl i)
        rw [Nat.sub_self, show fact 0 = 1 from rfl, Nat.mul_one] at this
        exact this
      rw [Nat.sub_self]
      show choose i i * ((i + 1) * fact i) * fact 0 = (i + 1) * fact i
      rw [show fact 0 = 1 from rfl, Nat.mul_one, Nat.mul_left_comm, hc]
    · have e1 := choose_mul_fact n i (by omega)
      have e2 := choose_mul_fact n (i + 1) (by omega)
      obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
      rw [ht, fact] at e1
      rw [show n - (i + 1) = t by omega, fact] at e2
      rw [ht, fact, fact]
      show _ = (n + 1) * fact n
      rw [show n + 1 = (i + 1) + (t + 1) by omega, Nat.add_mul]
      calc (choose n i * ((i + 1) * fact i) + choose n (i + 1) * ((i + 1) * fact i)) *
              ((t + 1) * fact t)
          = (i + 1) * (choose n i * fact i * ((t + 1) * fact t)) +
              (t + 1) * (choose n (i + 1) * ((i + 1) * fact i) * fact t) := by grind
        _ = (i + 1 + (t + 1)) * fact n := by rw [e1, e2, ← Nat.add_mul]

theorem pre_cons (i : Nat) (a b : Vertex) : pre (i :: a) (i :: b) = pre a b := by
  simp [pre, List.cons_prefix_cons]


theorem ext_pre_map (i : Nat) (V : List Vertex) : ext pre (V.map (i :: ·)) = ext pre V := by
  rw [ext_map pre (i :: ·) (fun a b h => (List.cons.inj h).2) _ _ rfl]
  apply ext_congr_rel; intro a b; exact pre_cons i a b


/-! # New material -/

/-! ## 1. Binomial and multinomial inequalities (`lema:bosques`(ii)) -/

theorem choose_le_succ (n : Nat) : ∀ i, choose n i ≤ choose (n + 1) i
  | 0 => by simp [choose]
  | i + 1 => by rw [choose.eq_def (n + 1)]; simp only; omega

/-- Vandermonde, as a lower bound: `C(A,a) C(B,b) ≤ C(A+B, a+b)`. -/
theorem choose_mul_le (A a : Nat) : ∀ B b, choose A a * choose B b ≤ choose (A + B) (a + b)
  | 0, 0 => by simp [choose]
  | 0, _ + 1 => by simp [choose]
  | B + 1, 0 => by
    have := choose_mul_le A a B 0
    have h2 := choose_le_succ (A + B) a
    simp only [choose, Nat.mul_one, Nat.add_zero] at this ⊢
    rw [← Nat.add_assoc]; omega
  | B + 1, b + 1 => by
    have h1 := choose_mul_le A a B b
    have h2 := choose_mul_le A a B (b + 1)
    rw [show A + (B + 1) = (A + B) + 1 by omega, show a + (b + 1) = (a + b) + 1 by omega]
    simp only [choose]
    rw [Nat.mul_add]
    rw [show a + (b + 1) = a + b + 1 by omega] at h2
    omega

/-- `C(n,k)^m ≤ C(mn, mk)`. -/
theorem choose_pow_le (n k : Nat) : ∀ m, choose n k ^ m ≤ choose (m * n) (m * k)
  | 0 => by simp [choose]
  | m + 1 => by
    rw [Nat.pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (choose_pow_le n k m))
      (choose_mul_le (m * n) (m * k) n k)

/-- The multinomial coefficient `(∑ n_i)! / ∏ n_i!`, as a product of binomials. -/
def multinom : List Nat → Nat
  | [] => 1
  | n :: ns => choose (n + sumList ns) n * multinom ns

theorem multinom_mul_fact : ∀ ns : List Nat,
    multinom ns * prodList (ns.map fact) = fact (sumList ns)
  | [] => rfl
  | n :: ns => by
    have ih := multinom_mul_fact ns
    have hc := choose_mul_fact (n + sumList ns) n (by omega)
    rw [show n + sumList ns - n = sumList ns by omega] at hc
    simp only [multinom, List.map_cons, prodList, sumList]
    rw [← hc, ← ih]; ac_rfl

theorem sumList_map_mul (a : Nat) : ∀ ns : List Nat, sumList (ns.map (a * ·)) = a * sumList ns
  | [] => by simp [sumList]
  | n :: ns => by simp [sumList, sumList_map_mul a ns, Nat.mul_add]

/-- **`lema:bosques`(ii)**: `multinom(n_1,…,n_r)^a ≤ multinom(a n_1,…,a n_r)`. -/
theorem multinom_pow_le (a : Nat) : ∀ ns : List Nat, multinom ns ^ a ≤ multinom (ns.map (a * ·))
  | [] => by simp [multinom]
  | n :: ns => by
    simp only [multinom, List.map_cons, sumList_map_mul, Nat.mul_pow]
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul (choose_pow_le _ _ a) (multinom_pow_le a ns)

/-- The binomial case, multiplied out: `(ap)! (aq)! ((p+q)!)^a ≤ (ap+aq)! (p! q!)^a`. -/
theorem binom_fact_le (a p q : Nat) :
    fact (a * p) * fact (a * q) * fact (p + q) ^ a ≤ fact (a * p + a * q) * (fact p * fact q) ^ a := by
  have h1 := choose_mul_fact (p + q) p (by omega)
  have h2 := choose_mul_fact (a * p + a * q) (a * p) (by omega)
  rw [show p + q - p = q by omega] at h1
  rw [show a * p + a * q - a * p = a * q by omega] at h2
  have hc := choose_pow_le (p + q) p a
  rw [Nat.mul_add] at hc
  rw [← h1, ← h2, Nat.mul_assoc (choose (p + q) p), Nat.mul_pow]
  have := Nat.mul_le_mul_right (fact (a * p) * fact (a * q) * (fact p * fact q) ^ a) hc
  calc fact (a * p) * fact (a * q) * (choose (p + q) p ^ a * (fact p * fact q) ^ a)
      = choose (p + q) p ^ a * (fact (a * p) * fact (a * q) * (fact p * fact q) ^ a) := by ac_rfl
    _ ≤ choose (a * p + a * q) (a * p) * (fact (a * p) * fact (a * q) * (fact p * fact q) ^ a) := this
    _ = _ := by ac_rfl

/-! ## 2. Cells over a vertex list -/

theorem pairs_nil_right : ∀ ss : List Vertex, pairs ss [] = []
  | [] => rfl
  | s :: ss => by simp [pairs, pairs_nil_right ss]

theorem length_pairs : ∀ (ss ts : List Vertex), (pairs ss ts).length = ss.length * ts.length
  | [], _ => by simp [pairs]
  | s :: ss, ts => by simp [pairs, length_pairs ss ts, Nat.succ_mul, Nat.add_comm]

theorem pairs_append_perm : ∀ (ss W1 W2 : List Vertex),
    (pairs ss (W1 ++ W2)).Perm (pairs ss W1 ++ pairs ss W2)
  | [], _, _ => by simp [pairs]
  | s :: ss, W1, W2 => by
    have ih := pairs_append_perm ss W1 W2
    simp only [pairs, List.map_append]
    rw [List.perm_iff_count] at ih ⊢
    intro c
    have := ih c
    simp only [List.count_append] at this ⊢
    omega

theorem pairs_map_cons (i : Nat) (W : List Vertex) : ∀ ss : List Vertex,
    pairs ss (W.map (i :: ·)) = (pairs ss W).map fun p => (p.1, i :: p.2)
  | [] => rfl
  | s :: ss => by simp [pairs, pairs_map_cons i W ss, List.map_map, Function.comp_def]

/-- The row `V(S) × {root}`: its extensions are those of `V(S)`. -/
theorem ext_row (VS : List Vertex) : ext Qr (VS.map fun s => (s, ([] : Vertex))) = ext pre VS := by
  rw [ext_map Qr (fun s => (s, ([] : Vertex))) (fun a b h => by simpa using h) _ _ rfl]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

/-! ## 3. `prop:cadenasprod` -/

/-- The statement of `prop:cadenasprod` for the forest with vertex list `W`
(against the vertex list `VS` of `S`):
`e(S,C)^{|W|} · e(W,C)^{n_S} ≤ e(S,W)`. -/
def Bound (VS W : List Vertex) : Prop :=
  ext pre VS ^ W.length * ext pre W ^ VS.length ≤ ext Qr (pairs VS W)

theorem bound_nil (VS : List Vertex) : Bound VS [] := by
  simp [Bound, pairs_nil_right, ext_nil]

theorem bound_map (VS : List Vertex) (i : Nat) {W : List Vertex} (h : Bound VS W) :
    Bound VS (W.map (i :: ·)) := by
  unfold Bound at h ⊢
  rw [ext_pre_map, List.length_map, pairs_map_cons,
    ext_map Qr (fun p : Cell => (p.1, i :: p.2)) (fun a b e => by
      simp only [Prod.mk.injEq, List.cons.injEq, true_and] at e
      exact Prod.ext e.1 e.2) _ _ rfl]
  rw [ext_congr_rel (r' := Qr) (fun a b => by simp [Qr, List.cons_prefix_cons])]
  exact h

/-- **`lema:bosques`(iii)**: the root row of `T` comes last (it is an up-set of
`V(S) × V(T)^op`), so `e(S,C) · e(S, T - r_T) ≤ e(S,T)`. -/
theorem bosques_iii (VS W : List Vertex) (hW : ∀ w ∈ W, w ≠ []) :
    ext Qr (pairs VS W) * ext pre VS ≤ ext Qr (pairs VS ([] :: W)) := by
  have hperm : (pairs VS ([] :: W)).Perm (pairs VS W ++ VS.map fun s => (s, ([] : Vertex))) := by
    have h := pairs_append_perm VS [[]] W
    rw [pairs_C] at h
    exact h.trans List.perm_append_comm
  rw [ext_perm Qr _ _ _ rfl hperm, ← ext_row VS]
  apply ext_append_ge Qr _ _ _ rfl
  · intro x hx hy
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    exact hW [] (mem_pairs.mp hx).2 rfl
  · intro y hy x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    have := hW x.2 (mem_pairs.mp hx).2
    simp [Qr, this]

theorem bound_root (VS W : List Vertex) (hW : ∀ w ∈ W, w ≠ []) (h : Bound VS W) :
    Bound VS ([] :: W) := by
  unfold Bound at h ⊢
  rw [ext_cons_bot pre (fun h => hW [] h rfl) (fun w hw => ⟨by simp [pre],
      by simpa [pre] using hW w hw⟩), List.length_cons, Nat.pow_succ]
  refine Nat.le_trans ?_ (bosques_iii VS W hW)
  calc ext pre VS ^ W.length * ext pre VS * ext pre W ^ VS.length
      = ext pre VS ^ W.length * ext pre W ^ VS.length * ext pre VS := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- **`lema:bosques`(i)** for the cells: if no vertex of `W1` is comparable with
one of `W2`, then `e(S, W1 ⊔ W2) (n_S|W1|)! (n_S|W2|)! = (n_S|W1| + n_S|W2|)! e(S,W1) e(S,W2)`. -/
theorem bosques_i_cells (VS W1 W2 : List Vertex) (hVS : VS.Nodup) (h1 : W1.Nodup) (h2 : W2.Nodup)
    (hsep : ∀ x ∈ W1, ∀ y ∈ W2, ¬ y <+: x ∧ ¬ x <+: y) :
    ext Qr (pairs VS (W1 ++ W2)) *
        (fact (VS.length * W1.length) * fact (VS.length * W2.length)) =
      fact (VS.length * W1.length + VS.length * W2.length) *
        (ext Qr (pairs VS W1) * ext Qr (pairs VS W2)) := by
  rw [ext_perm Qr _ _ _ rfl (pairs_append_perm VS W1 W2), ← length_pairs, ← length_pairs]
  apply ext_append_indep Qr _ _ _ rfl (pairs_nodup _ _ hVS h1) (pairs_nodup _ _ hVS h2)
  · intro x hx hx'
    exact (hsep _ (mem_pairs.mp hx).2 _ (mem_pairs.mp hx').2).1 (List.prefix_refl _)
  · intro x hx y hy
    have := hsep _ (mem_pairs.mp hx).2 _ (mem_pairs.mp hy).2
    exact ⟨by simp [Qr, this.1], by simp [Qr, this.2]⟩

/-- **`lema:bosques`(i)** for `e(F,C)`, two components. -/
theorem bosques_i_C (W1 W2 : List Vertex) (h1 : W1.Nodup) (h2 : W2.Nodup)
    (hsep : ∀ x ∈ W1, ∀ y ∈ W2, ¬ y <+: x ∧ ¬ x <+: y) :
    ext pre (W1 ++ W2) * (fact W1.length * fact W2.length) =
      fact (W1.length + W2.length) * (ext pre W1 * ext pre W2) :=
  ext_append_indep pre _ W1 W2 rfl h1 h2
    (fun x hx hx' => (hsep x hx x hx').1 (List.prefix_refl x))
    (fun x hx y hy => ⟨by simpa [pre] using (hsep x hx y hy).2,
      by simpa [pre] using (hsep x hx y hy).1⟩)

/-- The arithmetic of the forest step. -/
theorem forest_arith (E e1 e2 e12 E1 E2 E12 m p q fp fq fpq fa fb fab : Nat)
    (hfa : 0 < fa) (hfb : 0 < fb) (hfp : 0 < fp) (hfq : 0 < fq)
    (hT : e12 * (fp * fq) = fpq * (e1 * e2))
    (hS : E12 * (fa * fb) = fab * (E1 * E2))
    (hB : fa * fb * fpq ^ m ≤ fab * (fp * fq) ^ m)
    (h1 : E ^ p * e1 ^ m ≤ E1) (h2 : E ^ q * e2 ^ m ≤ E2) :
    E ^ (p + q) * e12 ^ m ≤ E12 := by
  have hK : 0 < fa * fb * (fp * fq) ^ m :=
    Nat.mul_pos (Nat.mul_pos hfa hfb) (Nat.pow_pos (Nat.mul_pos hfp hfq))
  apply Nat.le_of_mul_le_mul_right _ hK
  calc E ^ (p + q) * e12 ^ m * (fa * fb * (fp * fq) ^ m)
      = E ^ p * E ^ q * (e12 * (fp * fq)) ^ m * (fa * fb) := by
        simp only [Nat.pow_add, Nat.mul_pow]; ac_rfl
    _ = (E ^ p * e1 ^ m) * (E ^ q * e2 ^ m) * (fa * fb * fpq ^ m) := by
        rw [hT]; simp only [Nat.mul_pow]; ac_rfl
    _ ≤ E1 * E2 * (fab * (fp * fq) ^ m) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hB
    _ = E12 * (fa * fb) * (fp * fq) ^ m := by rw [hS]; ac_rfl
    _ = E12 * (fa * fb * (fp * fq) ^ m) := by ac_rfl

theorem bound_append (VS W1 W2 : List Vertex) (hVS : VS.Nodup) (hn1 : W1.Nodup) (hn2 : W2.Nodup)
    (hsep : ∀ x ∈ W1, ∀ y ∈ W2, ¬ y <+: x ∧ ¬ x <+: y)
    (h1 : Bound VS W1) (h2 : Bound VS W2) : Bound VS (W1 ++ W2) := by
  unfold Bound at h1 h2 ⊢
  rw [List.length_append]
  exact forest_arith _ _ _ _ _ _ _ VS.length W1.length W2.length _ _ _ _ _ _
    (fact_pos _) (fact_pos _) (fact_pos _) (fact_pos _)
    (bosques_i_C W1 W2 hn1 hn2 hsep) (bosques_i_cells VS W1 W2 hVS hn1 hn2 hsep)
    (binom_fact_le VS.length W1.length W2.length) h1 h2

theorem bound_forest (VS : List Vertex) (hVS : VS.Nodup) : ∀ (i : Nat) (Vs : List (List Vertex)),
    (∀ V ∈ Vs, V.Nodup ∧ Bound VS V) → Bound VS (withIdx i Vs)
  | _, [], _ => bound_nil VS
  | i, V :: Vs, h => by
    have hV := h V List.mem_cons_self
    have ih := bound_forest VS hVS (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW))
    rw [withIdx]
    exact bound_append VS _ _ hVS (nodup_map_of_inj (fun a b e => (List.cons.inj e).2) hV.1)
      (withIdx_nodup (i + 1) Vs (fun U hU => (h U (List.mem_cons_of_mem _ hU)).1))
      (fun x hx y hy => sep_withIdx x hx y hy) (bound_map VS i hV.2) ih

theorem bound_tree (VS : List Vertex) (hVS : VS.Nodup) : ∀ T : Tree, Bound VS (vertices T)
  | node cs => by
    rw [vertices]
    apply bound_root VS _ (fun w hw => ne_nil_of_mem_withIdx hw)
    apply bound_forest VS hVS 0 (cs.map vertices)
    intro V hV
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    exact ⟨vertices_nodup c, bound_tree VS hVS c⟩
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc

/-- **`prop:cadenasprod`** (two trees): `e(S,C)^{n_T} · e(T,C)^{n_S} ≤ e(S,T)`. -/
theorem linExtCount_ge_prod (S T : Tree) :
    linExtCount S C ^ (vertices T).length * linExtCount T C ^ (vertices S).length ≤
      linExtCount S T := by
  rw [linExtCount_C, linExtCount_C, linExtCount_eq_ext]
  exact bound_tree (vertices S) (vertices_nodup S) T

/-- The vertices of the forest `T_0 ⊔ ⋯ ⊔ T_{r-1}` (the forest `T - r_T` of
`T = node Ts`). -/
def forestVertices (Ts : List Tree) : List Vertex := withIdx 0 (Ts.map vertices)

/-- **`prop:cadenasprod`** for a tree `S` and a forest `F`:
`e(S,C)^{n_F} · e(F,C)^{n_S} ≤ e(S,F)`, where `e(F,C) = ext pre (V(F))` and
`e(S,F) = ext Qr (V(S) × V(F))`. -/
theorem forest_ge_prod (S : Tree) (Ts : List Tree) :
    linExtCount S C ^ (forestVertices Ts).length * ext pre (forestVertices Ts) ^ (vertices S).length ≤
      ext Qr (pairs (vertices S) (forestVertices Ts)) := by
  rw [linExtCount_C]
  apply bound_forest (vertices S) (vertices_nodup S) 0 (Ts.map vertices)
  intro V hV
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hV
  exact ⟨vertices_nodup c, bound_tree _ (vertices_nodup S) c⟩

/-- The stronger form, as in the proof: the `S` side only needs to be a list of
vertices without repetitions (any finite set of root paths with the prefix order). -/
theorem ext_ge_prod (VS : List Vertex) (hVS : VS.Nodup) (T : Tree) :
    ext pre VS ^ (vertices T).length * ext pre (vertices T) ^ VS.length ≤
      ext Qr (pairs VS (vertices T)) :=
  bound_tree VS hVS T

/-! ## 4. `prop:qcorrelacion`: the coefficientwise inequality

A finite poset is a list `D` without repetitions with a Boolean relation `le`.
A map `D → ℕ` is the list of its values in the order of `D`; `look 0 D v x` is
the value at `x`. `Amaps le D k` lists the order-preserving maps of weight `k`,
so `coefA le D k` is the coefficient of `t^k` in `A_D(t)`. -/

section QCorr
set_option linter.unusedSectionVars false

/-- Lists of length `n` with entries `≤ B`. -/
def boxes : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, B => (List.range (B + 1)).flatMap fun x => (boxes n B).map (x :: ·)

theorem mem_boxes : ∀ {n B : Nat} {v : List Nat}, v ∈ boxes n B ↔ v.length = n ∧ ∀ x ∈ v, x ≤ B
  | 0, B, v => by
    simp only [boxes, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | n + 1, B, v => by
    simp only [boxes, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := mem_boxes.mp hw
      refine ⟨by simp [h1], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      cases v with
      | nil => simp at h1
      | cons x w =>
        refine ⟨x, by have := h2 x List.mem_cons_self; omega, w, ?_, rfl⟩
        exact mem_boxes.mpr ⟨by simpa using h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩

/-- A `flatMap` over a list without repetitions, with pieces without repetitions
and pairwise disjoint, has no repetitions. -/
theorem nodup_flatMap_of {γ δ : Type} {f : γ → List δ} : ∀ {l : List γ}, l.Nodup →
    (∀ x ∈ l, (f x).Nodup) → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) →
    (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: l, hnd, h1, h2 => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 x List.mem_cons_self,
      nodup_flatMap_of hl (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        (fun y hy z hz => h2 y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)), ?_⟩
    intro a ha b hb hab
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
    subst hab
    exact h2 x List.mem_cons_self y (List.mem_cons_of_mem _ hy) (fun e => hx (e ▸ hy)) a ha hby

theorem boxes_nodup : ∀ n B, (boxes n B).Nodup
  | 0, _ => by simp [boxes]
  | n + 1, B => by
    apply nodup_flatMap_of List.nodup_range
    · intro x _
      exact nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (boxes_nodup n B)
    · intro x _ y _ hxy z hz hz'
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨w', _, e⟩ := List.mem_map.mp hz'
      exact hxy (List.cons.inj e).1.symm

/-- The value at `x` of the map with list of values `vs` on `D` (`d` off `D`). -/
def look {γ δ : Type} [DecidableEq γ] (d : δ) : List γ → List δ → γ → δ
  | y :: D, v :: vs, x => if y = x then v else look d D vs x
  | _, _, _ => d

variable {γ : Type} [DecidableEq γ]

theorem map_look {δ : Type} (d : δ) : ∀ (D : List γ) (v : List δ), D.Nodup → D.length = v.length →
    D.map (look d D v) = v
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | y :: D, v :: vs, hnd, hl => by
    obtain ⟨hy, hD⟩ := List.nodup_cons.mp hnd
    have e : D.map (look d (y :: D) (v :: vs)) = D.map (look d D vs) :=
      List.map_congr_left fun x hx => by
        have : y ≠ x := fun e => hy (e ▸ hx)
        simp [look, this]
    rw [List.map_cons, e, map_look d D vs hD (by simpa using hl)]
    simp [look]

theorem look_not_mem {δ : Type} (d : δ) : ∀ (D : List γ) (v : List δ) (x : γ), x ∉ D → look d D v x = d
  | [], _, _, _ => by cases ‹List δ› <;> rfl
  | _ :: _, [], _, _ => rfl
  | y :: D, w :: vs, x, hx => by
    have : y ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    simp only [look, this, ↓reduceIte]
    exact look_not_mem d D vs x (fun h => hx (List.mem_cons_of_mem _ h))

theorem look_mem {δ : Type} (d : δ) (D : List γ) (v : List δ) (hnd : D.Nodup)
    (hl : D.length = v.length) {x : γ} (hx : x ∈ D) : look d D v x ∈ v := by
  have h := List.mem_map_of_mem (f := look d D v) hx
  rwa [map_look d D v hnd hl] at h

theorem zip_map_self {δ : Type} (F : γ → δ) : ∀ D : List γ, D.zip (D.map F) = D.map fun x => (x, F x)
  | [] => rfl
  | x :: D => by simp [zip_map_self F D]

/-- The list of values `v` is order-preserving on `(D, le)`. -/
def monoB (le : γ → γ → Bool) (D : List γ) (v : List Nat) : Bool :=
  (D.zip v).all fun p => (D.zip v).all fun p' => !le p.1 p'.1 || decide (p.2 ≤ p'.2)

theorem monoB_map_iff (le : γ → γ → Bool) (D : List γ) (F : γ → Nat) :
    monoB le D (D.map F) = true ↔ ∀ x ∈ D, ∀ x' ∈ D, le x x' = true → F x ≤ F x' := by
  simp only [monoB, zip_map_self, List.all_eq_true, List.mem_map, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h x hx x' hx' hle
    have := h (x, F x) ⟨x, hx, rfl⟩ (x', F x') ⟨x', hx', rfl⟩
    simp only [hle] at this
    simpa using this
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    cases hl : le x x'
    · exact Or.inl rfl
    · exact Or.inr (h x hx x' hx' hl)

theorem monoB_look (le : γ → γ → Bool) {D : List γ} {v : List Nat} (hnd : D.Nodup)
    (hl : D.length = v.length) (hm : monoB le D v = true) {x x' : γ} (hx : x ∈ D) (hx' : x' ∈ D)
    (hle : le x x' = true) : look 0 D v x ≤ look 0 D v x' := by
  rw [← map_look 0 D v hnd hl] at hm
  exact (monoB_map_iff le D _).mp hm x hx x' hx' hle

/-- The order-preserving maps `D → ℕ` of weight `k`. -/
def Amaps (le : γ → γ → Bool) (D : List γ) (k : Nat) : List (List Nat) :=
  (boxes D.length k).filter fun v => monoB le D v && decide (sumList v = k)

/-- The coefficient of `t^k` in `A_D(t) = ∑_{f ∈ 𝒜(D)} t^{|f|}`. -/
def coefA (le : γ → γ → Bool) (D : List γ) (k : Nat) : Nat := (Amaps le D k).length

theorem mem_Amaps {le : γ → γ → Bool} {D : List γ} {k : Nat} {v : List Nat} :
    v ∈ Amaps le D k ↔ v.length = D.length ∧ monoB le D v = true ∧ sumList v = k := by
  simp only [Amaps, List.mem_filter, mem_boxes, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨⟨h1, fun x hx => h4 ▸ le_sumList_of_mem hx⟩, h3, h4⟩

theorem Amaps_nodup (le : γ → γ → Bool) (D : List γ) (k : Nat) : (Amaps le D k).Nodup :=
  nodup_filter _ (boxes_nodup _ _)

/-- The coefficient of `t^k` in `∏_{u ∈ us} C(t^u)`, `C(t) = ∑_j c_j t^j`
(all `u ≥ 1`). -/
def seriesProd (c : Nat → Nat) : List Nat → Nat → Nat
  | [], k => if k = 0 then 1 else 0
  | u :: us, k => sumList ((List.range (k + 1)).map fun j =>
      if u * j ≤ k then c j * seriesProd c us (k - u * j) else 0)

/-- The families `(g_a)_a`, `g_a ∈ M j_a`, with `∑_a u_a j_a = k`. -/
def fams (M : Nat → List (List Nat)) : List Nat → Nat → List (List (List Nat))
  | [], k => if k = 0 then [[]] else []
  | u :: us, k => (List.range (k + 1)).flatMap fun j =>
      if u * j ≤ k then (M j).flatMap fun g => (fams M us (k - u * j)).map (g :: ·) else []

theorem sumList_map_const' {δ : Type} (c : Nat) : ∀ l : List δ, sumList (l.map fun _ => c) = l.length * c
  | [] => by simp [sumList]
  | x :: l => by simp [sumList, sumList_map_const' c l, Nat.succ_mul, Nat.add_comm]

theorem sumList_eq_sum : ∀ l : List Nat, sumList l = l.sum
  | [] => rfl
  | x :: l => by simp [sumList, sumList_eq_sum l]

theorem length_fams (M : Nat → List (List Nat)) : ∀ (us : List Nat) (k : Nat),
    (fams M us k).length = seriesProd (fun j => (M j).length) us k
  | [], k => by by_cases h : k = 0 <;> simp [fams, seriesProd, h]
  | u :: us, k => by
    simp only [fams, seriesProd, List.length_flatMap, ← sumList_eq_sum]
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases h : u * j ≤ k
    · simp only [h, ↓reduceIte, List.length_flatMap, List.length_map,
        length_fams M us, ← sumList_eq_sum]
      rw [sumList_map_const']
    · simp [h]

/-- The weighted size `∑_a u_a |g_a|` of a family. -/
def wsum : List Nat → List (List Nat) → Nat
  | u :: us, g :: G => u * sumList g + wsum us G
  | _, _ => 0

theorem mem_fams {M : Nat → List (List Nat)} (hM : ∀ j g, g ∈ M j → sumList g = j) :
    ∀ (us : List Nat) (k : Nat) (G : List (List Nat)), G ∈ fams M us k →
      G.length = us.length ∧ (∀ g ∈ G, g ∈ M (sumList g)) ∧ wsum us G = k
  | [], k, G, h => by
    by_cases hk : k = 0
    · simp only [fams, hk, ↓reduceIte, List.mem_singleton] at h
      subst h hk; exact ⟨rfl, by simp, rfl⟩
    · simp [fams, hk] at h
  | u :: us, k, G, h => by
    simp only [fams, List.mem_flatMap, List.mem_range] at h
    obtain ⟨j, hj, hG⟩ := h
    by_cases hu : u * j ≤ k
    · simp only [hu, ↓reduceIte, List.mem_flatMap, List.mem_map] at hG
      obtain ⟨g, hg, G', hG', rfl⟩ := hG
      obtain ⟨h1, h2, h3⟩ := mem_fams hM us (k - u * j) G' hG'
      have hs := hM j g hg
      refine ⟨by simp [h1], ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · rw [hs]; exact hg
        · exact h2 g' hg'
      · simp only [wsum, h3, hs]; omega
    · simp [hu] at hG

theorem fams_nodup {M : Nat → List (List Nat)} (hM : ∀ j g, g ∈ M j → sumList g = j)
    (hnd : ∀ j, (M j).Nodup) : ∀ (us : List Nat) (k : Nat), (fams M us k).Nodup
  | [], k => by by_cases hk : k = 0 <;> simp [fams, hk]
  | u :: us, k => by
    apply nodup_flatMap_of List.nodup_range
    · intro j _
      by_cases hu : u * j ≤ k
      · simp only [hu, ↓reduceIte]
        apply nodup_flatMap_of (hnd j)
        · intro g _
          exact nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (fams_nodup hM hnd us _)
        · intro g _ g' _ hgg z hz hz'
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
          obtain ⟨w', _, e⟩ := List.mem_map.mp hz'
          exact hgg (List.cons.inj e).1.symm
      · simp [hu]
    · intro j _ j' _ hjj z hz hz'
      have key : ∀ i, z ∈ (if u * i ≤ k then (M i).flatMap fun g =>
          (fams M us (k - u * i)).map (g :: ·) else []) → ∃ g w, z = g :: w ∧ sumList g = i := by
        intro i hi
        by_cases hu : u * i ≤ k
        · simp only [hu, ↓reduceIte, List.mem_flatMap, List.mem_map] at hi
          obtain ⟨g, hg, w, _, rfl⟩ := hi
          exact ⟨g, w, rfl, hM i g hg⟩
        · simp [hu] at hi
      obtain ⟨g, w, rfl, hg⟩ := key j hz
      obtain ⟨g', w', e, hg'⟩ := key j' hz'
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact hjj (hg ▸ hg')

/-- Counting by an injection between lists without repetitions. -/
theorem length_le_of_inj {A B : Type} [DecidableEq B] (φ : A → B) : ∀ (L : List A) (M : List B),
    L.Nodup → (∀ x ∈ L, ∀ y ∈ L, φ x = φ y → x = y) → (∀ x ∈ L, φ x ∈ M) → L.length ≤ M.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: L, M, hnd, hinj, hsub => by
    obtain ⟨hx, hL⟩ := List.nodup_cons.mp hnd
    have hxM := hsub x List.mem_cons_self
    have ih := length_le_of_inj φ L (M.erase (φ x)) hL
      (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => by
        have hne : φ a ≠ φ x := fun e =>
          hx (hinj a (List.mem_cons_of_mem _ ha) x List.mem_cons_self e ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr (hsub a (List.mem_cons_of_mem _ ha)))
    rw [List.length_erase_of_mem hxM] at ih
    have := List.length_pos_of_mem hxM
    simp only [List.length_cons]; omega

/-- The product poset `X × Q`: list and order. -/
def prodL {α β : Type} (X : List α) (Q : List β) : List (α × β) := X.flatMap fun a => Q.map fun q => (a, q)

def prodLe {α β : Type} (le : α → α → Bool) (leQ : β → β → Bool) (c d : α × β) : Bool :=
  le c.1 d.1 && leQ c.2 d.2

theorem mem_prodL {α β : Type} {X : List α} {Q : List β} {c : α × β} :
    c ∈ prodL X Q ↔ c.1 ∈ X ∧ c.2 ∈ Q := by
  simp only [prodL, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨ha, hq⟩
  · intro h; exact ⟨c.1, h.1, c.2, h.2, rfl⟩

theorem length_prodL {α β : Type} (X : List α) (Q : List β) :
    (prodL X Q).length = X.length * Q.length := by
  induction X with
  | nil => simp [prodL]
  | cons a X ih => simp only [prodL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
                   rw [ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem sumList_prodL {α β : Type} (X : List α) (Q : List β) (F : α × β → Nat) :
    sumList ((prodL X Q).map F) = sumList (X.map fun a => sumList (Q.map fun q => F (a, q))) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [prodL, List.flatMap_cons, List.map_append, sumList_append, List.map_map] at ih ⊢
    rw [ih]; rfl

theorem wsum_map {α : Type} (u : α → Nat) (r : α → List Nat) : ∀ X : List α,
    wsum (X.map u) (X.map r) = sumList (X.map fun a => u a * sumList (r a))
  | [] => rfl
  | a :: X => by simp [wsum, sumList, wsum_map u r X]

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The up-set sizes `u_a = |{v ∈ X : a ≤ v}|`. -/
def upSizes (le : α → α → Bool) (X : List α) : List Nat := X.map fun a => (X.filter (le a)).length

/-- The value `g_a(q)` of a family `G` (one list of values on `Q` per `a ∈ X`). -/
def famVal (X : List α) (Q : List β) (G : List (List Nat)) (a : α) (q : β) : Nat :=
  look 0 Q (look [] X G a) q

/-- The lifted map `f(v,q) = ∑_{a ≤ v} g_a(q)`, as a list of values on `X × Q`. -/
def liftFam (le : α → α → Bool) (X : List α) (Q : List β) (G : List (List Nat)) : List Nat :=
  (prodL X Q).map fun c => Corr.lift X le (famVal X Q G) c.1 c.2

/-- **`prop:qcorrelacion`**, coefficientwise: for finite posets `(X, le)` and
`(Q, leQ)`, and every `k`, the coefficient of `t^k` in `∏_{a ∈ X} A_Q(t^{u_a})`
is at most that of `A_{X × Q}(t)`. The proof counts with the injection
`(g_a)_a ↦ f`, `f(v,q) = ∑_{a ≤ v} g_a(q)`. -/
theorem qcorrelacion (le : α → α → Bool) (leQ : β → β → Bool) (X : List α) (Q : List β)
    (hX : X.Nodup) (hQ : Q.Nodup) (hrefl : ∀ a, le a a = true)
    (hanti : ∀ a b, le a b = true → le b a = true → a = b)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (k : Nat) :
    seriesProd (coefA leQ Q) (upSizes le X) k ≤ coefA (prodLe le leQ) (prodL X Q) k := by
  have hM : ∀ j g, g ∈ Amaps leQ Q j → sumList g = j := fun j g hg => (mem_Amaps.mp hg).2.2
  unfold coefA
  rw [show (fun j => (Amaps leQ Q j).length) = fun j => (Amaps leQ Q j).length from rfl,
    ← length_fams]
  -- the facts about a family in the list
  have hfam : ∀ G ∈ fams (Amaps leQ Q) (upSizes le X) k,
      G.length = X.length ∧ (∀ a ∈ X, (look [] X G a).length = Q.length ∧
        ∀ q ∈ Q, ∀ q' ∈ Q, leQ q q' = true → famVal X Q G a q ≤ famVal X Q G a q') ∧
      wsum (upSizes le X) G = k := by
    intro G hG
    obtain ⟨h1, h2, h3⟩ := mem_fams hM _ _ G hG
    have hl : G.length = X.length := by rw [h1]; simp [upSizes]
    refine ⟨hl, ?_, h3⟩
    intro a ha
    have hrow := mem_Amaps.mp (h2 _ (look_mem [] X G hX hl.symm ha))
    exact ⟨hrow.1, fun q hq q' hq' hle => monoB_look leQ hQ hrow.1.symm hrow.2.1 hq hq' hle⟩
  apply length_le_of_inj (liftFam le X Q) _ _ (fams_nodup hM (Amaps_nodup leQ Q) _ _)
  · -- injectivity (Möbius inversion)
    intro G hG G' hG' e
    obtain ⟨hl, hrow, _⟩ := hfam G hG
    obtain ⟨hl', hrow', _⟩ := hfam G' hG'
    have hlift : ∀ v ∈ X, ∀ q, Corr.lift X le (famVal X Q G) v q = Corr.lift X le (famVal X Q G') v q := by
      intro v hv q
      by_cases hq : q ∈ Q
      · exact (List.map_inj_left.mp e) (v, q) (mem_prodL.mpr ⟨hv, hq⟩)
      · unfold Corr.lift famVal
        rw [sumList_map_zero_on (fun a _ => look_not_mem 0 Q _ q hq),
          sumList_map_zero_on (fun a _ => look_not_mem 0 Q _ q hq)]
    have hg := Corr.lift_inj hX hrefl hanti htrans hlift
    have hrows : ∀ a ∈ X, look [] X G a = look [] X G' a := by
      intro a ha
      rw [← map_look 0 Q (look [] X G a) hQ (hrow a ha).1.symm,
        ← map_look 0 Q (look [] X G' a) hQ (hrow' a ha).1.symm]
      exact List.map_inj_left.mpr fun q _ => hg a ha q
    rw [← map_look [] X G hX hl.symm, ← map_look [] X G' hX hl'.symm]
    exact List.map_inj_left.mpr hrows
  · -- the image consists of order-preserving maps of weight `k`
    intro G hG
    obtain ⟨hl, hrow, hw⟩ := hfam G hG
    apply mem_Amaps.mpr
    refine ⟨by simp [liftFam], ?_, ?_⟩
    · unfold liftFam
      rw [monoB_map_iff]
      intro c hc c' hc' hle
      simp only [prodLe, Bool.and_eq_true] at hle
      exact Corr.lift_mono htrans (fun a ha => (hrow a ha).2) (mem_prodL.mp hc).2
        (mem_prodL.mp hc').2 hle.1 hle.2
    · unfold liftFam
      rw [sumList_prodL, sumList_swap,
        List.map_congr_left (fun q _ => Corr.lift_weight X le (famVal X Q G) q),
        ← sumList_swap]
      rw [← hw, upSizes, ← map_look [] X G hX hl.symm, wsum_map,
        map_look [] X G hX hl.symm]
      apply sumList_map_congr
      intro a ha
      rw [sumList_map_mul_left]
      congr 1
      unfold famVal
      rw [map_look 0 Q _ hQ (hrow a ha).1.symm]

/-- Truncated form: the first `N + 1` coefficients, summed (maps of weight `≤ N`). -/
theorem qcorrelacion_trunc (le : α → α → Bool) (leQ : β → β → Bool) (X : List α) (Q : List β)
    (hX : X.Nodup) (hQ : Q.Nodup) (hrefl : ∀ a, le a a = true)
    (hanti : ∀ a b, le a b = true → le b a = true → a = b)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (N : Nat) :
    sumList ((List.range (N + 1)).map (seriesProd (coefA leQ Q) (upSizes le X))) ≤
      sumList ((List.range (N + 1)).map (coefA (prodLe le leQ) (prodL X Q))) :=
  sumList_map_le fun k _ => qcorrelacion le leQ X Q hX hQ hrefl hanti htrans k

end QCorr

/-! ### The tree instance -/

theorem pre_refl (a : Vertex) : pre a a = true := by simp [pre]

theorem pre_antisymm (a b : Vertex) (h1 : pre a b = true) (h2 : pre b a = true) : a = b := by
  simp only [pre, decide_eq_true_eq] at h1 h2
  exact List.IsPrefix.eq_of_length h1 (Nat.le_antisymm h1.length_le h2.length_le)

theorem pre_trans (a b c : Vertex) (h1 : pre a b = true) (h2 : pre b c = true) : pre a c = true := by
  simp only [pre, decide_eq_true_eq] at h1 h2 ⊢
  exact h1.trans h2

/-- **`prop:qcorrelacion`** for `X = V(S)`, `Q = V(T)` (where `u_a = h_a`, the
hook lengths of `S`). -/
theorem qcorrelacion_tree (S T : Tree) (k : Nat) :
    seriesProd (coefA pre (vertices T)) (upSizes pre (vertices S)) k ≤
      coefA (prodLe pre pre) (prodL (vertices S) (vertices T)) k :=
  qcorrelacion pre pre _ _ (vertices_nodup S) (vertices_nodup T) pre_refl pre_antisymm pre_trans k

/-! ## Checks -/

-- `e(St_2, St_2) = 1064 ≥ e(St_2,C)^3 · e(St_2,C)^3 = 64`
example : linExtCount (St 2) (St 2) = 1064 := by native_decide
example : linExtCount (St 2) C = 2 := by native_decide

-- `A_{V(St_2) × V(L_1)}` against `A_{L_1}(t^3) A_{L_1}(t)^2`, degrees `0..4`
example : (List.range 5).map (fun k => (seriesProd (coefA pre (vertices (L 1)))
    (upSizes pre (vertices (St 2))) k, coefA (prodLe pre pre) (prodL (vertices (St 2))
    (vertices (L 1))) k)) = [(1, 1), (2, 2), (5, 5), (9, 9), (16, 18)] := by native_decide

end Tree
end ShuffleChainBounds
