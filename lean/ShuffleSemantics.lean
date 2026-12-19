/-!
# Semantics of `rankPoly` and `upCounts`; maximal chains (Lean 4 core, no Mathlib)

Self-contained. To keep the file standalone (the companion files each define
their own `Tree` and cannot be imported together) the definitions and lemmas
needed are **copied literally** from
* `ShuffleLattice.lean`  (trees, `sh`, vertices as root paths, `Admissible`,
  `SetEq`, the enumeration `shuffles S T` and the lattice theorem: lines
  `inductive Tree` … `lattice_theorem`, unchanged),
* `ShuffleRank.lean`     (polynomials as coefficient lists, `rankPoly`,
  `sum_rankPoly`, `length_rankPoly`, `rankPoly_reverse`, unchanged),
* `ShuffleFamilies.lean` (`d`, `sh_C`, `St`, `mulAll`, `prodLists`,
  `upCounts`, `sh_S_St`, cells, covers, linear extensions, `linExtCount`,
  `maxChainCount`, unchanged).
Only the enclosing namespace (`ShuffleSemantics`) differs, and lemmas that
occur in two source files with identical statements and proofs are kept once.
Everything after the heading "New material" is new.

Orientation. Lean's admissible sets `A` are down-closed in `S`, up-closed in
`T`; the paper's `B_R` are their complements in `V(S) × V(T)`, and the height of
a shuffle is `h(R) = |B_R| = |V(S)|·|V(T)| - |A|`.

Proved here (new):
* **G1** `cntLen_shuffles : cntLen (shuffles S T) = coeff (rankPoly T S)`:
  coefficient `k` of `rankPoly T S` is the number of admissible `A` with
  `|A| = k`;
  `coeff_rankPoly_height : k ≤ |V(S)|·|V(T)| →
     coeff (rankPoly S T) k = cntLen (shuffles S T) (|V(S)|·|V(T)| - k)`,
  i.e. coefficient `k` of `rankPoly S T` is the number of shuffles of height
  `k` (paper, Prop. `prop:qrec`);
  `shuffles_mem_nodup` (entries are duplicate-free, so length = cardinality),
  bundled in `rankPoly_semantics`. Auxiliary: `coeff_polyMul` (coefficients
  of a product are the convolution), `length_vertices`, `vertices_nodup`.
* **G2** `ideals S` (read off `shuffles S (node [])`) enumerates the ideals
  (down-sets) of `V(S)`: `ideals_sound`, `ideals_complete`, `ideals_inj`,
  `ideals_nodup`, `ideals_mem_nodup`, `length_ideals` (`= d S`);
  `upList_perm_upCounts : (upList S).Perm (upCounts S)` where
  `upList S = (ideals S).map (cntSup (ideals S))` and `cntSup L I` counts the
  entries of `L` containing `I`: `upCounts S` is, as a multiset, the list of
  `|↑I|` over the ideals `I`. Hence `sh_S_St_ideals :
  sh S (St m) = Σ_{I ∈ ideals S} |↑I|^m`. Bundled in `upCounts_semantics`.
* **G3** `maxChainCount_eq_linExtCount : maxChainCount S T = linExtCount S T`
  for all `S`, `T` (previously only checked on examples), via the step
  bijection `newCells_perm`.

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

/-- Equality as sets. -/
def SetEq (A B : Shuffle) : Prop := ∀ p, p ∈ A ↔ p ∈ B

/-! ## The enumeration -/

/-- The column `{root} × VT`. -/
def column (VT : List Vertex) : Shuffle := VT.map fun t => ([], t)

def tagS (i : Nat) (A : Shuffle) : Shuffle := A.map fun p => (i :: p.1, p.2)
def tagT (j : Nat) (A : Shuffle) : Shuffle := A.map fun p => (p.1, j :: p.2)

/-- All concatenations `A ++ B`, `A ∈ L`, `B ∈ M`. -/
def product : List Shuffle → List Shuffle → List Shuffle
  | [], _ => []
  | A :: L, M => M.map (A ++ ·) ++ product L M

/-- Disjoint unions of one choice per child, children indexed from `i`, `S` side. -/
def prodS : Nat → List (List Shuffle) → List Shuffle
  | _, [] => [[]]
  | i, L :: Ls => product (L.map (tagS i)) (prodS (i + 1) Ls)

/-- Same on the `T` side. -/
def prodT : Nat → List (List Shuffle) → List Shuffle
  | _, [] => [[]]
  | j, L :: Ls => product (L.map (tagT j)) (prodT (j + 1) Ls)

/-- The shuffles of `S` and `T`: root pair in (whole root column, then one
shuffle per child of `S`) or root pair out (one shuffle per child of `T`). -/
def shuffles : Tree → Tree → List Shuffle
  | node ss, node ts =>
    (prodS 0 (ss.map fun s => shuffles s (node ts))).map (fun A => column (vertices (node ts)) ++ A)
    ++ prodT 0 (ts.map fun t => shuffles (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-! ## Basic lemmas about the building blocks -/

theorem mem_product {L M : List Shuffle} {C : Shuffle} :
    C ∈ product L M ↔ ∃ A ∈ L, ∃ B ∈ M, C = A ++ B := by
  induction L with
  | nil => simp [product]
  | cons A L ih =>
    simp only [product, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨B, hB, rfl⟩ | ⟨A', hA', B, hB, rfl⟩)
      · exact ⟨A, Or.inl rfl, B, hB, rfl⟩
      · exact ⟨A', Or.inr hA', B, hB, rfl⟩
    · rintro ⟨A', rfl | hA', B, hB, rfl⟩
      · exact Or.inl ⟨B, hB, rfl⟩
      · exact Or.inr ⟨A', hA', B, hB, rfl⟩

theorem length_product (L M : List Shuffle) : (product L M).length = L.length * M.length := by
  induction L with
  | nil => simp [product]
  | cons A L ih => simp [product, ih, Nat.add_mul, Nat.add_comm]

theorem length_prodS : ∀ (i : Nat) (Ls : List (List Shuffle)),
    (prodS i Ls).length = prodList (Ls.map List.length)
  | _, [] => rfl
  | i, L :: Ls => by
    simp only [prodS, length_product, List.length_map, List.map, prodList, length_prodS (i + 1) Ls]

theorem length_prodT : ∀ (j : Nat) (Ls : List (List Shuffle)),
    (prodT j Ls).length = prodList (Ls.map List.length)
  | _, [] => rfl
  | j, L :: Ls => by
    simp only [prodT, length_product, List.length_map, List.map, prodList, length_prodT (j + 1) Ls]

theorem mem_column {VT : List Vertex} {p : Vertex × Vertex} :
    p ∈ column VT ↔ p.1 = [] ∧ p.2 ∈ VT := by
  simp only [column, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.2, h2, by cases p; simp_all⟩

theorem mem_tagS {i : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ tagS i A ↔ ∃ s', s = i :: s' ∧ (s', t) ∈ A := by
  simp only [tagS, List.mem_map]
  constructor
  · rintro ⟨⟨s', t'⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s', rfl, h⟩
  · rintro ⟨s', rfl, h⟩; exact ⟨(s', t), h, rfl⟩

theorem mem_tagT {j : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ tagT j A ↔ ∃ t', t = j :: t' ∧ (s, t') ∈ A := by
  simp only [tagT, List.mem_map]
  constructor
  · rintro ⟨⟨s', t'⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t', rfl, h⟩
  · rintro ⟨t', rfl, h⟩; exact ⟨(s, t'), h, rfl⟩

theorem cons_mem_tagS {i : Nat} {A : Shuffle} {s t : Vertex} :
    (i :: s, t) ∈ tagS i A ↔ (s, t) ∈ A := by
  rw [mem_tagS]
  constructor
  · rintro ⟨s', he, h⟩; cases he; exact h
  · intro h; exact ⟨s, rfl, h⟩

theorem cons_mem_tagT {j : Nat} {A : Shuffle} {s t : Vertex} :
    (s, j :: t) ∈ tagT j A ↔ (s, t) ∈ A := by
  rw [mem_tagT]
  constructor
  · rintro ⟨t', he, h⟩; cases he; exact h
  · intro h; exact ⟨t, rfl, h⟩

/-- Every pair of a member of `prodS i Ls` has first coordinate `k :: _` with `i ≤ k`. -/
theorem head_of_mem_prodS : ∀ {i : Nat} {Ls : List (List Shuffle)} {A : Shuffle},
    A ∈ prodS i Ls → ∀ p ∈ A, ∃ k w, p.1 = k :: w ∧ i ≤ k
  | _, [], A, hA, p, hp => by
    simp [prodS] at hA; subst hA; cases hp
  | i, L :: Ls, A, hA, p, hp => by
    simp only [prodS] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hA1
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact ⟨i, q.1, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hA2 p h
      exact ⟨k, w, hk, by omega⟩

theorem head_of_mem_prodT : ∀ {j : Nat} {Ls : List (List Shuffle)} {A : Shuffle},
    A ∈ prodT j Ls → ∀ p ∈ A, ∃ k w, p.2 = k :: w ∧ j ≤ k
  | _, [], A, hA, p, hp => by
    simp [prodT] at hA; subst hA; cases hp
  | j, L :: Ls, A, hA, p, hp => by
    simp only [prodT] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hA1
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact ⟨j, q.2, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hA2 p h
      exact ⟨k, w, hk, by omega⟩

/-! ## (a) Counting: `(shuffles S T).length = sh S T` -/

theorem prodList_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : prodList (l.map f) = prodList (l.map g) := by
  rw [List.map_congr_left h]

theorem length_shuffles_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n → (shuffles S T).length = sh S T := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        rw [shuffles.eq_1, sh.eq_1, List.length_append, List.length_map, length_prodS, length_prodT,
            List.map_map, List.map_map]
        congr 1
        · apply prodList_map_congr
          intro s hs
          have := size_lt_of_mem hs
          exact ih _ (by omega) s (node ts) rfl
        · apply prodList_map_congr
          intro t ht
          have := size_lt_of_mem ht
          exact ih _ (by omega) (node ss) t rfl

/-- **(a)** The enumeration has exactly `sh S T` entries. -/
theorem length_shuffles (S T : Tree) : (shuffles S T).length = sh S T :=
  length_shuffles_aux _ S T rfl


/-! ## (b) Soundness: every member of `shuffles S T` is admissible -/

theorem admissibleF_tagS {V VT : List Vertex} {B : Shuffle} {i : Nat}
    (h : AdmissibleF V VT B) : AdmissibleF (V.map (i :: ·)) VT (tagS i B) where
  sub := by
    rintro ⟨s, t⟩ hp
    obtain ⟨s', rfl, hs'⟩ := mem_tagS.mp hp
    obtain ⟨h1, h2⟩ := h.sub _ hs'
    exact ⟨List.mem_map.mpr ⟨s', h1, rfl⟩, h2⟩
  down := by
    rintro ⟨s, t⟩ hp s'' hs'' hpre
    obtain ⟨s', rfl, hs'⟩ := mem_tagS.mp hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs''
    rw [List.cons_prefix_cons] at hpre
    exact cons_mem_tagS.mpr (h.down _ hs' u hu hpre.2)
  up := by
    rintro ⟨s, t⟩ hp t' ht' hpre
    obtain ⟨s', rfl, hs'⟩ := mem_tagS.mp hp
    exact cons_mem_tagS.mpr (h.up _ hs' t' ht' hpre)

theorem admissibleF_tagT {VS V : List Vertex} {B : Shuffle} {j : Nat}
    (h : AdmissibleF VS V B) : AdmissibleF VS (V.map (j :: ·)) (tagT j B) where
  sub := by
    rintro ⟨s, t⟩ hp
    obtain ⟨t', rfl, ht'⟩ := mem_tagT.mp hp
    obtain ⟨h1, h2⟩ := h.sub _ ht'
    exact ⟨h1, List.mem_map.mpr ⟨t', h2, rfl⟩⟩
  down := by
    rintro ⟨s, t⟩ hp s' hs' hpre
    obtain ⟨t', rfl, ht'⟩ := mem_tagT.mp hp
    exact cons_mem_tagT.mpr (h.down _ ht' s' hs' hpre)
  up := by
    rintro ⟨s, t⟩ hp t'' ht'' hpre
    obtain ⟨t', rfl, ht'⟩ := mem_tagT.mp hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht''
    rw [List.cons_prefix_cons] at hpre
    exact cons_mem_tagT.mpr (h.up _ ht' u hu hpre.2)

theorem admissibleF_append_S {V1 V2 VT : List Vertex} {A1 A2 : Shuffle}
    (h1 : AdmissibleF V1 VT A1) (h2 : AdmissibleF V2 VT A2)
    (sep : ∀ s ∈ V1, ∀ s' ∈ V2, ¬ s' <+: s ∧ ¬ s <+: s') :
    AdmissibleF (V1 ++ V2) VT (A1 ++ A2) where
  sub := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨List.mem_append_left _ (h1.sub p h).1, (h1.sub p h).2⟩
    · exact ⟨List.mem_append_right _ (h2.sub p h).1, (h2.sub p h).2⟩
  down := by
    intro p hp s' hs' hpre
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp hs' with hs' | hs'
      · exact List.mem_append_left _ (h1.down p h s' hs' hpre)
      · exact absurd hpre (sep _ (h1.sub p h).1 _ hs').1
    · rcases List.mem_append.mp hs' with hs' | hs'
      · exact absurd hpre (sep _ hs' _ (h2.sub p h).1).2
      · exact List.mem_append_right _ (h2.down p h s' hs' hpre)
  up := by
    intro p hp t' ht' hpre
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ (h1.up p h t' ht' hpre)
    · exact List.mem_append_right _ (h2.up p h t' ht' hpre)

theorem admissibleF_append_T {VS V1 V2 : List Vertex} {A1 A2 : Shuffle}
    (h1 : AdmissibleF VS V1 A1) (h2 : AdmissibleF VS V2 A2)
    (sep : ∀ t ∈ V1, ∀ t' ∈ V2, ¬ t' <+: t ∧ ¬ t <+: t') :
    AdmissibleF VS (V1 ++ V2) (A1 ++ A2) where
  sub := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨(h1.sub p h).1, List.mem_append_left _ (h1.sub p h).2⟩
    · exact ⟨(h2.sub p h).1, List.mem_append_right _ (h2.sub p h).2⟩
  down := by
    intro p hp s' hs' hpre
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_append_left _ (h1.down p h s' hs' hpre)
    · exact List.mem_append_right _ (h2.down p h s' hs' hpre)
  up := by
    intro p hp t' ht' hpre
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp ht' with ht' | ht'
      · exact List.mem_append_left _ (h1.up p h t' ht' hpre)
      · exact absurd hpre (sep _ (h1.sub p h).2 _ ht').2
    · rcases List.mem_append.mp ht' with ht' | ht'
      · exact absurd hpre (sep _ ht' _ (h2.sub p h).2).1
      · exact List.mem_append_right _ (h2.up p h t' ht' hpre)

/-- Root pair in: add the whole root column. -/
theorem admissibleF_root_S {VF VT : List Vertex} {A : Shuffle}
    (h : AdmissibleF VF VT A) (hne : ∀ s ∈ VF, s ≠ []) :
    AdmissibleF ([] :: VF) VT (column VT ++ A) where
  sub := by
    intro p hp
    rcases List.mem_append.mp hp with hc | hA
    · obtain ⟨h1, h2⟩ := mem_column.mp hc
      exact ⟨h1 ▸ List.mem_cons_self, h2⟩
    · exact ⟨List.mem_cons_of_mem _ (h.sub p hA).1, (h.sub p hA).2⟩
  down := by
    intro p hp s' hs' hpre
    rcases List.mem_cons.mp hs' with rfl | hs'
    · apply List.mem_append_left
      apply mem_column.mpr
      refine ⟨rfl, ?_⟩
      rcases List.mem_append.mp hp with hc | hA
      · exact (mem_column.mp hc).2
      · exact (h.sub p hA).2
    · rcases List.mem_append.mp hp with hc | hA
      · exfalso
        have h1 := (mem_column.mp hc).1
        rw [h1, List.prefix_nil] at hpre
        exact hne s' hs' hpre
      · exact List.mem_append_right _ (h.down p hA s' hs' hpre)
  up := by
    intro p hp t' ht' _
    rcases List.mem_append.mp hp with hc | hA
    · exact List.mem_append_left _ (mem_column.mpr ⟨(mem_column.mp hc).1, ht'⟩)
    · exact List.mem_append_right _ (h.up p hA t' ht' ‹_›)

/-- Root pair out: the root row is empty, nothing to add. -/
theorem admissibleF_root_T {VS VF : List Vertex} {A : Shuffle}
    (h : AdmissibleF VS VF A) (hne : ∀ t ∈ VF, t ≠ []) :
    AdmissibleF VS ([] :: VF) A where
  sub := fun p hp => ⟨(h.sub p hp).1, List.mem_cons_of_mem _ (h.sub p hp).2⟩
  down := h.down
  up := by
    intro p hp t' ht' hpre
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exfalso
      rw [List.prefix_nil] at hpre
      exact hne _ (h.sub p hp).2 hpre
    · exact h.up p hp t' ht' hpre

theorem sound_prodS {T : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B ∈ shuffles c T, AdmissibleF (vertices c) (vertices T) B) →
      ∀ (i : Nat), ∀ A ∈ prodS i (cs.map fun c => shuffles c T),
        AdmissibleF (withIdx i (cs.map vertices)) (vertices T) A
  | [], _, i, A, hA => by
    simp [prodS] at hA; subst hA
    exact AdmissibleF.mk (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
  | c :: cs, ih, i, A, hA => by
    simp only [List.map, prodS] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA1
    have h1 := admissibleF_tagS (i := i) (ih c List.mem_cons_self B hB)
    have h2 := sound_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1) A2 hA2
    simp only [List.map, withIdx]
    exact admissibleF_append_S h1 h2 sep_withIdx

theorem sound_prodT {S : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B ∈ shuffles S c, AdmissibleF (vertices S) (vertices c) B) →
      ∀ (j : Nat), ∀ A ∈ prodT j (cs.map fun c => shuffles S c),
        AdmissibleF (vertices S) (withIdx j (cs.map vertices)) A
  | [], _, j, A, hA => by
    simp [prodT] at hA; subst hA
    exact AdmissibleF.mk (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
  | c :: cs, ih, j, A, hA => by
    simp only [List.map, prodT] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA1
    have h1 := admissibleF_tagT (j := j) (ih c List.mem_cons_self B hB)
    have h2 := sound_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1) A2 hA2
    simp only [List.map, withIdx]
    exact admissibleF_append_T h1 h2 sep_withIdx

theorem shuffles_sound_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n → ∀ B ∈ shuffles S T, Admissible S T B := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        intro B hB
        rw [shuffles.eq_1] at hB
        unfold Admissible
        rcases List.mem_append.mp hB with h | h
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h
          have hadm := sound_prodS (T := node ts)
            (fun s hs => by
              have := size_lt_of_mem hs
              exact ih _ (by omega) s (node ts) rfl) 0 A hA
          rw [vertices.eq_1 ss]
          exact admissibleF_root_S hadm (fun s hs => ne_nil_of_mem_withIdx hs)
        · have hadm := sound_prodT (S := node ss)
            (fun t ht => by
              have := size_lt_of_mem ht
              exact ih _ (by omega) (node ss) t rfl) 0 B h
          rw [vertices.eq_1 ts]
          exact admissibleF_root_T hadm (fun t ht => ne_nil_of_mem_withIdx ht)

/-- **(b)** Every entry of `shuffles S T` is an admissible subset of `V(S) × V(T)`. -/
theorem shuffles_sound (S T : Tree) : ∀ B ∈ shuffles S T, Admissible S T B :=
  shuffles_sound_aux _ S T rfl


/-! ## (c) Completeness: every admissible subset is enumerated -/

/-- Does the path start with `i`? -/
def headIs (i : Nat) : Vertex → Bool
  | k :: _ => k == i
  | [] => false

theorem headIs_iff {i : Nat} {v : Vertex} : headIs i v = true ↔ ∃ w, v = i :: w := by
  cases v with
  | nil => simp [headIs]
  | cons k w =>
    simp only [headIs, beq_iff_eq, List.cons.injEq]
    constructor
    · rintro rfl; exact ⟨w, rfl, rfl⟩
    · rintro ⟨w', rfl, _⟩; rfl

/-- Restriction to the `i`-th child subtree of `S`, with the index stripped. -/
def untagS (i : Nat) (A : Shuffle) : Shuffle :=
  A.filterMap fun p => match p with
    | (k :: s, t) => if k = i then some (s, t) else none
    | ([], _) => none

/-- Restriction to the `j`-th child subtree of `T`, with the index stripped. -/
def untagT (j : Nat) (A : Shuffle) : Shuffle :=
  A.filterMap fun p => match p with
    | (s, k :: t) => if k = j then some (s, t) else none
    | (_, []) => none

/-- The pairs whose `S` coordinate does not start with `i`. -/
def restS (i : Nat) (A : Shuffle) : Shuffle := A.filter fun p => !(headIs i p.1)
/-- The pairs whose `T` coordinate does not start with `j`. -/
def restT (j : Nat) (A : Shuffle) : Shuffle := A.filter fun p => !(headIs j p.2)
/-- The pairs not in the root row of `S`. -/
def nonroot (A : Shuffle) : Shuffle := A.filter fun p => !(p.1.isEmpty)

theorem mem_untagS {i : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ untagS i A ↔ (i :: s, t) ∈ A := by
  simp only [untagS, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s0, t0⟩, h, hf⟩
    cases s0 with
    | nil => simp at hf
    | cons k s0 =>
      simp only at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        subst ‹k = i›; exact h
      · simp at hf
  · intro h
    exact ⟨(i :: s, t), h, by simp⟩

theorem mem_untagT {j : Nat} {A : Shuffle} {s t : Vertex} :
    (s, t) ∈ untagT j A ↔ (s, j :: t) ∈ A := by
  simp only [untagT, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s0, t0⟩, h, hf⟩
    cases t0 with
    | nil => simp at hf
    | cons k t0 =>
      simp only at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        subst ‹k = j›; exact h
      · simp at hf
  · intro h
    exact ⟨(s, j :: t), h, by simp⟩

theorem mem_restS {i : Nat} {A : Shuffle} {p : Vertex × Vertex} :
    p ∈ restS i A ↔ p ∈ A ∧ ∀ w, p.1 ≠ i :: w := by
  simp only [restS, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun w hw => ?_⟩
    have := headIs_iff.mpr ⟨w, hw⟩
    rw [this] at hh; cases hh
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    cases hc : headIs i p.1
    · rfl
    · obtain ⟨w, hw⟩ := headIs_iff.mp hc
      exact absurd hw (hh w)

theorem mem_restT {j : Nat} {A : Shuffle} {p : Vertex × Vertex} :
    p ∈ restT j A ↔ p ∈ A ∧ ∀ w, p.2 ≠ j :: w := by
  simp only [restT, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun w hw => ?_⟩
    have := headIs_iff.mpr ⟨w, hw⟩
    rw [this] at hh; cases hh
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    cases hc : headIs j p.2
    · rfl
    · obtain ⟨w, hw⟩ := headIs_iff.mp hc
      exact absurd hw (hh w)

theorem mem_nonroot {A : Shuffle} {p : Vertex × Vertex} :
    p ∈ nonroot A ↔ p ∈ A ∧ p.1 ≠ [] := by
  simp [nonroot, List.mem_filter]

theorem complete_prodS {T : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ A, AdmissibleF (vertices c) (vertices T) A → ∃ B ∈ shuffles c T, SetEq A B) →
      ∀ (i : Nat) (A : Shuffle), AdmissibleF (withIdx i (cs.map vertices)) (vertices T) A →
        ∃ B ∈ prodS i (cs.map fun c => shuffles c T), SetEq A B
  | [], _, i, A, hA =>
    ⟨[], by simp [prodS], fun p => ⟨fun hp => absurd (hA.sub p hp).1 (by simp [withIdx]),
                                    fun hp => nomatch hp⟩⟩
  | c :: cs, ih, i, A, hA => by
    have hA1 : AdmissibleF (vertices c) (vertices T) (untagS i A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        rintro ⟨s, t⟩ hp
        have hp' := mem_untagS.mp hp
        obtain ⟨h1, h2⟩ := hA.sub _ hp'
        exact ⟨cons_mem_withIdx.mp h1, h2⟩
      ·
        rintro ⟨s, t⟩ hp s' hs' hpre
        have hp' := mem_untagS.mp hp
        have hs'' : i :: s' ∈ withIdx i ((c :: cs).map vertices) := cons_mem_withIdx.mpr hs'
        exact mem_untagS.mpr (hA.down _ hp' (i :: s') hs'' (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))
      ·
        rintro ⟨s, t⟩ hp t' ht' hpre
        exact mem_untagS.mpr (hA.up _ (mem_untagS.mp hp) t' ht' hpre)
    have hA2 : AdmissibleF (withIdx (i + 1) (cs.map vertices)) (vertices T) (restS i A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        intro p hp
        obtain ⟨hp', hh⟩ := mem_restS.mp hp
        obtain ⟨h1, h2⟩ := hA.sub p hp'
        refine ⟨?_, h2⟩
        simp only [List.map, withIdx, List.mem_append, List.mem_map] at h1
        rcases h1 with ⟨w, _, hw⟩ | h1
        · exact absurd hw.symm (hh w)
        · exact h1
      ·
        intro p hp s' hs' hpre
        obtain ⟨hp', _⟩ := mem_restS.mp hp
        have hs'' : s' ∈ withIdx i ((c :: cs).map vertices) := by
          simp only [List.map, withIdx]; exact List.mem_append_right _ hs'
        refine mem_restS.mpr ⟨hA.down p hp' s' hs'' hpre, ?_⟩
        obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx hs'
        intro w' he; simp only [List.cons.injEq] at he; omega
      ·
        intro p hp t' ht' hpre
        obtain ⟨hp', hh⟩ := mem_restS.mp hp
        exact mem_restS.mpr ⟨hA.up p hp' t' ht' hpre, hh⟩
    obtain ⟨B1, hB1, e1⟩ := ih c List.mem_cons_self _ hA1
    obtain ⟨B2, hB2, e2⟩ :=
      complete_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1) _ hA2
    refine ⟨tagS i B1 ++ B2, ?_, ?_⟩
    · simp only [List.map, prodS]
      exact mem_product.mpr ⟨_, List.mem_map.mpr ⟨B1, hB1, rfl⟩, B2, hB2, rfl⟩
    · rintro ⟨s, t⟩
      rw [List.mem_append, mem_tagS]
      constructor
      · intro hp
        obtain ⟨k, w, hk, _⟩ := head_of_mem_withIdx (hA.sub _ hp).1
        simp only at hk; subst hk
        by_cases hki : k = i
        · subst hki
          exact Or.inl ⟨w, rfl, (e1 (w, t)).mp (mem_untagS.mpr hp)⟩
        · refine Or.inr ((e2 _).mp (mem_restS.mpr ⟨hp, fun w' he => hki ?_⟩))
          simp only [List.cons.injEq] at he; exact he.1
      · rintro (⟨s', rfl, h⟩ | h)
        · exact mem_untagS.mp ((e1 _).mpr h)
        · exact (mem_restS.mp ((e2 _).mpr h)).1

theorem complete_prodT {S : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ A, AdmissibleF (vertices S) (vertices c) A → ∃ B ∈ shuffles S c, SetEq A B) →
      ∀ (j : Nat) (A : Shuffle), AdmissibleF (vertices S) (withIdx j (cs.map vertices)) A →
        ∃ B ∈ prodT j (cs.map fun c => shuffles S c), SetEq A B
  | [], _, j, A, hA =>
    ⟨[], by simp [prodT], fun p => ⟨fun hp => absurd (hA.sub p hp).2 (by simp [withIdx]),
                                    fun hp => nomatch hp⟩⟩
  | c :: cs, ih, j, A, hA => by
    have hA1 : AdmissibleF (vertices S) (vertices c) (untagT j A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        rintro ⟨s, t⟩ hp
        have hp' := mem_untagT.mp hp
        obtain ⟨h1, h2⟩ := hA.sub _ hp'
        exact ⟨h1, cons_mem_withIdx.mp h2⟩
      ·
        rintro ⟨s, t⟩ hp s' hs' hpre
        exact mem_untagT.mpr (hA.down _ (mem_untagT.mp hp) s' hs' hpre)
      ·
        rintro ⟨s, t⟩ hp t' ht' hpre
        have hp' := mem_untagT.mp hp
        have ht'' : j :: t' ∈ withIdx j ((c :: cs).map vertices) := cons_mem_withIdx.mpr ht'
        exact mem_untagT.mpr (hA.up _ hp' (j :: t') ht'' (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))
    have hA2 : AdmissibleF (vertices S) (withIdx (j + 1) (cs.map vertices)) (restT j A) := by
      refine AdmissibleF.mk ?_ ?_ ?_
      ·
        intro p hp
        obtain ⟨hp', hh⟩ := mem_restT.mp hp
        obtain ⟨h1, h2⟩ := hA.sub p hp'
        refine ⟨h1, ?_⟩
        simp only [List.map, withIdx, List.mem_append, List.mem_map] at h2
        rcases h2 with ⟨w, _, hw⟩ | h2
        · exact absurd hw.symm (hh w)
        · exact h2
      ·
        intro p hp s' hs' hpre
        obtain ⟨hp', hh⟩ := mem_restT.mp hp
        exact mem_restT.mpr ⟨hA.down p hp' s' hs' hpre, hh⟩
      ·
        intro p hp t' ht' hpre
        obtain ⟨hp', _⟩ := mem_restT.mp hp
        have ht'' : t' ∈ withIdx j ((c :: cs).map vertices) := by
          simp only [List.map, withIdx]; exact List.mem_append_right _ ht'
        refine mem_restT.mpr ⟨hA.up p hp' t' ht'' hpre, ?_⟩
        obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx ht'
        intro w' he; simp only [List.cons.injEq] at he; omega
    obtain ⟨B1, hB1, e1⟩ := ih c List.mem_cons_self _ hA1
    obtain ⟨B2, hB2, e2⟩ :=
      complete_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1) _ hA2
    refine ⟨tagT j B1 ++ B2, ?_, ?_⟩
    · simp only [List.map, prodT]
      exact mem_product.mpr ⟨_, List.mem_map.mpr ⟨B1, hB1, rfl⟩, B2, hB2, rfl⟩
    · rintro ⟨s, t⟩
      rw [List.mem_append, mem_tagT]
      constructor
      · intro hp
        obtain ⟨k, w, hk, _⟩ := head_of_mem_withIdx (hA.sub _ hp).2
        simp only at hk; subst hk
        by_cases hkj : k = j
        · subst hkj
          exact Or.inl ⟨w, rfl, (e1 (s, w)).mp (mem_untagT.mpr hp)⟩
        · refine Or.inr ((e2 _).mp (mem_restT.mpr ⟨hp, fun w' he => hkj ?_⟩))
          simp only [List.cons.injEq] at he; exact he.1
      · rintro (⟨t', rfl, h⟩ | h)
        · exact mem_untagT.mp ((e1 _).mpr h)
        · exact (mem_restT.mp ((e2 _).mpr h)).1

theorem root_mem_vertices (T : Tree) : [] ∈ vertices T := by
  cases T with
  | node cs => rw [vertices.eq_1]; exact List.mem_cons_self

theorem shuffles_complete_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n →
      ∀ A, Admissible S T A → ∃ B ∈ shuffles S T, SetEq A B := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        intro A hA
        unfold Admissible at hA
        rw [shuffles.eq_1]
        by_cases hroot : ([], []) ∈ A
        · -- root pair in: strip the root column, recurse into the children of S
          rw [vertices.eq_1 ss] at hA
          have hA' : AdmissibleF (withIdx 0 (ss.map vertices)) (vertices (node ts)) (nonroot A) := by
            refine AdmissibleF.mk ?_ ?_ ?_
            ·
              intro p hp
              obtain ⟨hp', hne⟩ := mem_nonroot.mp hp
              obtain ⟨h1, h2⟩ := hA.sub p hp'
              refine ⟨?_, h2⟩
              rcases List.mem_cons.mp h1 with h1 | h1
              · exact absurd h1 hne
              · exact h1
            ·
              intro p hp s' hs' hpre
              obtain ⟨hp', _⟩ := mem_nonroot.mp hp
              exact mem_nonroot.mpr
                ⟨hA.down p hp' s' (List.mem_cons_of_mem _ hs') hpre, ne_nil_of_mem_withIdx hs'⟩
            ·
              intro p hp t' ht' hpre
              obtain ⟨hp', hne⟩ := mem_nonroot.mp hp
              exact mem_nonroot.mpr ⟨hA.up p hp' t' ht' hpre, hne⟩
          obtain ⟨B', hB', e⟩ := complete_prodS (T := node ts)
            (fun s hs => by
              have := size_lt_of_mem hs
              exact ih _ (by omega) s (node ts) rfl) 0 _ hA'
          refine ⟨column (vertices (node ts)) ++ B',
            List.mem_append_left _ (List.mem_map.mpr ⟨B', hB', rfl⟩), ?_⟩
          rintro ⟨s, t⟩
          rw [List.mem_append, mem_column]
          constructor
          · intro hp
            cases s with
            | nil => exact Or.inl ⟨rfl, (hA.sub _ hp).2⟩
            | cons k s => exact Or.inr ((e _).mp (mem_nonroot.mpr ⟨hp, by simp⟩))
          · rintro (⟨hs, ht⟩ | h)
            · simp only at hs ht; subst hs
              exact hA.up ([], []) hroot t ht List.nil_prefix
            · exact (mem_nonroot.mp ((e _).mpr h)).1
        · -- root pair out: the root row is empty, recurse into the children of T
          rw [vertices.eq_1 ts] at hA
          have hA'' : AdmissibleF (vertices (node ss)) (withIdx 0 (ts.map vertices)) A := by
            refine AdmissibleF.mk ?_ ?_ ?_
            ·
              intro p hp
              obtain ⟨h1, h2⟩ := hA.sub p hp
              refine ⟨h1, ?_⟩
              rcases List.mem_cons.mp h2 with h2 | h2
              · exfalso
                have := hA.down p hp [] (root_mem_vertices _) List.nil_prefix
                rw [h2] at this
                exact hroot this
              · exact h2
            · exact hA.down
            · exact fun p hp t' ht' hpre => hA.up p hp t' (List.mem_cons_of_mem _ ht') hpre
          obtain ⟨B, hB, e⟩ := complete_prodT (S := node ss)
            (fun t ht => by
              have := size_lt_of_mem ht
              exact ih _ (by omega) (node ss) t rfl) 0 A hA''
          exact ⟨B, List.mem_append_right _ hB, e⟩

/-- **(c)** Every admissible subset of `V(S) × V(T)` is set-equal to an entry of `shuffles S T`. -/
theorem shuffles_complete (S T : Tree) :
    ∀ A, Admissible S T A → ∃ B ∈ shuffles S T, SetEq A B :=
  shuffles_complete_aux _ S T rfl

/-! ## (d) Injectivity: set-equal entries are equal -/

theorem subset_tagS_of_append {i : Nat} {C1 C2 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD2 : D2 ∈ prodS (i + 1) Ls) (h : ∀ p ∈ tagS i C1, p ∈ tagS i C2 ++ D2) :
    ∀ p ∈ C1, p ∈ C2 := by
  rintro ⟨s, t⟩ hp
  rcases List.mem_append.mp (h _ (cons_mem_tagS.mpr hp)) with h' | h'
  · exact cons_mem_tagS.mp h'
  · obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hD2 _ h'
    simp only [List.cons.injEq] at hk; omega

theorem subset_rest_of_append {i : Nat} {C2 D1 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD1 : D1 ∈ prodS (i + 1) Ls) (h : ∀ p ∈ D1, p ∈ tagS i C2 ++ D2) :
    ∀ p ∈ D1, p ∈ D2 := by
  intro p hp
  rcases List.mem_append.mp (h p hp) with h' | h'
  · exfalso
    obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hD1 p hp
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h'
    rw [← hq] at hk
    simp only [List.cons.injEq] at hk; omega
  · exact h'

theorem subset_tagT_of_append {j : Nat} {C1 C2 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD2 : D2 ∈ prodT (j + 1) Ls) (h : ∀ p ∈ tagT j C1, p ∈ tagT j C2 ++ D2) :
    ∀ p ∈ C1, p ∈ C2 := by
  rintro ⟨s, t⟩ hp
  rcases List.mem_append.mp (h _ (cons_mem_tagT.mpr hp)) with h' | h'
  · exact cons_mem_tagT.mp h'
  · obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hD2 _ h'
    simp only [List.cons.injEq] at hk; omega

theorem subset_restT_of_append {j : Nat} {C2 D1 D2 : Shuffle} {Ls : List (List Shuffle)}
    (hD1 : D1 ∈ prodT (j + 1) Ls) (h : ∀ p ∈ D1, p ∈ tagT j C2 ++ D2) :
    ∀ p ∈ D1, p ∈ D2 := by
  intro p hp
  rcases List.mem_append.mp (h p hp) with h' | h'
  · exfalso
    obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hD1 p hp
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h'
    rw [← hq] at hk
    simp only [List.cons.injEq] at hk; omega
  · exact h'

theorem inj_prodS {T : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B1 ∈ shuffles c T, ∀ B2 ∈ shuffles c T, SetEq B1 B2 → B1 = B2) →
      ∀ (i : Nat), ∀ B1 ∈ prodS i (cs.map fun c => shuffles c T),
        ∀ B2 ∈ prodS i (cs.map fun c => shuffles c T), SetEq B1 B2 → B1 = B2
  | [], _, i, B1, h1, B2, h2, _ => by
    simp [prodS] at h1 h2; rw [h1, h2]
  | c :: cs, ih, i, B1, h1, B2, h2, e => by
    simp only [List.map, prodS] at h1 h2
    obtain ⟨A1, hA1, D1, hD1, rfl⟩ := mem_product.mp h1
    obtain ⟨C1, hC1, rfl⟩ := List.mem_map.mp hA1
    obtain ⟨A2, hA2, D2, hD2, rfl⟩ := mem_product.mp h2
    obtain ⟨C2, hC2, rfl⟩ := List.mem_map.mp hA2
    have eC : SetEq C1 C2 := fun p =>
      ⟨subset_tagS_of_append hD2 (fun q hq => (e q).mp (List.mem_append_left _ hq)) p,
       subset_tagS_of_append hD1 (fun q hq => (e q).mpr (List.mem_append_left _ hq)) p⟩
    have eD : SetEq D1 D2 := fun p =>
      ⟨subset_rest_of_append hD1 (fun q hq => (e q).mp (List.mem_append_right _ hq)) p,
       subset_rest_of_append hD2 (fun q hq => (e q).mpr (List.mem_append_right _ hq)) p⟩
    rw [ih c List.mem_cons_self C1 hC1 C2 hC2 eC,
        inj_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1) D1 hD1 D2 hD2 eD]

theorem inj_prodT {S : Tree} :
    ∀ {cs : List Tree},
      (∀ c ∈ cs, ∀ B1 ∈ shuffles S c, ∀ B2 ∈ shuffles S c, SetEq B1 B2 → B1 = B2) →
      ∀ (j : Nat), ∀ B1 ∈ prodT j (cs.map fun c => shuffles S c),
        ∀ B2 ∈ prodT j (cs.map fun c => shuffles S c), SetEq B1 B2 → B1 = B2
  | [], _, j, B1, h1, B2, h2, _ => by
    simp [prodT] at h1 h2; rw [h1, h2]
  | c :: cs, ih, j, B1, h1, B2, h2, e => by
    simp only [List.map, prodT] at h1 h2
    obtain ⟨A1, hA1, D1, hD1, rfl⟩ := mem_product.mp h1
    obtain ⟨C1, hC1, rfl⟩ := List.mem_map.mp hA1
    obtain ⟨A2, hA2, D2, hD2, rfl⟩ := mem_product.mp h2
    obtain ⟨C2, hC2, rfl⟩ := List.mem_map.mp hA2
    have eC : SetEq C1 C2 := fun p =>
      ⟨subset_tagT_of_append hD2 (fun q hq => (e q).mp (List.mem_append_left _ hq)) p,
       subset_tagT_of_append hD1 (fun q hq => (e q).mpr (List.mem_append_left _ hq)) p⟩
    have eD : SetEq D1 D2 := fun p =>
      ⟨subset_restT_of_append hD1 (fun q hq => (e q).mp (List.mem_append_right _ hq)) p,
       subset_restT_of_append hD2 (fun q hq => (e q).mpr (List.mem_append_right _ hq)) p⟩
    rw [ih c List.mem_cons_self C1 hC1 C2 hC2 eC,
        inj_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1) D1 hD1 D2 hD2 eD]

theorem root_not_mem_prodT {j : Nat} {Ls : List (List Shuffle)} {A : Shuffle}
    (hA : A ∈ prodT j Ls) : ([], []) ∉ A := by
  intro h
  obtain ⟨k, w, hk, _⟩ := head_of_mem_prodT hA _ h
  cases hk

theorem root_mem_column_append (T : Tree) (A : Shuffle) :
    ([], []) ∈ column (vertices T) ++ A :=
  List.mem_append_left _ (mem_column.mpr ⟨rfl, root_mem_vertices T⟩)

theorem subset_of_column_append {Ls : List (List Shuffle)} {B1 B2 : Shuffle} {VT : List Vertex}
    (h1 : B1 ∈ prodS 0 Ls) (h : ∀ p ∈ B1, p ∈ column VT ++ B2) : ∀ p ∈ B1, p ∈ B2 := by
  intro p hp
  rcases List.mem_append.mp (h p hp) with h' | h'
  · exfalso
    obtain ⟨k, w, hk, _⟩ := head_of_mem_prodS h1 p hp
    rw [(mem_column.mp h').1] at hk
    cases hk
  · exact h'

theorem shuffles_inj_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n →
      ∀ B1 ∈ shuffles S T, ∀ B2 ∈ shuffles S T, SetEq B1 B2 → B1 = B2 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        intro B1 h1 B2 h2 e
        rw [shuffles.eq_1] at h1 h2
        have ihS := fun s (hs : s ∈ ss) => by
          have := size_lt_of_mem hs
          exact ih _ (by omega) s (node ts) rfl
        have ihT := fun t (ht : t ∈ ts) => by
          have := size_lt_of_mem ht
          exact ih _ (by omega) (node ss) t rfl
        rcases List.mem_append.mp h1 with h1 | h1 <;>
          rcases List.mem_append.mp h2 with h2 | h2
        · obtain ⟨A1, hA1, rfl⟩ := List.mem_map.mp h1
          obtain ⟨A2, hA2, rfl⟩ := List.mem_map.mp h2
          have eA : SetEq A1 A2 := fun p =>
            ⟨subset_of_column_append hA1 (fun q hq => (e q).mp (List.mem_append_right _ hq)) p,
             subset_of_column_append hA2 (fun q hq => (e q).mpr (List.mem_append_right _ hq)) p⟩
          rw [inj_prodS ihS 0 A1 hA1 A2 hA2 eA]
        · obtain ⟨A1, _, rfl⟩ := List.mem_map.mp h1
          exact absurd ((e _).mp (root_mem_column_append _ _)) (root_not_mem_prodT h2)
        · obtain ⟨A2, _, rfl⟩ := List.mem_map.mp h2
          exact absurd ((e _).mpr (root_mem_column_append _ _)) (root_not_mem_prodT h1)
        · exact inj_prodT ihT 0 B1 h1 B2 h2 e

/-- **(d)** Two entries of `shuffles S T` with the same members are the same entry. -/
theorem shuffles_inj (S T : Tree) :
    ∀ B1 ∈ shuffles S T, ∀ B2 ∈ shuffles S T, SetEq B1 B2 → B1 = B2 :=
  shuffles_inj_aux _ S T rfl

/-! ## (e) No duplicate entries -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne] at h
  exact h.imp fun hab he => hab (hf _ _ he)

theorem tagS_inj {i : Nat} {A B : Shuffle} (h : tagS i A = tagS i B) : A = B := by
  unfold tagS at h
  rwa [List.map_inj_right] at h
  rintro ⟨s, t⟩ ⟨s', t'⟩ he
  simp only [Prod.mk.injEq, List.cons.injEq] at he
  obtain ⟨⟨_, rfl⟩, rfl⟩ := he
  rfl

theorem tagT_inj {j : Nat} {A B : Shuffle} (h : tagT j A = tagT j B) : A = B := by
  unfold tagT at h
  rwa [List.map_inj_right] at h
  rintro ⟨s, t⟩ ⟨s', t'⟩ he
  simp only [Prod.mk.injEq, List.cons.injEq] at he
  obtain ⟨rfl, ⟨_, rfl⟩⟩ := he
  rfl

/-- If `A, A'` satisfy `P` pointwise and `B, B'` fail it, `A ++ B = A' ++ B'` forces `A = A'`. -/
theorem append_eq_sep {P : Vertex × Vertex → Prop} :
    ∀ {A A' B B' : Shuffle}, (∀ p ∈ A, P p) → (∀ p ∈ A', P p) →
      (∀ p ∈ B, ¬ P p) → (∀ p ∈ B', ¬ P p) → A ++ B = A' ++ B' → A = A'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], a :: A', B, B', _, hA', hB, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    exact absurd (hA' a List.mem_cons_self) (hB a (h ▸ List.mem_cons_self))
  | a :: A, [], B, B', hA, _, _, hB', h => by
    simp only [List.nil_append, List.cons_append] at h
    exact absurd (hA a List.mem_cons_self) (hB' a (h ▸ List.mem_cons_self))
  | a :: A, a' :: A', B, B', hA, hA', hB, hB', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [append_eq_sep (fun p hp => hA p (List.mem_cons_of_mem _ hp))
      (fun p hp => hA' p (List.mem_cons_of_mem _ hp)) hB hB' h]

theorem nodup_product :
    ∀ {L M : List Shuffle}, L.Nodup → M.Nodup →
      (∀ A ∈ L, ∀ A' ∈ L, ∀ B ∈ M, ∀ B' ∈ M, A ++ B = A' ++ B' → A = A') →
      (product L M).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | A :: L, M, hL, hM, hsep => by
    rw [List.nodup_cons] at hL
    simp only [product]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ => List.append_cancel_left) hM,
      nodup_product hL.2 hM (fun A' hA' A'' hA'' =>
        hsep A' (List.mem_cons_of_mem _ hA') A'' (List.mem_cons_of_mem _ hA'')), ?_⟩
    intro C hC C' hC' he
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
    obtain ⟨A', hA', B', hB', rfl⟩ := mem_product.mp hC'
    have := hsep A List.mem_cons_self A' (List.mem_cons_of_mem _ hA') B hB B' hB' he
    subst this
    exact hL.1 hA'

theorem nodup_prodS {T : Tree} :
    ∀ {cs : List Tree}, (∀ c ∈ cs, (shuffles c T).Nodup) →
      ∀ (i : Nat), (prodS i (cs.map fun c => shuffles c T)).Nodup
  | [], _, _ => by simp [prodS]
  | c :: cs, ih, i => by
    simp only [List.map, prodS]
    apply nodup_product
    · exact nodup_map_of_inj (fun _ _ => tagS_inj) (ih c List.mem_cons_self)
    · exact nodup_prodS (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (i + 1)
    · intro A hA A' hA' B hB B' hB' he
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hA
      obtain ⟨C', _, rfl⟩ := List.mem_map.mp hA'
      have hhead : ∀ (C : Shuffle), ∀ p ∈ tagS i C, ∃ w, p.1 = i :: w := by
        rintro C ⟨s, t⟩ hp
        obtain ⟨s', rfl, _⟩ := mem_tagS.mp hp
        exact ⟨s', rfl⟩
      have hrest : ∀ {D : Shuffle}, D ∈ prodS (i + 1) (cs.map fun c => shuffles c T) →
          ∀ p ∈ D, ¬ ∃ w, p.1 = i :: w := by
        rintro D hD p hp ⟨w, hw⟩
        obtain ⟨k, w', hk, hik⟩ := head_of_mem_prodS hD p hp
        rw [hw] at hk; simp only [List.cons.injEq] at hk; omega
      exact append_eq_sep (hhead C) (hhead C') (hrest hB) (hrest hB') he

theorem nodup_prodT {S : Tree} :
    ∀ {cs : List Tree}, (∀ c ∈ cs, (shuffles S c).Nodup) →
      ∀ (j : Nat), (prodT j (cs.map fun c => shuffles S c)).Nodup
  | [], _, _ => by simp [prodT]
  | c :: cs, ih, j => by
    simp only [List.map, prodT]
    apply nodup_product
    · exact nodup_map_of_inj (fun _ _ => tagT_inj) (ih c List.mem_cons_self)
    · exact nodup_prodT (fun c' hc' => ih c' (List.mem_cons_of_mem _ hc')) (j + 1)
    · intro A hA A' hA' B hB B' hB' he
      obtain ⟨C, _, rfl⟩ := List.mem_map.mp hA
      obtain ⟨C', _, rfl⟩ := List.mem_map.mp hA'
      have hhead : ∀ (C : Shuffle), ∀ p ∈ tagT j C, ∃ w, p.2 = j :: w := by
        rintro C ⟨s, t⟩ hp
        obtain ⟨t', rfl, _⟩ := mem_tagT.mp hp
        exact ⟨t', rfl⟩
      have hrest : ∀ {D : Shuffle}, D ∈ prodT (j + 1) (cs.map fun c => shuffles S c) →
          ∀ p ∈ D, ¬ ∃ w, p.2 = j :: w := by
        rintro D hD p hp ⟨w, hw⟩
        obtain ⟨k, w', hk, hjk⟩ := head_of_mem_prodT hD p hp
        rw [hw] at hk; simp only [List.cons.injEq] at hk; omega
      exact append_eq_sep (hhead C) (hhead C') (hrest hB) (hrest hB') he

theorem shuffles_nodup_aux (n : Nat) :
    ∀ S T : Tree, S.size + T.size = n → (shuffles S T).Nodup := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        rw [shuffles.eq_1, List.nodup_append]
        refine ⟨nodup_map_of_inj (fun _ _ => List.append_cancel_left)
          (nodup_prodS (fun s hs => by
            have := size_lt_of_mem hs
            exact ih _ (by omega) s (node ts) rfl) 0),
          nodup_prodT (fun t ht => by
            have := size_lt_of_mem ht
            exact ih _ (by omega) (node ss) t rfl) 0, ?_⟩
        intro B1 h1 B2 h2 he
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp h1
        have := root_mem_column_append (node ts) A
        rw [he] at this
        exact root_not_mem_prodT h2 this

/-- **(e)** `shuffles S T` lists every shuffle exactly once. -/
theorem shuffles_nodup (S T : Tree) : (shuffles S T).Nodup :=
  shuffles_nodup_aux _ S T rfl

/-! ## The lattice theorem, bundled -/

/-- **Lattice theorem.** `shuffles S T` is a duplicate-free list of length `sh S T`
whose entries are exactly (up to set equality, with no two entries set-equal)
the admissible subsets of `V(S) × V(T)`: the subsets down-closed in `S` and
up-closed in `T`.  Hence `sh S T` is the number of such subsets. -/
theorem lattice_theorem (S T : Tree) :
    (shuffles S T).length = sh S T ∧
    (shuffles S T).Nodup ∧
    (∀ B ∈ shuffles S T, Admissible S T B) ∧
    (∀ A, Admissible S T A → ∃ B ∈ shuffles S T, SetEq A B) ∧
    (∀ B1 ∈ shuffles S T, ∀ B2 ∈ shuffles S T, SetEq B1 B2 → B1 = B2) :=
  ⟨length_shuffles S T, shuffles_nodup S T, shuffles_sound S T,
   shuffles_complete S T, shuffles_inj S T⟩

/-! # Copied from `ShuffleRank.lean` (polynomials and `rankPoly`, verbatim) -/

theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

theorem sumList_map_mul_right (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => f x * k) = sumList (l.map f) * k
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_right f k xs, Nat.add_mul]

theorem sumList_map_mul_left (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_left f k xs, Nat.mul_add]

theorem sumList_replicate_zero : ∀ n : Nat, sumList (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate, sumList, sumList_replicate_zero n]

theorem length_pos_of_ne_nil {α : Type} : ∀ {l : List α}, l ≠ [] → 0 < l.length
  | [], h => absurd rfl h
  | _ :: _, _ => Nat.succ_pos _

/-! ## Polynomials as coefficient lists -/

/-- Pointwise sum; the shorter list is padded with zeros. -/
def polyAdd : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Product: `(a + q·p) · r = a·r + q·(p·r)`. -/
def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => polyAdd (q.map fun x => a * x) (0 :: polyMul p q)

def polyProd : List (List Nat) → List Nat
  | [] => [1]
  | p :: ps => polyMul p (polyProd ps)

/-- Multiplication by `q^n`. -/
def shiftBy (n : Nat) (p : List Nat) : List Nat := List.replicate n 0 ++ p

/-- Evaluation at `q = 1`. -/
def polySum (p : List Nat) : Nat := sumList p

/-- The rank polynomial of the shuffle lattice of `S` and `T`. -/
def rankPoly : Tree → Tree → List Nat
  | node ss, node ts =>
    polyAdd (polyProd (ss.map fun s => rankPoly s (node ts)))
            (shiftBy (node ss).size (polyProd (ts.map fun t => rankPoly (node ss) t)))
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-! ## Evaluation at q = 1 -/

theorem polyAdd_nil_right : ∀ p : List Nat, polyAdd p [] = p
  | [] => rfl
  | _ :: _ => rfl

theorem sumList_polyAdd : ∀ p q : List Nat, sumList (polyAdd p q) = sumList p + sumList q
  | [], q => by simp [polyAdd, sumList]
  | a :: p, [] => by simp [polyAdd, sumList]
  | a :: p, b :: q => by
    simp only [polyAdd, sumList, sumList_polyAdd p q]; omega

theorem sumList_map_mul (a : Nat) : ∀ q : List Nat, sumList (q.map fun x => a * x) = a * sumList q
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul a xs, Nat.mul_add]

theorem sumList_polyMul : ∀ p q : List Nat, sumList (polyMul p q) = sumList p * sumList q
  | [], q => by simp [polyMul, sumList]
  | a :: p, q => by
    rw [polyMul, sumList_polyAdd, sumList_map_mul, sumList, sumList, sumList_polyMul p q,
        Nat.add_mul]
    omega

theorem sumList_polyProd : ∀ ps : List (List Nat), sumList (polyProd ps) = prodList (ps.map sumList)
  | [] => rfl
  | p :: ps => by
    simp only [polyProd, List.map, prodList, sumList_polyMul, sumList_polyProd ps]

theorem sumList_shiftBy (n : Nat) (p : List Nat) : sumList (shiftBy n p) = sumList p := by
  simp [shiftBy, sumList_append, sumList_replicate_zero]

theorem polySum_eq (p : List Nat) : polySum p = sumList p := rfl

/-- **Evaluating the rank polynomial at q = 1 counts the shuffles.** -/
theorem sum_rankPoly : ∀ S T : Tree, sumList (rankPoly S T) = sh S T
  | node ss, node ts => by
    rw [rankPoly.eq_1, sh.eq_1, sumList_polyAdd, sumList_shiftBy, sumList_polyProd,
        sumList_polyProd, List.map_map, List.map_map]
    have h1 : ss.map (sumList ∘ fun s => rankPoly s (node ts)) =
        ss.map fun s => sh s (node ts) :=
      List.map_congr_left fun s _ => by
        show sumList (rankPoly s (node ts)) = _; exact sum_rankPoly s (node ts)
    have h2 : ts.map (sumList ∘ fun t => rankPoly (node ss) t) =
        ts.map fun t => sh (node ss) t :=
      List.map_congr_left fun t _ => by
        show sumList (rankPoly (node ss) t) = _; exact sum_rankPoly (node ss) t
    rw [h1, h2]
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem polySum_rankPoly (S T : Tree) : polySum (rankPoly S T) = sh S T := sum_rankPoly S T

/-! ## Lengths -/

theorem length_polyAdd : ∀ p q : List Nat, (polyAdd p q).length = max p.length q.length
  | [], q => by simp [polyAdd]
  | a :: p, [] => by simp [polyAdd]
  | a :: p, b :: q => by
    simp only [polyAdd, List.length_cons, length_polyAdd p q]; omega

theorem length_shiftBy (n : Nat) (p : List Nat) : (shiftBy n p).length = n + p.length := by
  simp [shiftBy]

theorem polyAdd_cons_right_ne_nil : ∀ (p : List Nat) (b : Nat) (q : List Nat),
    polyAdd p (b :: q) ≠ []
  | [], _, _ => List.cons_ne_nil _ _
  | _ :: _, _, _ => List.cons_ne_nil _ _

theorem polyMul_ne_nil : ∀ (p q : List Nat), p ≠ [] → polyMul p q ≠ []
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => polyAdd_cons_right_ne_nil _ _ _

theorem length_polyMul : ∀ p q : List Nat, p ≠ [] → q ≠ [] →
    (polyMul p q).length + 1 = p.length + q.length
  | [], _, h, _ => absurd rfl h
  | [a], q, _, hq => by
    have := length_pos_of_ne_nil hq
    simp only [polyMul, length_polyAdd, List.length_map, List.length_cons, List.length_nil]
    omega
  | a :: b :: p, q, _, hq => by
    have ih := length_polyMul (b :: p) q (List.cons_ne_nil _ _) hq
    rw [polyMul.eq_2, length_polyAdd, List.length_map, List.length_cons]
    simp only [List.length_cons] at ih ⊢
    omega

theorem polyProd_ne_nil : ∀ ps : List (List Nat), (∀ p ∈ ps, p ≠ []) → polyProd ps ≠ []
  | [], _ => List.cons_ne_nil _ _
  | p :: _, h => polyMul_ne_nil _ _ (h p (List.Mem.head _))

/-- Length of a product of non-zero polynomials: degrees add. -/
theorem length_polyProd_map {α : Type} (f : α → List Nat) (g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = g x + 1) →
      (polyProd (l.map f)).length = sumList (l.map g) + 1
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (List.Mem.head _)
    have ih := length_polyProd_map f g l fun y hy => h y (List.Mem.tail _ hy)
    have hfx : f x ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hP : polyProd (l.map f) ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hm := length_polyMul (f x) (polyProd (l.map f)) hfx hP
    simp only [List.map, polyProd, sumList]
    omega

/-- **The rank polynomial has length |V(S)|·|V(T)| + 1**: the shuffle lattice
has rank |V(S)|·|V(T)|. -/
theorem length_rankPoly : ∀ S T : Tree, (rankPoly S T).length = S.size * T.size + 1
  | node ss, node ts => by
    have hA := length_polyProd_map (fun s => rankPoly s (node ts))
      (fun s => s.size * (node ts).size) ss (fun s _ => length_rankPoly s (node ts))
    have hB := length_polyProd_map (fun t => rankPoly (node ss) t)
      (fun t => (node ss).size * t.size) ts (fun t _ => length_rankPoly (node ss) t)
    rw [sumList_map_mul_right] at hA
    rw [sumList_map_mul_left] at hB
    rw [rankPoly.eq_1, length_polyAdd, length_shiftBy, hA, hB]
    simp only [size]
    generalize sumList (ss.map size) = a
    generalize sumList (ts.map size) = b
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem rankPoly_ne_nil (S T : Tree) : rankPoly S T ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_rankPoly]; omega)

theorem length_prodA (ss ts : List Tree) :
    (polyProd (ss.map fun s => rankPoly s (node ts))).length =
      sumList (ss.map size) * (node ts).size + 1 := by
  have h := length_polyProd_map (fun s => rankPoly s (node ts))
    (fun s => s.size * (node ts).size) ss (fun s _ => length_rankPoly s (node ts))
  rw [sumList_map_mul_right] at h
  exact h

theorem length_prodB (ss ts : List Tree) :
    (polyProd (ts.map fun t => rankPoly (node ss) t)).length =
      (node ss).size * sumList (ts.map size) + 1 := by
  have h := length_polyProd_map (fun t => rankPoly (node ss) t)
    (fun t => (node ss).size * t.size) ts (fun t _ => length_rankPoly (node ss) t)
  rw [sumList_map_mul_left] at h
  exact h

/-! ## Algebra of `polyAdd` -/

theorem polyAdd_comm : ∀ p q : List Nat, polyAdd p q = polyAdd q p
  | [], q => by rw [polyAdd_nil_right]; rfl
  | a :: p, [] => rfl
  | a :: p, b :: q => by
    show (a + b) :: polyAdd p q = (b + a) :: polyAdd q p
    rw [polyAdd_comm p q, Nat.add_comm]

theorem polyAdd_assoc : ∀ p q r : List Nat, polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r)
  | [], q, r => rfl
  | a :: p, [], r => rfl
  | a :: p, b :: q, [] => rfl
  | a :: p, b :: q, c :: r => by
    show (a + b + c) :: polyAdd (polyAdd p q) r = (a + (b + c)) :: polyAdd p (polyAdd q r)
    rw [polyAdd_assoc p q r, Nat.add_assoc]

theorem polyAdd_zero_cons (u v : List Nat) : polyAdd (0 :: u) (0 :: v) = 0 :: polyAdd u v := by
  show (0 + 0) :: polyAdd u v = 0 :: polyAdd u v
  rfl

theorem polyAdd_replicate_zero : ∀ (k : Nat) (q : List Nat), k ≤ q.length →
    polyAdd (List.replicate k 0) q = q
  | 0, q, _ => rfl
  | k + 1, [], h => by simp at h
  | k + 1, b :: q, h => by
    show (0 + b) :: polyAdd (List.replicate k 0) q = b :: q
    rw [Nat.zero_add, polyAdd_replicate_zero k q (by simp at h; omega)]

/-- Trailing zeros on the shorter summand do not change a sum. -/
theorem polyAdd_pad : ∀ (p : List Nat) (k : Nat) (q : List Nat), p.length + k ≤ q.length →
    polyAdd (p ++ List.replicate k 0) q = polyAdd p q
  | [], k, q, h => by
    rw [List.nil_append]
    show polyAdd (List.replicate k 0) q = q
    exact polyAdd_replicate_zero k q (by simp at h; exact h)
  | a :: p, k, [], h => by simp at h
  | a :: p, k, b :: q, h => by
    show (a + b) :: polyAdd (p ++ List.replicate k 0) q = (a + b) :: polyAdd p q
    rw [polyAdd_pad p k q (by simp at h; omega)]

theorem polyAdd_pad_right (p : List Nat) (k : Nat) (q : List Nat) (h : q.length + k ≤ p.length) :
    polyAdd p (q ++ List.replicate k 0) = polyAdd p q := by
  rw [polyAdd_comm, polyAdd_pad q k p h, polyAdd_comm]

theorem polyAdd_snoc_zero_right (p q : List Nat) (h : q.length < p.length) :
    polyAdd p (q ++ [0]) = polyAdd p q :=
  polyAdd_pad_right p 1 q (by omega)

theorem polyAdd_singleton_zero : ∀ p : List Nat, p ≠ [] → polyAdd p [0] = p
  | [], h => absurd rfl h
  | a :: p, _ => by
    show (a + 0) :: polyAdd p [] = a :: p
    rw [Nat.add_zero, polyAdd_nil_right]

theorem polyAdd_snoc : ∀ (p q : List Nat) (a b : Nat), p.length = q.length →
    polyAdd (p ++ [a]) (q ++ [b]) = polyAdd p q ++ [a + b]
  | [], [], a, b, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: p, y :: q, a, b, h => by
    show (x + y) :: polyAdd (p ++ [a]) (q ++ [b]) = (x + y) :: (polyAdd p q ++ [a + b])
    rw [polyAdd_snoc p q a b (by simp at h; exact h)]

/-! ## Reversal -/

theorem reverse_polyAdd_eq : ∀ (p q : List Nat), p.length = q.length →
    (polyAdd p q).reverse = polyAdd p.reverse q.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: p, b :: q, h => by
    have h' : p.length = q.length := by simp at h; exact h
    show ((a + b) :: polyAdd p q).reverse = polyAdd (a :: p).reverse (b :: q).reverse
    rw [List.reverse_cons, List.reverse_cons, List.reverse_cons, reverse_polyAdd_eq p q h',
        polyAdd_snoc _ _ _ _ (by rw [List.length_reverse, List.length_reverse, h'])]

/-- Reversing a sum whose first summand is shorter by `k`. -/
theorem reverse_polyAdd_left (p q : List Nat) (k : Nat) (h : p.length + k = q.length) :
    (polyAdd p q).reverse = polyAdd (List.replicate k 0 ++ p.reverse) q.reverse := by
  rw [← polyAdd_pad p k q (by omega),
      reverse_polyAdd_eq _ _ (by rw [List.length_append, List.length_replicate]; exact h),
      List.reverse_append, List.reverse_replicate]

/-- Reversing a sum whose second summand is shorter by `k`. -/
theorem reverse_polyAdd_right (p q : List Nat) (k : Nat) (h : q.length + k = p.length) :
    (polyAdd p q).reverse = polyAdd (List.replicate k 0 ++ q.reverse) p.reverse := by
  rw [polyAdd_comm, reverse_polyAdd_left q p k h]

theorem reverse_shiftBy (n : Nat) (p : List Nat) :
    (shiftBy n p).reverse = p.reverse ++ List.replicate n 0 := by
  rw [shiftBy, List.reverse_append, List.reverse_replicate]

theorem polyMul_singleton (a : Nat) (q : List Nat) (hq : q ≠ []) :
    polyMul [a] q = q.map fun x => a * x := by
  show polyAdd (q.map fun x => a * x) [0] = _
  exact polyAdd_singleton_zero _ (fun h => hq (List.map_eq_nil_iff.mp h))

/-- Multiplying by `x + a·q^{|x|}`. -/
theorem polyMul_snoc : ∀ (x : List Nat) (a : Nat) (y : List Nat), y ≠ [] →
    polyMul (x ++ [a]) y =
      polyAdd (polyMul x y) (List.replicate x.length 0 ++ y.map fun c => a * c)
  | [], a, y, hy => by
    rw [List.nil_append, polyMul_singleton a y hy]; rfl
  | b :: x, a, y, hy => by
    rw [List.cons_append, polyMul.eq_2, polyMul.eq_2, polyMul_snoc x a y hy,
        ← polyAdd_zero_cons, polyAdd_assoc]
    rfl

/-- **The reciprocal polynomial is multiplicative**, as an exact list identity. -/
theorem reverse_polyMul : ∀ (p q : List Nat), p ≠ [] → q ≠ [] →
    (polyMul p q).reverse = polyMul p.reverse q.reverse
  | [], _, h, _ => absurd rfl h
  | [a], q, _, hq => by
    have hqr : q.reverse ≠ [] := fun h => hq (List.reverse_eq_nil_iff.mp h)
    rw [polyMul_singleton a q hq, ← List.map_reverse, List.reverse_singleton,
        polyMul_singleton a q.reverse hqr]
  | a :: b :: p, q, _, hq => by
    have hp : b :: p ≠ [] := List.cons_ne_nil b p
    have hqr : q.reverse ≠ [] := fun h => hq (List.reverse_eq_nil_iff.mp h)
    have hpr : (b :: p).reverse ≠ [] := fun h => hp (List.reverse_eq_nil_iff.mp h)
    have ih := reverse_polyMul (b :: p) q hp hq
    have hlen := length_polyMul (b :: p) q hp hq
    have hlen' := length_polyMul (b :: p).reverse q.reverse hpr hqr
    rw [List.length_reverse, List.length_reverse] at hlen'
    rw [polyMul.eq_2,
        reverse_polyAdd_left _ _ (b :: p).length
          (by simp only [List.length_map, List.length_cons] at hlen ⊢; omega),
        List.reverse_cons (a := 0), ih, ← List.map_reverse,
        List.reverse_cons (a := a) (as := b :: p), polyMul_snoc _ a _ hqr,
        List.length_reverse, polyAdd_comm (polyMul _ _),
        polyAdd_snoc_zero_right _ _ (by rw [List.length_append, List.length_replicate,
          List.length_map, List.length_reverse]; omega)]

theorem reverse_polyProd : ∀ ps : List (List Nat), (∀ p ∈ ps, p ≠ []) →
    (polyProd ps).reverse = polyProd (ps.map List.reverse)
  | [], _ => rfl
  | p :: ps, h => by
    simp only [polyProd, List.map]
    rw [reverse_polyMul p (polyProd ps) (h p (List.Mem.head _))
          (polyProd_ne_nil ps fun q hq => h q (List.Mem.tail _ hq)),
        reverse_polyProd ps fun q hq => h q (List.Mem.tail _ hq)]

theorem forall_mem_map_ne_nil {α : Type} (l : List α) (f : α → List Nat) (h : ∀ x, f x ≠ []) :
    ∀ p ∈ l.map f, p ≠ [] := by
  intro p hp
  rw [List.mem_map] at hp
  match hp with
  | ⟨x, _, e⟩ => exact e ▸ h x

/-- **The reversal law**: the complement `A ↦ V(S)×V(T) ∖ A` is an
anti-isomorphism between the shuffle lattices of `(S,T)` and `(T,S)`, so the
rank polynomial of `(T,S)` is the reciprocal of that of `(S,T)`. -/
theorem rankPoly_reverse : ∀ S T : Tree, rankPoly T S = (rankPoly S T).reverse
  | node ss, node ts => by
    have nA := forall_mem_map_ne_nil ss (fun s => rankPoly s (node ts))
      (fun s => rankPoly_ne_nil s (node ts))
    have nB := forall_mem_map_ne_nil ts (fun t => rankPoly (node ss) t)
      (fun t => rankPoly_ne_nil (node ss) t)
    have h1 : ts.map (fun t => rankPoly t (node ss)) =
        (ts.map fun t => rankPoly (node ss) t).map List.reverse := by
      rw [List.map_map]
      exact List.map_congr_left fun t _ => rankPoly_reverse (node ss) t
    have h2 : ss.map (fun s => rankPoly (node ts) s) =
        (ss.map fun s => rankPoly s (node ts)).map List.reverse := by
      rw [List.map_map]
      exact List.map_congr_left fun s _ => rankPoly_reverse s (node ts)
    have lA := length_prodA ss ts
    have lB := length_prodB ss ts
    rw [rankPoly.eq_1 ts ss, rankPoly.eq_1 ss ts, h1, h2, ← reverse_polyProd _ nB,
        ← reverse_polyProd _ nA]
    rw [reverse_polyAdd_left _ _ (node ts).size
          (by rw [length_shiftBy, lA, lB]; simp only [size]
              generalize sumList (ss.map size) = a
              generalize sumList (ts.map size) = b
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega),
        reverse_shiftBy,
        polyAdd_pad_right _ _ _
          (by rw [List.length_append, List.length_replicate, List.length_reverse,
                List.length_reverse, lA, lB]; simp only [size]
              generalize sumList (ss.map size) = a
              generalize sumList (ts.map size) = b
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega),
        polyAdd_comm]
    rfl
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- The rank polynomial is palindromic in the symmetric case. -/
theorem rankPoly_self_palindromic (S : Tree) : (rankPoly S S).reverse = rankPoly S S :=
  (rankPoly_reverse S S).symm

/-! # Copied from `ShuffleFamilies.lean` (verbatim) -/

theorem prodList_replicate (m x : Nat) : prodList (List.replicate m x) = x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, prodList, ih, Nat.pow_succ, Nat.mul_comm]

/-- The star: a root with `m` vertices above it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

/-- Number of ideals of `V(S)` (∅ together with the root-containing subtrees). -/
def d : Tree → Nat
  | node cs => 1 + prodList (cs.map d)

/-- **sh(S, C) = d(S).** -/
theorem sh_C : ∀ S : Tree, sh S (node []) = d S
  | node cs => by
    rw [sh.eq_1, d]
    simp only [List.map_nil, prodList]
    rw [Nat.add_comm]
    congr 1
    exact prodList_map_congr fun s hs => sh_C s
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›)
  all_goals omega

/-! ## B. Any tree against a star: ideals and their up-sets

The ideals of `V(node cs)` are ∅ and `{root} ∪ A_1 ∪ … ∪ A_k` with `A_i` an
ideal of the `i`-th child. The number of ideals containing ∅ is `d (node cs)`;
the number containing `{root} ∪ ⋃ A_i` is `∏ |↑A_i|`. `upCounts S` lists
`|↑A|` over all ideals `A`, and `prodLists` forms the products over all
choices of one entry per child. -/

/-- All products `x * y`, `x ∈ L`, `y ∈ M`. -/
def mulAll : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: L, M => M.map (x * ·) ++ mulAll L M

/-- All products of one entry from each list. -/
def prodLists : List (List Nat) → List Nat
  | [] => [1]
  | L :: Ls => mulAll L (prodLists Ls)

/-- `|↑A|` for every ideal `A` of `V(S)`: the number of ideals containing `A`. -/
def upCounts : Tree → List Nat
  | node cs => d (node cs) :: prodLists (cs.map upCounts)

theorem length_mulAll : ∀ (L M : List Nat), (mulAll L M).length = L.length * M.length
  | [], _ => by simp [mulAll]
  | x :: L, M => by simp [mulAll, length_mulAll L M, Nat.add_mul, Nat.add_comm]

theorem length_prodLists : ∀ Ls : List (List Nat),
    (prodLists Ls).length = prodList (Ls.map List.length)
  | [] => rfl
  | L :: Ls => by simp [prodLists, length_mulAll, prodList, length_prodLists Ls]

/-- `upCounts S` has one entry per ideal of `V(S)`. -/
theorem length_upCounts : ∀ S : Tree, (upCounts S).length = d S
  | node cs => by
    rw [upCounts, d, List.length_cons, length_prodLists, List.map_map, Nat.add_comm]
    congr 1
    exact prodList_map_congr fun s hs => length_upCounts s
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›)
  all_goals omega

theorem sumList_map_pow_mulAll (m : Nat) : ∀ (L M : List Nat),
    sumList ((mulAll L M).map (· ^ m)) = sumList (L.map (· ^ m)) * sumList (M.map (· ^ m))
  | [], M => by simp [mulAll, sumList]
  | x :: L, M => by
    simp only [mulAll, List.map_append, sumList_append, List.map_map, List.map_cons, sumList]
    rw [sumList_map_pow_mulAll m L M]
    have : (M.map ((· ^ m) ∘ (x * ·))) = M.map fun y => x ^ m * y ^ m :=
      List.map_congr_left fun y _ => by simp [Nat.mul_pow]
    rw [this, sumList_map_mul_left (· ^ m) (x ^ m) M, Nat.add_mul]

/-- Σ over all choices of ∏ u_i^m = ∏ Σ u^m. -/
theorem sumList_map_pow_prodLists (m : Nat) : ∀ Ls : List (List Nat),
    sumList ((prodLists Ls).map (· ^ m)) = prodList (Ls.map fun L => sumList (L.map (· ^ m)))
  | [] => by simp [prodLists, sumList, prodList]
  | L :: Ls => by
    simp only [prodLists, List.map_cons, prodList]
    rw [sumList_map_pow_mulAll, sumList_map_pow_prodLists m Ls]

/-- **sh(S, St_m) = Σ_{A ∈ J(V(S))} |↑A|^m.** -/
theorem sh_S_St (m : Nat) : ∀ S : Tree, sh S (St m) = sumList ((upCounts S).map (· ^ m))
  | node cs => by
    show sh (node cs) (node (List.replicate m (node []))) = _
    rw [sh.eq_1, upCounts]
    simp only [List.map_replicate, prodList_replicate, List.map_cons, sumList]
    rw [sh_C, Nat.add_comm]
    congr 1
    rw [sumList_map_pow_prodLists, List.map_map]
    exact prodList_map_congr fun s hs => sh_S_St m s
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›)
  all_goals omega

/-! ## C. Maximal chains of the shuffle lattice and linear extensions

Vertices, admissible subsets and the enumeration `shuffles S T` are copied
from `ShuffleLattice.lean` (same definitions; the lattice theorem proved there
is not re-proved here). The lattice of shuffles is the lattice of admissible
subsets of `V(S) × V(T)` ordered by inclusion, i.e. the lattice of down-sets
of the poset `P = V(S) × V(T)^op`. Proved below:

* `exists_cover_step` : if `A ⊊ B` are admissible then some `p ∈ B \ A` has
  `A ∪ {p}` admissible (take `p` minimal in `P` among `B \ A`);
* `covers_iff` : `B` covers `A` iff `B = A ∪ {p}` for a single cell `p ∉ A`;
  so the lattice is graded by cardinality and a maximal chain ⊥ → ⊤ is the
  same thing as an ordering `p_1, …, p_N` of all cells whose prefixes are all
  admissible, i.e. a linear extension of `P` (`IsLinExt`);
* `linExt_maxChain` : the prefix chain of a linear extension is a maximal
  chain (consecutive members cover, ⊥ = ∅ first, ⊤ = all cells last);
* `exists_linExt` and `linExtCount_pos` : a linear extension exists, and the
  computable count `linExtCount S T` (which walks the covering steps) is ≥ 1.

`maxChainCount S T` counts the maximal chains of the enumeration
`shuffles S T` directly, using the one-cell covering test of `covers_iff`;
its agreement with `linExtCount` is only checked by evaluation. -/

/-! ### Cells -/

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

theorem admissible_cells (S T : Tree) : Admissible S T (cells S T) where
  sub := fun _ hp => mem_cells.mp hp
  down := fun _ hp _ hs' _ => mem_cells.mpr ⟨hs', (mem_cells.mp hp).2⟩
  up := fun _ hp _ ht' _ => mem_cells.mpr ⟨(mem_cells.mp hp).1, ht'⟩

theorem admissible_nil (S T : Tree) : Admissible S T [] where
  sub := fun _ hp => absurd hp List.not_mem_nil
  down := fun _ hp => absurd hp List.not_mem_nil
  up := fun _ hp => absurd hp List.not_mem_nil

theorem admissible_of_setEq {S T : Tree} {A B : Shuffle} (h : SetEq A B)
    (hA : Admissible S T A) : Admissible S T B where
  sub := fun p hp => hA.sub p ((h p).mpr hp)
  down := fun p hp s' hs' hpre => (h _).mp (hA.down p ((h p).mpr hp) s' hs' hpre)
  up := fun p hp t' ht' hpre => (h _).mp (hA.up p ((h p).mpr hp) t' ht' hpre)

/-! ### The poset `P = V(S) × V(T)^op` and the cover lemma -/

/-- `q` is strictly below `p` in `V(S) × V(T)^op`. -/
def Below (q p : Cell) : Prop :=
  q.1 <+: p.1 ∧ p.2 <+: q.2 ∧ (q.1.length < p.1.length ∨ p.2.length < q.2.length)

theorem below_irrefl (p : Cell) : ¬ Below p p := fun ⟨_, _, h⟩ => by omega

theorem below_trans {q r p : Cell} (h1 : Below q r) (h2 : Below r p) : Below q p :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, by
    have := h1.1.length_le; have := h2.1.length_le
    have := h1.2.1.length_le; have := h2.2.1.length_le
    have := h1.2.2; have := h2.2.2; omega⟩

/-- A finite non-empty set of cells has a minimal element. -/
theorem exists_minimal : ∀ (l : List Cell), l ≠ [] → ∃ p ∈ l, ∀ q ∈ l, ¬ Below q p
  | [], h => absurd rfl h
  | p :: l, _ => by
    cases l with
    | nil =>
      refine ⟨p, List.mem_cons_self, fun q hq hb => ?_⟩
      rw [List.mem_singleton] at hq; subst hq; exact below_irrefl _ hb
    | cons r l' =>
      obtain ⟨p', hp', hmin⟩ := exists_minimal (r :: l') (List.cons_ne_nil _ _)
      by_cases h : Below p p'
      · refine ⟨p, List.mem_cons_self, fun q hq hb => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq
        · rw [hqp] at hb; exact below_irrefl _ hb
        · exact hmin q hq (below_trans hb h)
      · refine ⟨p', List.mem_cons_of_mem _ hp', fun q hq hb => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq
        · rw [hqp] at hb; exact h hb
        · exact hmin q hq hb

/-- **Cover lemma.** If `A`, `B` are admissible and `B ⊄ A`, some `p ∈ B \ A`
keeps `A ∪ {p}` admissible: any `p` minimal in `P` among `B \ A` works
(`A ⊆ B` is not even needed). -/
theorem exists_cover_step {S T : Tree} {A B : Shuffle}
    (hA : Admissible S T A) (hB : Admissible S T B)
    (hne : ∃ p ∈ B, p ∉ A) : ∃ p ∈ B, p ∉ A ∧ Admissible S T (p :: A) := by
  obtain ⟨p0, hp0B, hp0A⟩ := hne
  have hD : B.filter (fun p => decide (p ∉ A)) ≠ [] := by
    intro h
    have : p0 ∈ B.filter (fun p => decide (p ∉ A)) :=
      List.mem_filter.mpr ⟨hp0B, by simpa using hp0A⟩
    rw [h] at this; exact absurd this List.not_mem_nil
  obtain ⟨p, hp, hmin⟩ := exists_minimal _ hD
  obtain ⟨hpB, hpA⟩ := List.mem_filter.mp hp
  have hpA : p ∉ A := by simpa using hpA
  refine ⟨p, hpB, hpA, ?_⟩
  -- everything of `B` below `p` already lies in `A ∪ {p}`
  have key : ∀ q ∈ B, q.1 <+: p.1 → p.2 <+: q.2 → q ∈ p :: A := by
    intro q hqB h1 h2
    by_cases hqA : q ∈ A
    · exact List.mem_cons_of_mem _ hqA
    · have hq : q ∈ B.filter (fun p => decide (p ∉ A)) :=
        List.mem_filter.mpr ⟨hqB, by simpa using hqA⟩
      have hnb := hmin q hq
      have l1 := h1.length_le
      have l2 := h2.length_le
      have e1 : q.1 = p.1 := h1.eq_of_length (by
        apply Classical.byContradiction; intro hne
        exact hnb ⟨h1, h2, Or.inl (by omega)⟩)
      have e2 : p.2 = q.2 := h2.eq_of_length (by
        apply Classical.byContradiction; intro hne
        exact hnb ⟨h1, h2, Or.inr (by omega)⟩)
      have : q = p := Prod.ext e1 e2.symm
      rw [this]; exact List.mem_cons_self
  exact {
    sub := fun q hq => by
      rcases List.mem_cons.mp hq with hqp | hq
      · rw [hqp]; exact hB.sub _ hpB
      · exact hA.sub _ hq
    down := fun q hq s' hs' hpre => by
      rcases List.mem_cons.mp hq with hqp | hq
      · rw [hqp] at hpre ⊢
        exact key (s', p.2) (hB.down _ hpB s' hs' hpre) hpre (List.prefix_refl _)
      · exact List.mem_cons_of_mem _ (hA.down _ hq s' hs' hpre)
    up := fun q hq t' ht' hpre => by
      rcases List.mem_cons.mp hq with hqp | hq
      · rw [hqp] at hpre ⊢
        exact key (p.1, t') (hB.up _ hpB t' ht' hpre) (List.prefix_refl _) hpre
      · exact List.mem_cons_of_mem _ (hA.up _ hq t' ht' hpre) }

/-- `B` covers `A` in the lattice of admissible subsets of `V(S) × V(T)`:
`A ⊊ B` and no admissible `C` lies strictly between. -/
def Covers (S T : Tree) (A B : Shuffle) : Prop :=
  Admissible S T A ∧ Admissible S T B ∧ (∀ p ∈ A, p ∈ B) ∧ ¬ SetEq A B ∧
    ∀ C, Admissible S T C → (∀ p ∈ A, p ∈ C) → (∀ p ∈ C, p ∈ B) → SetEq C A ∨ SetEq C B

/-- **Covers add exactly one cell.** -/
theorem covers_iff {S T : Tree} {A B : Shuffle} :
    Covers S T A B ↔
      Admissible S T A ∧ Admissible S T B ∧ ∃ p, p ∉ A ∧ p ∈ B ∧ SetEq B (p :: A) := by
  constructor
  · rintro ⟨hA, hB, hAB, hne, hcov⟩
    refine ⟨hA, hB, ?_⟩
    have hex : ∃ p ∈ B, p ∉ A := by
      apply Classical.byContradiction; intro h
      apply hne
      intro p
      exact ⟨hAB p, fun hp => Classical.byContradiction fun hpA => h ⟨p, hp, hpA⟩⟩
    obtain ⟨p, hpB, hpA, hpad⟩ := exists_cover_step hA hB hex
    refine ⟨p, hpA, hpB, ?_⟩
    rcases hcov (p :: A) hpad (fun q hq => List.mem_cons_of_mem _ hq)
        (fun q hq => by
          rcases List.mem_cons.mp hq with hqp | hq
          · rw [hqp]; exact hpB
          · exact hAB q hq) with h | h
    · exact absurd ((h p).mp List.mem_cons_self) hpA
    · exact fun q => (h q).symm
  · rintro ⟨hA, hB, p, hpA, hpB, hBe⟩
    refine ⟨hA, hB, fun q hq => (hBe q).mpr (List.mem_cons_of_mem _ hq),
      fun h => hpA ((h p).mpr hpB), ?_⟩
    intro C hC hAC hCB
    by_cases hpC : p ∈ C
    · right; intro q
      refine ⟨hCB q, fun hq => ?_⟩
      rcases List.mem_cons.mp ((hBe q).mp hq) with hqp | hq'
      · rw [hqp]; exact hpC
      · exact hAC q hq'
    · left; intro q
      refine ⟨fun hq => ?_, hAC q⟩
      rcases List.mem_cons.mp ((hBe q).mp (hCB q hq)) with hqp | hq'
      · rw [hqp] at hq; exact absurd hq hpC
      · exact hq'

/-! ### Linear extensions and maximal chains -/

/-- A linear extension of `V(S) × V(T)^op`: an ordering of all the cells all
of whose prefixes are admissible (down-sets of `P`). -/
def IsLinExt (S T : Tree) (l : List Cell) : Prop :=
  l.Nodup ∧ (∀ c, c ∈ l ↔ c ∈ cells S T) ∧ ∀ k, Admissible S T (l.take k)

/-- Consecutive members are related by `R`. -/
def ChainR {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ ChainR R (b :: l)

/-- `[s, s+1, …, s+n-1]`. -/
def upto : Nat → Nat → List Nat
  | _, 0 => []
  | s, n + 1 => s :: upto (s + 1) n

theorem chainR_upto_map {α : Type} {R : α → α → Prop} (f : Nat → α) :
    ∀ (n s : Nat), (∀ k, s ≤ k → k + 1 < s + n → R (f k) (f (k + 1))) →
      ChainR R ((upto s n).map f)
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | n + 2, s, h => by
    simp only [upto, List.map_cons, ChainR]
    exact ⟨h s (Nat.le_refl _) (by omega),
      chainR_upto_map f (n + 1) (s + 1) fun k hk hk' => h k (by omega) (by omega)⟩

theorem getLast?_upto_map {α : Type} (f : Nat → α) :
    ∀ (n s : Nat), ((upto s (n + 1)).map f).getLast? = some (f (s + n))
  | 0, s => rfl
  | n + 1, s => by
    show (f s :: (upto (s + 1) (n + 1)).map f).getLast? = _
    have e : (upto (s + 1) (n + 1)).map f = f (s + 1) :: (upto (s + 2) n).map f := rfl
    rw [e, List.getLast?_cons_cons, ← e, getLast?_upto_map f n (s + 1),
      show s + 1 + n = s + (n + 1) by omega]

/-- The chain of prefixes `[take 0 l, take 1 l, …, take N l]`. -/
def prefixChain (l : List Cell) : List Shuffle := (upto 0 (l.length + 1)).map fun k => l.take k

/-- A maximal chain of the shuffle lattice from ⊥ = ∅ to ⊤ = all cells:
first member ∅, last member `cells S T` (as sets), consecutive members cover. -/
def IsMaxChain (S T : Tree) (c : List Shuffle) : Prop :=
  (∃ A, c.head? = some A ∧ SetEq A []) ∧
  (∃ A, c.getLast? = some A ∧ SetEq A (cells S T)) ∧
  ChainR (Covers S T) c

theorem getElem_not_mem_take {l : List Cell} (hnd : l.Nodup) {k : Nat} (hk : k < l.length) :
    l[k] ∉ l.take k := by
  intro hmem
  have h := List.take_append_drop k l
  rw [← h] at hnd
  obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
  have : l[k] ∈ l.drop k := by rw [List.drop_eq_getElem_cons hk]; exact List.mem_cons_self
  exact hdisj _ hmem _ this rfl

theorem setEq_take_succ {l : List Cell} {k : Nat} (hk : k < l.length) :
    SetEq (l.take (k + 1)) (l[k] :: l.take k) := by
  intro q
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact or_comm

/-- **Linear extensions give maximal chains.** -/
theorem linExt_maxChain {S T : Tree} {l : List Cell} (h : IsLinExt S T l) :
    IsMaxChain S T (prefixChain l) := by
  obtain ⟨hnd, hmem, hadm⟩ := h
  refine ⟨⟨[], rfl, fun _ => Iff.rfl⟩, ⟨l, ?_, hmem⟩, ?_⟩
  · unfold prefixChain
    rw [getLast?_upto_map, Nat.zero_add, List.take_length]
  · apply chainR_upto_map
    intro k _ hk
    have hk : k < l.length := by omega
    rw [covers_iff]
    exact ⟨hadm k, hadm (k + 1), l[k], getElem_not_mem_take hnd hk,
      (setEq_take_succ hk _).mpr List.mem_cons_self, setEq_take_succ hk⟩

/-! ### Maximal chains give linear extensions -/

/-- The cell added at a covering step `A ⊂ B` (any element of `B \ A`). -/
def diffHead (A B : Shuffle) : Cell :=
  match B.filter (fun p => decide (p ∉ A)) with
  | [] => ([], [])
  | p :: _ => p

theorem diffHead_eq {A B : Shuffle} {p : Cell} (hpA : p ∉ A) (hpB : p ∈ B)
    (hBe : SetEq B (p :: A)) : diffHead A B = p := by
  unfold diffHead
  split
  · rename_i h
    have : p ∈ B.filter (fun p => decide (p ∉ A)) :=
      List.mem_filter.mpr ⟨hpB, by simpa using hpA⟩
    rw [h] at this; exact absurd this List.not_mem_nil
  · rename_i q _ h
    have hq : q ∈ B.filter (fun p => decide (p ∉ A)) := by rw [h]; exact List.mem_cons_self
    obtain ⟨hqB, hqA⟩ := List.mem_filter.mp hq
    have hqA : q ∉ A := by simpa using hqA
    rcases List.mem_cons.mp ((hBe q).mp hqB) with hqp | hqA'
    · exact hqp
    · exact absurd hqA' hqA

/-- The cells added along a chain. -/
def extract : List Shuffle → List Cell
  | A :: B :: rest => diffHead A B :: extract (B :: rest)
  | _ => []

theorem extract_spec {S T : Tree} : ∀ (A : Shuffle) (rest : List Shuffle),
    ChainR (Covers S T) (A :: rest) →
      (extract (A :: rest)).length = rest.length ∧
      (∀ i X, (A :: rest)[i]? = some X →
        ∀ q, (q ∈ (extract (A :: rest)).take i ∨ q ∈ A) ↔ q ∈ X) ∧
      (∀ q ∈ extract (A :: rest), q ∉ A) ∧ (extract (A :: rest)).Nodup
  | A, [], _ => by
    refine ⟨rfl, ?_, fun _ hq => absurd hq List.not_mem_nil, List.nodup_nil⟩
    intro i X hX q
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hX; subst hX
      simp [extract]
    | succ i => simp at hX
  | A, B :: rest, hch => by
    obtain ⟨hAB, hch'⟩ := hch
    obtain ⟨_, _, p, hpA, hpB, hBe⟩ := covers_iff.mp hAB
    obtain ⟨hlen, hpre, hnotin, hnd⟩ := extract_spec B rest hch'
    have he : extract (A :: B :: rest) = p :: extract (B :: rest) := by
      rw [extract, diffHead_eq hpA hpB hBe]
    rw [he]
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · intro i X hX q
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hX; subst hX
        simp
      | succ j =>
        rw [List.getElem?_cons_succ] at hX
        rw [List.take_succ_cons, List.mem_cons, ← hpre j X hX q, hBe q, List.mem_cons]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
    · intro q hq
      rcases List.mem_cons.mp hq with hqp | hq
      · rw [hqp]; exact hpA
      · exact fun hqA => hnotin q hq ((hBe q).mpr (List.mem_cons_of_mem _ hqA))
    · exact List.nodup_cons.mpr ⟨fun hp => hnotin p hp hpB, hnd⟩

theorem chainR_covers_getElem? {S T : Tree} : ∀ (c : List Shuffle), ChainR (Covers S T) c →
    ∀ j X Y, c[j]? = some X → c[j + 1]? = some Y → Covers S T X Y
  | [], _, _, _, _, hX, _ => by simp at hX
  | [_], _, j, _, _, _, hY => by cases j <;> simp at hY
  | A :: B :: rest, h, j, X, Y, hX, hY => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hX hY
      subst hX; subst hY; exact h.1
    | succ j => exact chainR_covers_getElem? (B :: rest) h.2 j X Y hX hY

/-- **Maximal chains give linear extensions**: the cells added along a maximal
chain form a linear extension whose prefix chain is the given chain (as sets).
Together with `linExt_maxChain`, maximal chains ⊥ → ⊤ of the shuffle lattice
correspond to linear extensions of `V(S) × V(T)^op`. -/
theorem maxChain_linExt {S T : Tree} {c : List Shuffle} (h : IsMaxChain S T c) :
    ∃ l, IsLinExt S T l ∧ l.length + 1 = c.length ∧
      ∀ i X, c[i]? = some X → SetEq (l.take i) X := by
  obtain ⟨⟨A0, hhead, hA0⟩, ⟨AN, hlast, hAN⟩, hch⟩ := h
  cases c with
  | nil => simp at hhead
  | cons A rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    obtain ⟨hlen, hpre, _, hnd⟩ := extract_spec A rest hch
    have hpre' : ∀ i X, (A :: rest)[i]? = some X → SetEq ((extract (A :: rest)).take i) X := by
      intro i X hX q
      rw [← hpre i X hX q]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact absurd ((hA0 q).mp h) List.not_mem_nil
    have claim : ∀ i, i ≤ (extract (A :: rest)).length →
        Admissible S T ((extract (A :: rest)).take i) := by
      intro i hi
      cases i with
      | zero => rw [List.take_zero]; exact admissible_nil S T
      | succ j =>
        rw [hlen] at hi
        obtain ⟨X, hX⟩ : ∃ X, (A :: rest)[j]? = some X :=
          ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
        obtain ⟨Y, hY⟩ : ∃ Y, (A :: rest)[j + 1]? = some Y :=
          ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
        have hcov := chainR_covers_getElem? _ hch j X Y hX hY
        exact admissible_of_setEq (fun q => (hpre' (j + 1) Y hY q).symm) (covers_iff.mp hcov).2.1
    refine ⟨extract (A :: rest), ⟨hnd, ?_, ?_⟩, by simp [hlen], hpre'⟩
    · have hlastidx : (A :: rest)[rest.length]? = some AN := by
        rw [List.getLast?_eq_getElem?] at hlast; simpa using hlast
      have hl := hpre' rest.length AN hlastidx
      rw [← hlen, List.take_length] at hl
      intro q; exact (hl q).trans (hAN q)
    · intro k
      by_cases hk : k ≤ (extract (A :: rest)).length
      · exact claim k hk
      · rw [List.take_of_length_le (by omega)]
        have := claim _ (Nat.le_refl _)
        rwa [List.take_length] at this

/-! ### Existence of a linear extension -/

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

theorem exists_linExt_aux (S T : Tree) (n : Nat) :
    ∀ l : List Cell, l.Nodup → (∀ c ∈ l, c ∈ cells S T) → (∀ k, Admissible S T (l.take k)) →
      (remaining S T l).length = n → ∃ l', IsLinExt S T l' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l hnd hsub hadm hn
    cases hr : remaining S T l with
    | nil =>
      refine ⟨l, hnd, fun c => ⟨hsub c, fun hc => ?_⟩, hadm⟩
      apply Classical.byContradiction; intro hcl
      have : c ∈ remaining S T l := List.mem_filter.mpr ⟨hc, by simpa using hcl⟩
      rw [hr] at this; exact absurd this List.not_mem_nil
    | cons c0 r =>
      have hc0 : c0 ∈ remaining S T l := hr ▸ List.mem_cons_self
      obtain ⟨hc0c, hc0l⟩ := List.mem_filter.mp hc0
      have hc0l : c0 ∉ l := by simpa using hc0l
      have hl : Admissible S T l := by have := hadm l.length; rwa [List.take_length] at this
      obtain ⟨p, hpc, hpl, hpad⟩ :=
        exists_cover_step hl (admissible_cells S T) ⟨c0, hc0c, hc0l⟩
      have hlt : (remaining S T (p :: l)).length < n := hn ▸ remaining_lt hpc hpl
      have hrem : remaining S T (l ++ [p]) = remaining S T (p :: l) := by
        unfold remaining
        apply List.filter_congr
        intro c _
        rw [decide_eq_decide]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact not_congr or_comm
      refine ih _ (by rw [hrem]; exact hlt) (l ++ [p]) ?_ ?_ ?_ rfl
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        rw [hab, hb] at ha
        exact hpl ha
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hsub c hc
        · rw [List.mem_singleton] at hc; rw [hc]; exact hpc
      · intro k
        by_cases hk : k ≤ l.length
        · rw [List.take_append_of_le_length hk]; exact hadm k
        · rw [List.take_of_length_le (by simp; omega)]
          exact admissible_of_setEq
            (fun c => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              exact or_comm)
            hpad

/-- **A linear extension of `V(S) × V(T)^op` exists**, hence a maximal chain. -/
theorem exists_linExt (S T : Tree) : ∃ l, IsLinExt S T l :=
  exists_linExt_aux S T _ [] List.nodup_nil (fun _ hc => absurd hc List.not_mem_nil)
    (fun _ => by rw [List.take_nil]; exact admissible_nil S T) rfl

theorem exists_maxChain (S T : Tree) : ∃ c, IsMaxChain S T c :=
  let ⟨l, hl⟩ := exists_linExt S T
  ⟨prefixChain l, linExt_maxChain hl⟩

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

theorem linExtFrom_pos (S T : Tree) (n : Nat) :
    ∀ A : List Cell, Admissible S T A → (remaining S T A).length = n → 1 ≤ linExtFrom S T A := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro A hA hn
    rw [linExtFrom]
    split
    · exact Nat.le_refl 1
    · rename_i hne
      obtain ⟨c0, hc0⟩ : ∃ c0, c0 ∈ remaining S T A := by
        cases h : remaining S T A with
        | nil => exact absurd h hne
        | cons c r => exact ⟨c, List.mem_cons_self⟩
      obtain ⟨hc0c, hc0A⟩ := List.mem_filter.mp hc0
      obtain ⟨p, hpc, hpA, hpad⟩ :=
        exists_cover_step hA (admissible_cells S T) ⟨c0, hc0c, by simpa using hc0A⟩
      have hp : p ∈ (remaining S T A).filter fun p => admissibleB (vertices S) (vertices T) (p :: A) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hpc, by simpa using hpA⟩, admissibleB_iff.mpr hpad⟩
      have h1 : linExtFrom S T (p :: A) ≤
          sumList ((((remaining S T A).filter fun p =>
            admissibleB (vertices S) (vertices T) (p :: A)).attach).map
              fun x => linExtFrom S T (x.1 :: A)) :=
        le_sumList_of_mem (List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩)
      have h2 := ih _ (hn ▸ remaining_lt hpc hpA) (p :: A) hpad rfl
      omega

/-- **There is at least one maximal chain / linear extension.** -/
theorem linExtCount_pos (S T : Tree) : 1 ≤ linExtCount S T :=
  linExtFrom_pos S T _ [] (admissible_nil S T) rfl

def subsetB (A B : Shuffle) : Bool := A.all fun p => decide (p ∈ B)

/-- `B` covers `A`: `A ⊆ B ⊆ A ∪ {p}` for some `p ∈ B \ A` (the test of `covers_iff`). -/
def coversB (A B : Shuffle) : Bool :=
  subsetB A B && B.any fun p => !(decide (p ∈ A)) && subsetB B (p :: A)

def maxChainsAux (S T : Tree) : Nat → Shuffle → Nat
  | 0, _ => 1
  | n + 1, A => sumList (((shuffles S T).filter (coversB A)).map fun B => maxChainsAux S T n B)

/-- Number of maximal chains of the enumeration `shuffles S T` starting at
`[]` = ⊥ with `|V(S)|·|V(T)|` covering steps (evaluated; compared with
`linExtCount` below). -/
def maxChainCount (S T : Tree) : Nat := maxChainsAux S T (cells S T).length []


/-! # New material

## G1. The coefficients of `rankPoly` count admissible sets by size -/

/-- The coefficient of `q^k` of a coefficient list. -/
def coeff (p : List Nat) (k : Nat) : Nat := p.getD k 0

theorem coeff_nil (k : Nat) : coeff [] k = 0 := by simp [coeff]
theorem coeff_cons_zero (a : Nat) (p : List Nat) : coeff (a :: p) 0 = a := by simp [coeff]
theorem coeff_cons_succ (a : Nat) (p : List Nat) (k : Nat) :
    coeff (a :: p) (k + 1) = coeff p k := by simp [coeff]

theorem coeff_polyAdd : ∀ (p q : List Nat) (k : Nat),
    coeff (polyAdd p q) k = coeff p k + coeff q k
  | [], q, k => by simp [polyAdd, coeff_nil]
  | a :: p, [], k => by simp [polyAdd, coeff_nil]
  | a :: p, b :: q, 0 => by simp only [polyAdd, coeff_cons_zero]
  | a :: p, b :: q, k + 1 => by simp only [polyAdd, coeff_cons_succ, coeff_polyAdd p q k]

theorem coeff_map_mul (a : Nat) : ∀ (q : List Nat) (k : Nat),
    coeff (q.map fun x => a * x) k = a * coeff q k
  | [], k => by simp [coeff_nil]
  | x :: q, 0 => by simp only [List.map_cons, coeff_cons_zero]
  | x :: q, k + 1 => by simp only [List.map_cons, coeff_cons_succ, coeff_map_mul a q k]

theorem coeff_shiftBy : ∀ (n : Nat) (p : List Nat) (k : Nat),
    coeff (shiftBy n p) k = if n ≤ k then coeff p (k - n) else 0
  | 0, p, k => by simp [shiftBy]
  | n + 1, p, 0 => by simp [shiftBy, List.replicate_succ, coeff_cons_zero]
  | n + 1, p, k + 1 => by
    have : shiftBy (n + 1) p = 0 :: shiftBy n p := by simp [shiftBy, List.replicate_succ]
    rw [this, coeff_cons_succ, coeff_shiftBy n p k]
    by_cases h : n ≤ k
    · have h' : n + 1 ≤ k + 1 := by omega
      simp only [h, h', ↓reduceIte, Nat.add_sub_add_right]
    · have h' : ¬ n + 1 ≤ k + 1 := by omega
      simp only [h, h', ↓reduceIte]

theorem coeff_one (k : Nat) : coeff [1] k = if k = 0 then 1 else 0 := by
  cases k <;> simp [coeff_cons_zero, coeff_cons_succ, coeff_nil]

/-- Convolution of coefficient sequences: `(f * g)_k = Σ_{i ≤ k} f_i g_{k-i}`. -/
def conv (f g : Nat → Nat) (k : Nat) : Nat :=
  sumList ((List.range (k + 1)).map fun i => f i * g (k - i))

theorem sumList_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_add f g l]; omega

theorem sumList_map_zero {α : Type} (f : α → Nat) (h : ∀ x, f x = 0) :
    ∀ l : List α, sumList (l.map f) = 0
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, h x, sumList_map_zero f h l]

theorem conv_zero_right_arg (f g : Nat → Nat) : conv f g 0 = f 0 * g 0 := by
  simp [conv, List.range_succ, sumList]

theorem conv_succ (f g : Nat → Nat) (k : Nat) :
    conv f g (k + 1) = f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k := by
  unfold conv
  rw [List.range_succ_eq_map, List.map_cons, sumList, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_sub_add_right]

theorem conv_add_left (f₁ f₂ g : Nat → Nat) (k : Nat) :
    conv (fun i => f₁ i + f₂ i) g k = conv f₁ g k + conv f₂ g k := by
  unfold conv
  rw [← sumList_map_add]
  congr 1
  exact List.map_congr_left fun i _ => Nat.add_mul _ _ _

theorem sumList_range_delta (n : Nat) (h : Nat → Nat) : ∀ m : Nat,
    sumList ((List.range m).map fun i => (if n = i then 1 else 0) * h i) =
      if n < m then h n else 0
  | 0 => by simp [sumList]
  | m + 1 => by
    rw [List.range_succ, List.map_append, sumList_append, sumList_range_delta n h m]
    simp only [List.map_cons, List.map_nil, sumList]
    by_cases h1 : n < m
    · have h2 : n < m + 1 := by omega
      have h3 : n ≠ m := by omega
      simp [h1, h2, h3]
    · by_cases h2 : n = m
      · subst h2; simp
      · have h3 : ¬ n < m + 1 := by omega
        simp [h1, h2, h3]

theorem conv_delta (n : Nat) (g : Nat → Nat) (k : Nat) :
    conv (fun i => if n = i then 1 else 0) g k = if n ≤ k then g (k - n) else 0 := by
  unfold conv
  rw [sumList_range_delta n (fun i => g (k - i)) (k + 1)]
  by_cases h : n ≤ k
  · have h' : n < k + 1 := by omega
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ n < k + 1 := by omega
    simp only [h, h', ↓reduceIte]

theorem conv_zero_left (g : Nat → Nat) (k : Nat) : conv (fun _ => 0) g k = 0 := by
  unfold conv
  exact sumList_map_zero _ (fun _ => Nat.zero_mul _) _

/-- **Coefficients of a product are the convolution of the coefficients.** -/
theorem coeff_polyMul : ∀ (p q : List Nat) (k : Nat),
    coeff (polyMul p q) k = conv (coeff p) (coeff q) k
  | [], q, k => by
    rw [polyMul, coeff_nil]
    have : coeff [] = fun _ => 0 := funext coeff_nil
    rw [this, conv_zero_left]
  | a :: p, q, 0 => by
    rw [polyMul, coeff_polyAdd, coeff_map_mul, coeff_cons_zero, conv_zero_right_arg,
      coeff_cons_zero, Nat.add_zero]
  | a :: p, q, k + 1 => by
    rw [polyMul, coeff_polyAdd, coeff_map_mul, coeff_cons_succ, coeff_polyMul p q k,
      conv_succ, coeff_cons_zero]
    have : (fun i => coeff (a :: p) (i + 1)) = coeff p := funext fun i => coeff_cons_succ a p i
    rw [this]

/-! ### Counting the entries of a list of shuffles by length -/

/-- `cntLen L k`: the number of entries of `L` of length `k`. -/
def cntLen : List Shuffle → Nat → Nat
  | [], _ => 0
  | A :: L, k => (if A.length = k then 1 else 0) + cntLen L k

theorem cntLen_append (L M : List Shuffle) (k : Nat) :
    cntLen (L ++ M) k = cntLen L k + cntLen M k := by
  induction L with
  | nil => simp [cntLen]
  | cons A L ih => simp only [List.cons_append, cntLen, ih]; omega

theorem cntLen_map_of_length (f : Shuffle → Shuffle) (hf : ∀ A, (f A).length = A.length) :
    ∀ (L : List Shuffle) (k : Nat), cntLen (L.map f) k = cntLen L k
  | [], _ => rfl
  | A :: L, k => by simp only [List.map_cons, cntLen, hf, cntLen_map_of_length f hf L k]

theorem cntLen_map_append (C : Shuffle) : ∀ (L : List Shuffle) (k : Nat),
    cntLen (L.map (C ++ ·)) k = if C.length ≤ k then cntLen L (k - C.length) else 0
  | [], k => by simp [cntLen]
  | A :: L, k => by
    simp only [List.map_cons, cntLen, cntLen_map_append C L k, List.length_append]
    by_cases h : C.length ≤ k
    · by_cases h' : A.length = k - C.length
      · simp [h, h', Nat.add_sub_cancel' h]
      · have h'' : ¬ C.length + A.length = k := by omega
        simp only [h, h'', ↓reduceIte, h']
    · have h'' : ¬ C.length + A.length = k := by omega
      simp only [h, h'', ↓reduceIte]

theorem cntLen_cons (A : Shuffle) (L : List Shuffle) :
    cntLen (A :: L) = fun k => (if A.length = k then 1 else 0) + cntLen L k := rfl

theorem cntLen_product (L M : List Shuffle) (k : Nat) :
    cntLen (product L M) k = conv (cntLen L) (cntLen M) k := by
  induction L generalizing k with
  | nil =>
    show 0 = _
    have : cntLen [] = fun _ => 0 := rfl
    rw [this, conv_zero_left]
  | cons A L ih =>
    rw [product, cntLen_append, cntLen_map_append, ih, cntLen_cons, conv_add_left, conv_delta]

theorem cntLen_singleton_nil (k : Nat) : cntLen [[]] k = coeff [1] k := by
  rw [coeff_one]; cases k <;> simp [cntLen]

theorem length_tagS (i : Nat) (A : Shuffle) : (tagS i A).length = A.length := by simp [tagS]
theorem length_tagT (j : Nat) (A : Shuffle) : (tagT j A).length = A.length := by simp [tagT]

theorem cntLen_prodS {α : Type} (f : α → List Shuffle) (g : α → List Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, cntLen (f x) = coeff (g x)) →
      ∀ i, cntLen (prodS i (xs.map f)) = coeff (polyProd (xs.map g))
  | [], _, i => funext fun k => by simp only [List.map_nil, prodS, polyProd, cntLen_singleton_nil]
  | x :: xs, h, i => funext fun k => by
    simp only [List.map_cons, prodS, polyProd]
    rw [cntLen_product, coeff_polyMul]
    have e1 : cntLen ((f x).map (tagS i)) = coeff (g x) := by
      funext k; rw [cntLen_map_of_length _ (length_tagS i)]
      exact congrFun (h x List.mem_cons_self) k
    have e2 := cntLen_prodS f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) (i + 1)
    rw [e1, e2]

theorem cntLen_prodT {α : Type} (f : α → List Shuffle) (g : α → List Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, cntLen (f x) = coeff (g x)) →
      ∀ j, cntLen (prodT j (xs.map f)) = coeff (polyProd (xs.map g))
  | [], _, j => funext fun k => by simp only [List.map_nil, prodT, polyProd, cntLen_singleton_nil]
  | x :: xs, h, j => funext fun k => by
    simp only [List.map_cons, prodT, polyProd]
    rw [cntLen_product, coeff_polyMul]
    have e1 : cntLen ((f x).map (tagT j)) = coeff (g x) := by
      funext k; rw [cntLen_map_of_length _ (length_tagT j)]
      exact congrFun (h x List.mem_cons_self) k
    have e2 := cntLen_prodT f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) (j + 1)
    rw [e1, e2]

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

/-- **G1, core statement.** The coefficient of `q^k` in `rankPoly T S` is the
number of entries of `shuffles S T` (the admissible subsets of `V(S) × V(T)`,
down-closed in `S`, up-closed in `T`) with exactly `k` elements. -/
theorem cntLen_shuffles : ∀ S T : Tree, cntLen (shuffles S T) = coeff (rankPoly T S)
  | node ss, node ts => funext fun k => by
    rw [shuffles.eq_1, rankPoly.eq_1, cntLen_append, cntLen_map_append, coeff_polyAdd,
      coeff_shiftBy]
    have hcol : (column (vertices (node ts))).length = (node ts).size := by
      rw [column, List.length_map, length_vertices]
    rw [hcol]
    have h1 := cntLen_prodS (fun s => shuffles s (node ts)) (fun s => rankPoly (node ts) s) ss
      (fun s hs => cntLen_shuffles s (node ts)) 0
    have h2 := cntLen_prodT (fun t => shuffles (node ss) t) (fun t => rankPoly t (node ss)) ts
      (fun t ht => cntLen_shuffles (node ss) t) 0
    rw [h1, h2, Nat.add_comm]
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem coeff_reverse (p : List Nat) (k : Nat) (hk : k < p.length) :
    coeff p.reverse k = coeff p (p.length - 1 - k) := by
  simp only [coeff, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]

/-- **G1 (paper orientation).** For `k ≤ |V(S)|·|V(T)|`, the coefficient of `q^k`
in `rankPoly S T` is the number of admissible `A` (Lean orientation) with
`|A| = |V(S)|·|V(T)| - k`, i.e. the number of complements `B = V(S)×V(T) \ A`
(the paper's sets `B_R`, up-closed in `S` and down-closed in `T`) of size `k`:
the number of shuffles of height `k`. -/
theorem coeff_rankPoly_height (S T : Tree) (k : Nat) (hk : k ≤ S.size * T.size) :
    coeff (rankPoly S T) k = cntLen (shuffles S T) (S.size * T.size - k) := by
  have hk' : k < (rankPoly T S).length := by
    rw [length_rankPoly, Nat.mul_comm]; omega
  rw [rankPoly_reverse T S, coeff_reverse _ _ hk', length_rankPoly,
    ← cntLen_shuffles, Nat.mul_comm T.size S.size, Nat.add_sub_cancel]

/-! ### Entries of `shuffles S T` are duplicate-free, so length = cardinality -/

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

theorem nodup_mem_prodS : ∀ (i : Nat) (Ls : List (List Shuffle)), (∀ L ∈ Ls, ∀ A ∈ L, A.Nodup) →
    ∀ A ∈ prodS i Ls, A.Nodup
  | _, [], _, A, hA => by simp [prodS] at hA; subst hA; exact List.nodup_nil
  | i, L :: Ls, h, A, hA => by
    simp only [prodS] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA1
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => ?_) (h L List.mem_cons_self B hB),
      nodup_mem_prodS (i + 1) Ls (fun L' hL' => h L' (List.mem_cons_of_mem _ hL')) A2 hA2, ?_⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at e
      exact Prod.ext e.1 e.2
    · intro a ha b hb hab
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodS hA2 b hb
      rw [← hab] at hk
      simp only [List.cons.injEq] at hk; omega

theorem nodup_mem_prodT : ∀ (j : Nat) (Ls : List (List Shuffle)), (∀ L ∈ Ls, ∀ A ∈ L, A.Nodup) →
    ∀ A ∈ prodT j Ls, A.Nodup
  | _, [], _, A, hA => by simp [prodT] at hA; subst hA; exact List.nodup_nil
  | j, L :: Ls, h, A, hA => by
    simp only [prodT] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := mem_product.mp hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA1
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => ?_) (h L List.mem_cons_self B hB),
      nodup_mem_prodT (j + 1) Ls (fun L' hL' => h L' (List.mem_cons_of_mem _ hL')) A2 hA2, ?_⟩
    · simp only [Prod.mk.injEq, List.cons.injEq, true_and] at e
      exact Prod.ext e.1 e.2
    · intro a ha b hb hab
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, w, hk, hjk⟩ := head_of_mem_prodT hA2 b hb
      rw [← hab] at hk
      simp only [List.cons.injEq] at hk; omega

/-- **Every entry of `shuffles S T` is duplicate-free**, so its length is the
cardinality of the admissible set it represents. -/
theorem shuffles_mem_nodup : ∀ (S T : Tree), ∀ A ∈ shuffles S T, A.Nodup
  | node ss, node ts, A, hA => by
    rw [shuffles.eq_1] at hA
    rcases List.mem_append.mp hA with h | h
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj (fun a b e => by cases e; rfl) (vertices_nodup _),
        nodup_mem_prodS 0 _ ?_ B hB, ?_⟩
      · intro L hL C hC
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hL
        exact shuffles_mem_nodup s (node ts) C hC
      · intro a ha b hb hab
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨k, w, hk, _⟩ := head_of_mem_prodS hB b hb
        rw [← hab] at hk; cases hk
    · refine nodup_mem_prodT 0 _ ?_ A h
      intro L hL C hC
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL
      exact shuffles_mem_nodup (node ss) t C hC
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- Two duplicate-free lists with the same members have the same length. -/
theorem length_eq_of_setEq {A B : Shuffle} (hA : A.Nodup) (hB : B.Nodup) (h : SetEq A B) :
    A.length = B.length :=
  ((List.perm_ext_iff_of_nodup hA hB).mpr h).length_eq

/-- **G1, bundled.** For all trees `S`, `T`:
* every entry of `shuffles S T` is duplicate-free (so by `lattice_theorem` the
  entries are the admissible subsets of `V(S) × V(T)`, each once, and the
  length of an entry is the cardinality of the set);
* any duplicate-free admissible `A` has the same length as its (unique)
  representative in `shuffles S T`;
* coefficient `k` of `rankPoly T S` = number of admissible sets of size `k`;
* coefficient `k` of `rankPoly S T` = number of admissible sets of size
  `|V(S)||V(T)| - k` (= number of shuffles of height `k` in the paper's
  orientation `B_R = V(S)×V(T) \ A`). -/
theorem rankPoly_semantics (S T : Tree) :
    (∀ A ∈ shuffles S T, A.Nodup) ∧
    (∀ A, Admissible S T A → A.Nodup → ∃ B ∈ shuffles S T, SetEq A B ∧ A.length = B.length) ∧
    (∀ k, coeff (rankPoly T S) k = cntLen (shuffles S T) k) ∧
    (∀ k, k ≤ S.size * T.size →
      coeff (rankPoly S T) k = cntLen (shuffles S T) (S.size * T.size - k)) :=
  ⟨shuffles_mem_nodup S T,
   fun A hA hnd =>
    let ⟨B, hB, hAB⟩ := shuffles_complete S T A hA
    ⟨B, hB, hAB, length_eq_of_setEq hnd (shuffles_mem_nodup S T B hB) hAB⟩,
   fun k => (congrFun (cntLen_shuffles S T) k).symm,
   coeff_rankPoly_height S T⟩

/-! ## G2. `upCounts S` lists `|↑A|` over the genuine ideals `A` of `V(S)`

An ideal of `V(S)` is a down-closed set of vertices. The admissible subsets of
`V(S) × V(C)` (`C = node []`, one vertex `[]`) are exactly `I × {[]}` for the
ideals `I`, so `ideals S` is read off the enumeration `shuffles S (node [])`
and inherits soundness, completeness and injectivity from the lattice theorem. -/

/-- `I` (a list of vertices) is an ideal (down-set) of `V(S)`. -/
def IsIdeal (S : Tree) (I : List Vertex) : Prop :=
  (∀ v ∈ I, v ∈ vertices S) ∧ ∀ v ∈ I, ∀ w ∈ vertices S, w <+: v → w ∈ I

/-- First coordinates of a list of pairs. -/
def fsts (A : Shuffle) : List Vertex := A.map Prod.fst

/-- The ideals of `V(S)`, one entry per ideal. -/
def ideals (S : Tree) : List (List Vertex) := (shuffles S (node [])).map fsts

theorem vertices_C : vertices (node []) = [[]] := by simp [vertices, withIdx]

theorem snd_of_mem_shuffles_C {S : Tree} {A : Shuffle} (hA : A ∈ shuffles S (node []))
    {p : Vertex × Vertex} (hp : p ∈ A) : p.2 = [] := by
  have := ((shuffles_sound S _ A hA).sub p hp).2
  rw [vertices_C, List.mem_singleton] at this; exact this

theorem mem_fsts_of_C {S : Tree} {A : Shuffle} (hA : A ∈ shuffles S (node [])) {v : Vertex} :
    v ∈ fsts A ↔ (v, []) ∈ A := by
  simp only [fsts, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := snd_of_mem_shuffles_C hA hp
    have e : p = (p.1, []) := Prod.ext rfl this
    rw [← e]; exact hp
  · intro h; exact ⟨_, h, rfl⟩

/-- **Soundness.** Every entry of `ideals S` is an ideal of `V(S)`. -/
theorem ideals_sound (S : Tree) : ∀ I ∈ ideals S, IsIdeal S I := by
  intro I hI
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hI
  have hadm := shuffles_sound S _ A hA
  refine ⟨fun v hv => ?_, fun v hv w hw hwv => ?_⟩
  · rw [mem_fsts_of_C hA] at hv
    exact (hadm.sub _ hv).1
  · rw [mem_fsts_of_C hA] at hv ⊢
    exact hadm.down _ hv w hw hwv

/-- **Completeness.** Every ideal of `V(S)` has the same members as some entry. -/
theorem ideals_complete (S : Tree) (I : List Vertex) (hI : IsIdeal S I) :
    ∃ J ∈ ideals S, ∀ v, v ∈ I ↔ v ∈ J := by
  let A : Shuffle := I.map fun v => (v, [])
  have memA : ∀ p, p ∈ A ↔ p.1 ∈ I ∧ p.2 = [] := by
    intro p
    simp only [A, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩
  have hadm : Admissible S (node []) A := {
    sub := fun p hp => by
      obtain ⟨h1, h2⟩ := (memA p).mp hp
      rw [vertices_C, h2]; exact ⟨hI.1 _ h1, List.mem_singleton_self _⟩
    down := fun p hp s' hs' hpre => by
      obtain ⟨h1, h2⟩ := (memA p).mp hp
      exact (memA _).mpr ⟨hI.2 _ h1 s' hs' hpre, h2⟩
    up := fun p hp t' ht' _ => by
      obtain ⟨h1, _⟩ := (memA p).mp hp
      rw [vertices_C, List.mem_singleton] at ht'
      exact (memA _).mpr ⟨h1, ht'⟩ }
  obtain ⟨B, hB, hAB⟩ := shuffles_complete S _ A hadm
  refine ⟨fsts B, List.mem_map.mpr ⟨B, hB, rfl⟩, fun v => ?_⟩
  rw [mem_fsts_of_C hB, ← hAB, memA]
  simp

/-- **Injectivity.** Entries of `ideals S` with the same members are equal. -/
theorem ideals_inj (S : Tree) : ∀ I ∈ ideals S, ∀ J ∈ ideals S, (∀ v, v ∈ I ↔ v ∈ J) → I = J := by
  intro I hI J hJ h
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hI
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hJ
  have : A = B := by
    apply shuffles_inj S _ A hA B hB
    intro p
    have e : ∀ C ∈ shuffles S (node []), p ∈ C ↔ p.2 = [] ∧ p.1 ∈ fsts C := by
      intro C hC
      constructor
      · intro hp
        have h2 := snd_of_mem_shuffles_C hC hp
        refine ⟨h2, (mem_fsts_of_C hC).mpr ?_⟩
        have e : p = (p.1, []) := Prod.ext rfl h2
        rw [← e]; exact hp
      · rintro ⟨h2, h1⟩
        have e : p = (p.1, []) := Prod.ext rfl h2
        rw [e]; exact (mem_fsts_of_C hC).mp h1
    rw [e A hA, e B hB, h]
  rw [this]

/-- `ideals S` has no repeated entry. -/
theorem ideals_nodup (S : Tree) : (ideals S).Nodup :=
  nodup_map_on fsts _ (fun A hA B hB e => shuffles_inj S _ A hA B hB (fun p => by
      have hl := fun C (hC : C ∈ shuffles S (node [])) =>
        (show p ∈ C ↔ p.2 = [] ∧ (p.1, []) ∈ C from
          ⟨fun hp => ⟨snd_of_mem_shuffles_C hC hp, by
              have e : p = (p.1, []) := Prod.ext rfl (snd_of_mem_shuffles_C hC hp)
              rw [← e]; exact hp⟩,
           fun ⟨h2, h1⟩ => by
              have e : p = (p.1, []) := Prod.ext rfl h2
              rw [e]; exact h1⟩)
      rw [hl A hA, hl B hB, ← mem_fsts_of_C hA, ← mem_fsts_of_C hB, e]))
    (shuffles_nodup S _)

/-- Each ideal is listed without repeated vertices. -/
theorem ideals_mem_nodup (S : Tree) : ∀ I ∈ ideals S, I.Nodup := by
  intro I hI
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hI
  exact nodup_map_on Prod.fst A (fun p hp q hq e =>
      Prod.ext e ((snd_of_mem_shuffles_C hA hp).trans (snd_of_mem_shuffles_C hA hq).symm))
    (shuffles_mem_nodup S _ A hA)

/-- There are `d S` ideals. -/
theorem length_ideals (S : Tree) : (ideals S).length = d S := by
  rw [ideals, List.length_map, length_shuffles, sh_C]

/-! ### The recursive structure of `ideals` -/

def tagV (i : Nat) (I : List Vertex) : List Vertex := I.map (i :: ·)

/-- All concatenations, for lists of vertices. -/
def productV : List (List Vertex) → List (List Vertex) → List (List Vertex)
  | [], _ => []
  | A :: L, M => M.map (A ++ ·) ++ productV L M

def prodV : Nat → List (List (List Vertex)) → List (List Vertex)
  | _, [] => [[]]
  | i, L :: Ls => productV (L.map (tagV i)) (prodV (i + 1) Ls)

theorem map_fsts_product (L M : List Shuffle) :
    (product L M).map fsts = productV (L.map fsts) (M.map fsts) := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    simp only [product, List.map_append, List.map_map, ih, List.map_cons, productV]
    congr 1
    apply List.map_congr_left
    intro B _
    simp [fsts]

theorem map_fsts_prodS : ∀ (i : Nat) (Ls : List (List Shuffle)),
    (prodS i Ls).map fsts = prodV i (Ls.map fun L => L.map fsts)
  | _, [] => rfl
  | i, L :: Ls => by
    simp only [prodS, map_fsts_product, List.map_cons, prodV, map_fsts_prodS (i + 1) Ls,
      List.map_map]
    congr 2
    funext B
    simp [fsts, tagV, tagS]

/-- `J(V(node cs)) = {{root} ∪ ⋃ᵢ tagᵢ Aᵢ} ∪ {∅}`. -/
theorem ideals_node (cs : List Tree) :
    ideals (node cs) = (prodV 0 (cs.map ideals)).map ([] :: ·) ++ [[]] := by
  rw [ideals, shuffles.eq_1, List.map_append, List.map_nil]
  simp only [prodT, List.map_map]
  rw [List.map_cons, List.map_nil]
  congr 1
  have : (fsts ∘ fun A => column (vertices (node [])) ++ A) = (([] :: ·) ∘ fsts) := by
    funext A; simp [fsts, column, vertices_C]
  rw [this, ← List.map_map, map_fsts_prodS, List.map_map]
  rfl

theorem head_of_mem_prodV : ∀ {i : Nat} {Ls : List (List (List Vertex))} {J : List Vertex},
    J ∈ prodV i Ls → ∀ v ∈ J, ∃ k w, v = k :: w ∧ i ≤ k
  | _, [], J, hJ, v, hv => by
    simp [prodV] at hJ; subst hJ; cases hv
  | i, L :: Ls, J, hJ, v, hv => by
    simp only [prodV] at hJ
    obtain ⟨J1, hJ1, J2, hJ2, rfl⟩ := (show ∀ {L M : List (List Vertex)} {C},
        C ∈ productV L M → ∃ A ∈ L, ∃ B ∈ M, C = A ++ B from by
      intro L M C hC
      induction L with
      | nil => cases hC
      | cons A L ih =>
        rcases List.mem_append.mp hC with h | h
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h
          exact ⟨A, List.mem_cons_self, B, hB, rfl⟩
        · obtain ⟨A', hA', B, hB, e⟩ := ih h
          exact ⟨A', List.mem_cons_of_mem _ hA', B, hB, e⟩) hJ
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hJ1
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
      exact ⟨i, w, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, hk, hik⟩ := head_of_mem_prodV hJ2 v h
      exact ⟨k, w, hk, by omega⟩

/-! ### Counting the ideals above an ideal -/

/-- `cntSup L I`: the number of entries `J` of `L` with `I ⊆ J`. -/
def cntSup : List (List Vertex) → List Vertex → Nat
  | [], _ => 0
  | J :: L, I => (if ∀ v ∈ I, v ∈ J then 1 else 0) + cntSup L I

/-- `|↑I|` for every listed ideal `I`, in the order of `ideals S`. -/
def upList (S : Tree) : List Nat := (ideals S).map (cntSup (ideals S))

theorem cntSup_nil_ideal : ∀ L : List (List Vertex), cntSup L [] = L.length
  | [] => rfl
  | J :: L => by simp [cntSup, cntSup_nil_ideal L, Nat.add_comm]

theorem cntSup_append (L M : List (List Vertex)) (I : List Vertex) :
    cntSup (L ++ M) I = cntSup L I + cntSup M I := by
  induction L with
  | nil => simp [cntSup]
  | cons J L ih => simp only [List.cons_append, cntSup, ih]; omega

theorem cntSup_root (J : List Vertex) (hJ : ∀ v ∈ J, v ≠ []) :
    ∀ P : List (List Vertex), cntSup (P.map ([] :: ·)) ([] :: J) = cntSup P J
  | [] => rfl
  | J' :: P => by
    simp only [List.map_cons, cntSup, cntSup_root J hJ P]
    have : (∀ v ∈ [] :: J, v ∈ [] :: J') ↔ (∀ v ∈ J, v ∈ J') := by
      constructor
      · intro h v hv
        rcases List.mem_cons.mp (h v (List.mem_cons_of_mem _ hv)) with e | e
        · exact absurd e (hJ v hv)
        · exact e
      · intro h v hv
        rcases List.mem_cons.mp hv with e | e
        · rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h v e)
    by_cases h : ∀ v ∈ J, v ∈ J'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (this.mpr h))]
    · have h' : ¬ ∀ v ∈ [] :: J, v ∈ [] :: J' := fun h'' => h (this.mp h'')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

/-- Heads `≥ i` (used for separation of the tagged pieces). -/
def HeadsGe (i : Nat) (J : List Vertex) : Prop := ∀ v ∈ J, ∃ k w, v = k :: w ∧ i ≤ k

theorem subset_tag_append_iff {i : Nat} {J1 J1' J2 J2' : List Vertex}
    (h2 : HeadsGe (i + 1) J2) (h2' : HeadsGe (i + 1) J2') :
    (∀ v ∈ tagV i J1 ++ J2, v ∈ tagV i J1' ++ J2') ↔
      (∀ v ∈ J1, v ∈ J1') ∧ (∀ v ∈ J2, v ∈ J2') := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have := h (i :: v) (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
      rcases List.mem_append.mp this with e | e
      · obtain ⟨w, hw, he⟩ := List.mem_map.mp e
        cases he; exact hw
      · obtain ⟨k, w, he, hk⟩ := h2' _ e
        cases he; omega
    · have := h v (List.mem_append_right _ hv)
      rcases List.mem_append.mp this with e | e
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp e
        obtain ⟨k, w', he, hk⟩ := h2 _ hv
        cases he; omega
      · exact e
  · rintro ⟨h1, h2⟩ v hv
    rcases List.mem_append.mp hv with e | e
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp e
      exact List.mem_append_left _ (List.mem_map.mpr ⟨w, h1 w hw, rfl⟩)
    · exact List.mem_append_right _ (h2 v e)

theorem ite_mul_one (p : Prop) [Decidable p] (c : Nat) :
    (if p then 1 else 0) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem cntSup_map_tag_append {i : Nat} (A J1 J2 : List Vertex) (hJ2 : HeadsGe (i + 1) J2) :
    ∀ M : List (List Vertex), (∀ B ∈ M, HeadsGe (i + 1) B) →
      cntSup (M.map (tagV i A ++ ·)) (tagV i J1 ++ J2) =
        (if ∀ v ∈ J1, v ∈ A then 1 else 0) * cntSup M J2
  | [], _ => by simp [cntSup]
  | B :: M, hM => by
    simp only [List.map_cons, cntSup]
    rw [cntSup_map_tag_append A J1 J2 hJ2 M (fun B' hB' => hM B' (List.mem_cons_of_mem _ hB')),
      Nat.mul_add]
    congr 1
    have hiff := subset_tag_append_iff (J1 := J1) (J1' := A) hJ2 (hM B List.mem_cons_self)
    by_cases h1 : ∀ v ∈ J1, v ∈ A
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Nat.one_mul]
      by_cases h2 : ∀ v ∈ J2, v ∈ B
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨h1, h2⟩))]
      · have : ¬ ∀ v ∈ tagV i J1 ++ J2, v ∈ tagV i A ++ B := fun h => h2 (hiff.mp h).2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false this)]
    · have : ¬ ∀ v ∈ tagV i J1 ++ J2, v ∈ tagV i A ++ B := fun h => h1 (hiff.mp h).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false this),
        Nat.zero_mul]

theorem cntSup_productV {i : Nat} (J1 J2 : List Vertex) (hJ2 : HeadsGe (i + 1) J2)
    (M : List (List Vertex)) (hM : ∀ B ∈ M, HeadsGe (i + 1) B) :
    ∀ L : List (List Vertex),
      cntSup (productV (L.map (tagV i)) M) (tagV i J1 ++ J2) = cntSup L J1 * cntSup M J2
  | [] => by simp [productV, cntSup]
  | A :: L => by
    simp only [List.map_cons, productV, cntSup_append, cntSup_map_tag_append A J1 J2 hJ2 M hM,
      cntSup_productV J1 J2 hJ2 M hM L, cntSup, Nat.add_mul]

theorem map_productV_mulAll {i : Nat} (M : List (List Vertex)) (g : List Vertex → Nat)
    (L : List (List Vertex)) (f : List Vertex → Nat) (h : List Vertex → Nat)
    (hfg : ∀ A ∈ L, ∀ B ∈ M, g (tagV i A ++ B) = f A * h B) :
    (productV (L.map (tagV i)) M).map g = mulAll (L.map f) (M.map h) := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    simp only [List.map_cons, productV, List.map_append, mulAll, List.map_map]
    rw [ih (fun A' hA' B hB => hfg A' (List.mem_cons_of_mem _ hA') B hB)]
    congr 1
    apply List.map_congr_left
    intro B hB
    exact hfg A List.mem_cons_self B hB

theorem mem_productV {L M : List (List Vertex)} {C : List Vertex} :
    C ∈ productV L M → ∃ A ∈ L, ∃ B ∈ M, C = A ++ B := by
  intro hC
  induction L with
  | nil => cases hC
  | cons A L ih =>
    rcases List.mem_append.mp hC with h | h
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h
      exact ⟨A, List.mem_cons_self, B, hB, rfl⟩
    · obtain ⟨A', hA', B, hB, e⟩ := ih h
      exact ⟨A', List.mem_cons_of_mem _ hA', B, hB, e⟩

/-- On a product of independent choices, `|↑I|` is the product of the factors. -/
theorem map_cntSup_prodV : ∀ (i : Nat) (Ls : List (List (List Vertex))),
    (prodV i Ls).map (cntSup (prodV i Ls)) = prodLists (Ls.map fun L => L.map (cntSup L))
  | _, [] => rfl
  | i, L :: Ls => by
    simp only [prodV, List.map_cons, prodLists]
    rw [← map_cntSup_prodV (i + 1) Ls]
    apply map_productV_mulAll
    intro A _ B hB
    exact cntSup_productV A B (fun v hv => head_of_mem_prodV hB v hv) _
      (fun B' hB' v hv => head_of_mem_prodV hB' v hv) L

/-- The recursion of `upList`, matching that of `upCounts` up to moving the
entry of the empty ideal from the end to the front. -/
theorem upList_node (cs : List Tree) :
    upList (node cs) = prodLists (cs.map upList) ++ [d (node cs)] := by
  have hI := ideals_node cs
  unfold upList
  rw [hI, List.map_append, List.map_singleton, cntSup_nil_ideal, ← hI, length_ideals, List.map_map]
  congr 1
  rw [show (cs.map fun S => (ideals S).map (cntSup (ideals S))) =
      (cs.map ideals).map (fun L => L.map (cntSup L)) from by rw [List.map_map]; rfl,
    ← map_cntSup_prodV 0 (cs.map ideals)]
  apply List.map_congr_left
  intro J hJ
  show cntSup (ideals (node cs)) ([] :: J) = _
  rw [hI, cntSup_append, cntSup_root J (fun v hv => by
      obtain ⟨k, w, rfl, _⟩ := head_of_mem_prodV hJ v hv; simp)]
  have h0 : ¬ ∀ v ∈ ([] :: J : List Vertex), v ∈ ([] : List Vertex) :=
    fun h => List.not_mem_nil (h [] List.mem_cons_self)
  show _ + ((if _ then 1 else 0) + 0) = _
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; rfl

theorem mulAll_perm_right (L : List Nat) {M M' : List Nat} (h : M.Perm M') :
    (mulAll L M).Perm (mulAll L M') := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x L ih => exact (h.map _).append ih

theorem mulAll_perm_left {L L' : List Nat} (h : L.Perm L') (M : List Nat) :
    (mulAll L M).Perm (mulAll L' M) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact ih.append_left _
  | swap x y l =>
    simp only [mulAll]
    exact List.perm_append_comm_assoc _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodLists_perm {α : Type} (f g : α → List Nat) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).Perm (g x)) →
      (prodLists (xs.map f)).Perm (prodLists (xs.map g))
  | [], _ => List.Perm.refl _
  | x :: xs, h => by
    simp only [List.map_cons, prodLists]
    exact (mulAll_perm_left (h x List.mem_cons_self) _).trans
      (mulAll_perm_right _ (prodLists_perm f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- **G2.** `upCounts S` is, as a multiset, the list of `|↑I|` (the number of
ideals of `V(S)` containing `I`) over the ideals `I` of `V(S)` enumerated by
`ideals S`. -/
theorem upList_perm_upCounts : ∀ S : Tree, (upList S).Perm (upCounts S)
  | node cs => by
    rw [upList_node, upCounts]
    exact (List.perm_append_singleton _ _).trans
      (List.Perm.cons _ (prodLists_perm upList upCounts cs fun c hc => upList_perm_upCounts c))
termination_by S => S.size
decreasing_by exact size_lt_of_mem hc

theorem sumList_perm {l l' : List Nat} (h : l.Perm l') : sumList l = sumList l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumList, ih]
  | swap x y l => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The star formula over genuine ideals:**
`sh(S, St_m) = Σ_{I ∈ J(V(S))} |↑I|^m`, the sum running over `ideals S`. -/
theorem sh_S_St_ideals (m : Nat) (S : Tree) :
    sh S (St m) = sumList ((ideals S).map fun I => cntSup (ideals S) I ^ m) := by
  rw [sh_S_St, sumList_perm ((upList_perm_upCounts S).map (· ^ m)).symm, upList, List.map_map]
  rfl

/-- **G2, bundled.** `ideals S` enumerates the ideals of `V(S)` (sound,
complete up to set equality, without repetitions, `d S` of them), and
`upCounts S` is a permutation of the list of the numbers `|↑I|` of ideals of
`V(S)` containing `I`, over all ideals `I`. -/
theorem upCounts_semantics (S : Tree) :
    (∀ I ∈ ideals S, IsIdeal S I ∧ I.Nodup) ∧
    (∀ I, IsIdeal S I → ∃ J ∈ ideals S, ∀ v, v ∈ I ↔ v ∈ J) ∧
    (∀ I ∈ ideals S, ∀ J ∈ ideals S, (∀ v, v ∈ I ↔ v ∈ J) → I = J) ∧
    (ideals S).Nodup ∧ (ideals S).length = d S ∧
    ((ideals S).map (cntSup (ideals S))).Perm (upCounts S) :=
  ⟨fun I hI => ⟨ideals_sound S I hI, ideals_mem_nodup S I hI⟩, ideals_complete S,
   ideals_inj S, ideals_nodup S, length_ideals S, upList_perm_upCounts S⟩

/-! ## G3. Maximal chains of the enumeration = linear extensions

`maxChainCount S T` (maximal chains of `shuffles S T` under the one-cell
covering test `coversB`) equals `linExtCount S T` (orderings of the cells all
of whose prefixes are admissible) for all `S`, `T`. The bijection, at each
step, sends a cover `B` of `A` in the enumeration to the unique cell
`newCell A B ∈ B \ A`; its inverse sends an admissible new cell `p` to the
representative of `p :: A` given by the lattice theorem. -/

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

theorem length_remaining_cons {S T : Tree} {A : List Cell} {p : Cell} (hp : p ∈ remaining S T A) :
    (remaining S T (p :: A)).length + 1 = (remaining S T A).length := by
  rw [remaining_cons]
  exact length_filter_ne p _ (nodup_filter _ (cells_nodup S T)) hp

theorem subsetB_iff {A B : Shuffle} : subsetB A B = true ↔ ∀ q ∈ A, q ∈ B := by
  simp [subsetB]

theorem coversB_iff {A B : Shuffle} :
    coversB A B = true ↔ (∀ q ∈ A, q ∈ B) ∧ ∃ p ∈ B, p ∉ A ∧ ∀ q ∈ B, q ∈ p :: A := by
  simp only [coversB, Bool.and_eq_true, List.any_eq_true, subsetB_iff, Bool.not_eq_true',
    decide_eq_false_iff_not]

/-- The cell added by a cover: the first entry of `B` not in `A`. -/
def newCell (A B : Shuffle) : Cell := (B.find? fun p => !(decide (p ∈ A))).getD ([], [])

theorem newCell_spec {A B : Shuffle} {p : Cell} (hpB : p ∈ B) (hpA : p ∉ A)
    (hB : ∀ q ∈ B, q ∈ p :: A) : newCell A B = p := by
  unfold newCell
  cases h : B.find? fun p => !(decide (p ∈ A)) with
  | none =>
    have := List.find?_eq_none.mp h p hpB
    simp [hpA] at this
  | some q =>
    have hq := List.find?_some h
    have hqB := List.mem_of_find?_eq_some h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hq
    rcases List.mem_cons.mp (hB q hqB) with e | e
    · exact e
    · exact absurd e hq

theorem covers_setEq {A B : Shuffle} (h : coversB A B = true) :
    newCell A B ∈ B ∧ newCell A B ∉ A ∧ SetEq B (newCell A B :: A) := by
  obtain ⟨hAB, p, hpB, hpA, hB⟩ := coversB_iff.mp h
  rw [newCell_spec hpB hpA hB]
  refine ⟨hpB, hpA, fun q => ⟨hB q, fun hq => ?_⟩⟩
  rcases List.mem_cons.mp hq with e | e
  · rw [e]; exact hpB
  · exact hAB q e

theorem setEq_cons {A A' : Shuffle} (h : SetEq A A') (p : Cell) : SetEq (p :: A) (p :: A') :=
  fun q => by simp only [List.mem_cons, h q]

theorem sumList_map_perm {α : Type} (g : α → Nat) {l l' : List α} (h : l.Perm l') :
    sumList (l.map g) = sumList (l'.map g) :=
  sumList_perm (h.map g)

/-- **The step bijection**: the new cells of the covers of `A` in the
enumeration are, as a list up to order, the remaining cells `p` with
`p :: A'` admissible (`A'` any list with the members of `A`). -/
theorem newCells_perm (S T : Tree) {A A' : Shuffle} (hAA' : SetEq A A') :
    (((shuffles S T).filter (coversB A)).map (newCell A)).Perm
      ((remaining S T A').filter fun p => admissibleB (vertices S) (vertices T) (p :: A')) := by
  have hLB := nodup_filter (coversB A) (shuffles_nodup S T)
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro p
    constructor
    · intro hp
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hBs, hcov⟩ := List.mem_filter.mp hB
      obtain ⟨hpB, hpA, hBe⟩ := covers_setEq hcov
      have hadmB := shuffles_sound S T B hBs
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_cells.mpr (hadmB.sub _ hpB), ?_⟩, ?_⟩
      · simpa [← hAA' (newCell A B)] using hpA
      · exact admissibleB_iff.mpr (admissible_of_setEq
          (fun q => (hBe q).trans (setEq_cons hAA' _ q)) hadmB)
    · intro hp
      obtain ⟨hpR, hpad⟩ := List.mem_filter.mp hp
      obtain ⟨hpc, hpA'⟩ := List.mem_filter.mp hpR
      have hpA : p ∉ A := by
        intro h; simp only [decide_eq_true_eq] at hpA'; exact hpA' ((hAA' p).mp h)
      obtain ⟨B, hBs, hpB⟩ := shuffles_complete S T _ (admissibleB_iff.mp hpad)
      have hmem : ∀ q, q ∈ B ↔ q ∈ p :: A := fun q =>
        ((hpB q).symm.trans (setEq_cons hAA' p q).symm)
      have hBq : ∀ q ∈ B, q ∈ p :: A := fun q hq => (hmem q).mp hq
      have hpB' : p ∈ B := (hmem p).mpr List.mem_cons_self
      have hcov : coversB A B = true :=
        coversB_iff.mpr ⟨fun q hq => (hmem q).mpr (List.mem_cons_of_mem _ hq), p, hpB', hpA, hBq⟩
      exact List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hBs, hcov⟩, newCell_spec hpB' hpA hBq⟩
  · refine nodup_map_on _ _ (fun B1 hB1 B2 hB2 e => ?_) hLB
    obtain ⟨hB1s, hc1⟩ := List.mem_filter.mp hB1
    obtain ⟨hB2s, hc2⟩ := List.mem_filter.mp hB2
    have h1 := (covers_setEq hc1).2.2
    have h2 := (covers_setEq hc2).2.2
    rw [e] at h1
    exact shuffles_inj S T B1 hB1s B2 hB2s fun q => (h1 q).trans (h2 q).symm
  · exact nodup_filter _ (nodup_filter _ (cells_nodup S T))

theorem maxChainsAux_eq_linExtFrom (S T : Tree) : ∀ (n : Nat) (A A' : Shuffle),
    A ∈ shuffles S T → SetEq A A' → (remaining S T A').length = n →
      maxChainsAux S T n A = linExtFrom S T A'
  | 0, A, A', _, _, hn => by
    rw [maxChainsAux, linExtFrom, ite_eq_left_of_eq_true _ _ (eq_true (List.eq_nil_of_length_eq_zero hn))]
  | n + 1, A, A', hA, hAA', hn => by
    have hne : remaining S T A' ≠ [] := fun h => by rw [h] at hn; cases hn
    rw [maxChainsAux, linExtFrom, ite_eq_right_of_eq_false _ _ (eq_false hne),
      List.attach_map_val (f := fun p => linExtFrom S T (p :: A'))]
    rw [← sumList_map_perm (fun p => linExtFrom S T (p :: A')) (newCells_perm S T hAA'),
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro B hB
    obtain ⟨hBs, hcov⟩ := List.mem_filter.mp hB
    obtain ⟨hpB, hpA, hBe⟩ := covers_setEq hcov
    have hpR : newCell A B ∈ remaining S T A' := by
      have hadmB := shuffles_sound S T B hBs
      refine List.mem_filter.mpr ⟨mem_cells.mpr (hadmB.sub _ hpB), ?_⟩
      simpa [← hAA' (newCell A B)] using hpA
    have hlen := length_remaining_cons hpR
    exact maxChainsAux_eq_linExtFrom S T n B _ hBs
      (fun q => (hBe q).trans (setEq_cons hAA' _ q)) (by omega)

/-- **G3. The two computable counts agree for all trees:** the number of
maximal chains of the enumerated shuffle lattice equals the number of linear
extensions of `V(S) × V(T)^op`. -/
theorem maxChainCount_eq_linExtCount (S T : Tree) : maxChainCount S T = linExtCount S T := by
  obtain ⟨B, hB, hnil⟩ := shuffles_complete S T [] (admissible_nil S T)
  have hB0 : B = [] := by
    cases B with
    | nil => rfl
    | cons q B => exact absurd ((hnil q).mpr List.mem_cons_self) List.not_mem_nil
  subst hB0
  apply maxChainsAux_eq_linExtFrom S T _ [] [] hB (fun _ => Iff.rfl)
  unfold remaining
  rw [List.filter_eq_self.mpr (fun c _ => by simp)]

/-! ## Sanity checks (evaluated) -/

example : ideals (node [node [], node []]) = [[[], [0], [1]], [[], [0]], [[], [1]], [[]], []] := by
  native_decide
example : upList (node [node [], node []]) = [1, 2, 2, 4, 5] := by native_decide
example : upCounts (node [node [], node []]) = [5, 4, 2, 2, 1] := by native_decide
example : (List.range 5).map (cntLen (shuffles (node [node []]) (node [node []]))) =
    [1, 1, 2, 1, 1] := by native_decide
example : maxChainCount (node [node [], node []]) (node [node []]) =
    linExtCount (node [node [], node []]) (node [node []]) := by native_decide

end Tree
end ShuffleSemantics
