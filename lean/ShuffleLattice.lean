/-!
# The lattice theorem for shuffles of two trees (Lean 4 core, no Mathlib)

Self-contained companion to `ShuffleCount.lean` / `ShuffleTheorems.lean`
(same conventions: a tree is its vertex poset, `node cs` a vertex with
children `cs`; `sh` is the same recursion).

Vertices are identified with paths from the root (`List Nat` of child
indices, root = `[]`); `v ≤ w` is the prefix order `v <+: w`.

**Theorem (Hoffbeck–Moerdijk Prop. 4.1).** Shuffles of `S` and `T` correspond
bijectively to the subsets `A ⊆ V(S) × V(T)` that are down-closed in the `S`
coordinate and up-closed in the `T` coordinate (`Admissible S T A`).

Formalised here with a computable enumeration `shuffles S T` of lists of
pairs of paths, built by the root case split (root pair in / out):
* `length_shuffles`   : `(shuffles S T).length = sh S T`
* `shuffles_sound`    : every member of `shuffles S T` is `Admissible S T`
* `shuffles_complete` : every `Admissible S T A` is set-equal (`SetEq`, i.e.
                        same members) to some member of `shuffles S T`
* `shuffles_inj`      : two members of `shuffles S T` that are set-equal are
                        the same list
* `shuffles_nodup`    : `shuffles S T` has no duplicate entries
Together: `sh S T` is exactly the number of admissible subsets of
`V(S) × V(T)`.  Everything is proved; no `sorry`, no axioms beyond Lean's
standard three (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ShuffleLattice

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

/-! ## Sanity checks (evaluated) -/

/-- The linear tree with two vertices. -/
def L1 : Tree := node [node []]
/-- A root with two children. -/
def C2 : Tree := node [node [], node []]

#eval (shuffles (node []) (node [])).length          -- 2
#eval (shuffles L1 L1).length                        -- 6
#eval (shuffles (node [L1]) L1).length               -- 10
#eval (shuffles C2 C2).length                        -- 50 = sh C2 C2
#eval sh C2 C2
#eval (shuffles C2 L1).length                        -- Hoffbeck–Moerdijk Ex. 1.6: 14
#eval (shuffles C2 (node [L1, L1])).length           -- Annex example: 296
#eval shuffles L1 L1                                 -- the 6 shuffles as subsets of V(L1)×V(L1)

example : (shuffles L1 L1).length = 6 := by native_decide
example : (shuffles (node [L1]) L1).length = 10 := by native_decide
example : (shuffles C2 (node [L1, L1])).length = 296 := by native_decide

end Tree
end ShuffleLattice
