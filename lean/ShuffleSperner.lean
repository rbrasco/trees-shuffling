/-!
# The Sperner question for shuffle lattices (Lean 4 core, no Mathlib)

Self-contained. The definitions of trees, vertices as root paths, `Admissible`
and `SetEq` are **copied literally** from `ShuffleLattice.lean` (from
`inductive Tree` to `def SetEq`, unchanged; only the enclosing namespace
`ShuffleSperner` differs). Everything after the heading "New material" is new.

Orientation (as in `ShuffleLattice.lean`): an admissible `A ⊆ V(S) × V(T)` is
down-closed in `S` and up-closed in `T`; the paper's `B_R` is its complement,
so the lattice of the `A` ordered by inclusion is the dual of the paper's
shuffle lattice `J(V(S)^op × V(T))`. Antichains are the same up to taking
complements and levels are reversed, so the Sperner property is unaffected.

Generic part (proved for all vertex lists):
* `encode` sends `A` to its rows `s ↦ {t | (s,t) ∈ A}` as Boolean vectors;
  `encode_mem_cands`: the encoding of an admissible set lies in the finite,
  computable list `cands VS VT`; `encode_inj`; `length_eq_total`.
* `level_bound_of_check` : if the Boolean check `levelOK VS VT m` holds, every
  family of pairwise distinct admissible sets of a common size has `≤ m`
  members (every level of the lattice has at most `m` elements).
* `antichain_bound_of_chains` : if `chainsOK VS VT cs` holds (each entry of
  `cs` is a chain and every candidate lies in some entry), every antichain of
  admissible sets has at most `cs.length` elements (Dilworth certificate).

Instances (all finite checks by kernel `decide`; no `native_decide`):
* `not_sperner_C_Tstar` : `S = C`, `T = Tstar` (12 vertices: the 11-vertex
  tree of Jacobson–Kézdy–Seif plus a leaf at the root): an antichain of 22
  admissible sets, while every level has at most 21 elements.
* `not_sperner_L2_T10` : `S = L₂`, `T = T10` (10 vertices): an antichain of 35,
  every level at most 34.
* `not_sperner_L2_T10b` : `S = L₂`, `T = T10b` (10 vertices), whose rank
  polynomial is unimodal: an antichain of 80, every level at most 79.
* `sperner_L2_T6`, `sperner_L2_T6b` : the two non-unimodal pairs of
  Prop. `prop:nounimodal` are nevertheless Sperner: a level of 9 (resp. 8)
  pairwise incomparable admissible sets, and every antichain has at most 9
  (resp. 8) elements.
-/

namespace ShuffleSperner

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


/-! ## New material -/

/-! ### Decidability of admissibility -/

theorem admissibleF_iff {VS VT : List Vertex} {A : Shuffle} :
    AdmissibleF VS VT A ↔
      ((∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT) ∧
       (∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A) ∧
       (∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A)) :=
  ⟨fun h => ⟨h.sub, h.down, h.up⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

instance (VS VT : List Vertex) (A : Shuffle) : Decidable (AdmissibleF VS VT A) :=
  let _ : Decidable (∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT) := inferInstance
  let _ : Decidable (∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A) := inferInstance
  let _ : Decidable (∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A) := inferInstance
  decidable_of_iff _ admissibleF_iff.symm

/-- Incomparability of two sets of pairs (neither contained in the other). -/
def Incomp (A B : Shuffle) : Prop := ¬ (∀ p ∈ A, p ∈ B) ∧ ¬ (∀ p ∈ B, p ∈ A)

instance : DecidableRel Incomp := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-! ### Auxiliary list facts -/

/-- A duplicate-free list contained in another is not longer. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {L M : List α}, L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length
  | [], _, _, _ => by simp
  | a :: L, M, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ M := hs a (List.mem_cons_self ..)
    have hsub : ∀ x ∈ L, x ∈ M.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hn.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx))
    have := length_le_of_nodup_subset hn.2 hsub
    rw [List.length_erase_of_mem ha] at this
    have hpos : 0 < M.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem zip_map_self {α β : Type} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

theorem zip_map_map {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map fun a => (f a, g a)
  | [] => rfl
  | a :: l => by simp [zip_map_map f g l]

/-- All Boolean vectors of length `n`. -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun b => [false :: b, true :: b]

theorem mem_allBools : ∀ (b : List Bool), b ∈ allBools b.length
  | [] => by simp [allBools]
  | c :: b => by
    simp only [allBools, List.length_cons, List.mem_flatMap]
    refine ⟨b, mem_allBools b, ?_⟩
    cases c <;> simp

/-- Cartesian product of a list of lists. -/
def prodLists {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap fun x => (prodLists Ls).map (x :: ·)

theorem mem_prodLists_replicate {α : Type} (L : List α) :
    ∀ rs : List α, (∀ r ∈ rs, r ∈ L) → rs ∈ prodLists (List.replicate rs.length L)
  | [] => by simp [prodLists]
  | r :: rs => by
    intro h
    simp only [List.length_cons, List.replicate_succ, prodLists, List.mem_flatMap,
      List.mem_map]
    exact ⟨r, h r (List.mem_cons_self ..),
      rs, mem_prodLists_replicate L rs (fun x hx => h x (List.mem_cons_of_mem _ hx)), rfl⟩

/-! ### Row encoding of a set of pairs -/

/-- The row of `A` at `s`: which `t ∈ VT` have `(s, t) ∈ A`. -/
def row (VT : List Vertex) (A : Shuffle) (s : Vertex) : List Bool :=
  VT.map fun t => decide ((s, t) ∈ A)

/-- The encoding of `A` as one Boolean row per vertex of `S`. -/
def encode (VS VT : List Vertex) (A : Shuffle) : List (List Bool) :=
  VS.map (row VT A)

/-- The vertices selected by a Boolean vector. -/
def decRow : List Vertex → List Bool → List Vertex
  | t :: ts, c :: cs => if c = true then t :: decRow ts cs else decRow ts cs
  | _, _ => []

theorem mem_decRow_map (f : Vertex → Bool) (t : Vertex) :
    ∀ ts : List Vertex, t ∈ decRow ts (ts.map f) ↔ t ∈ ts ∧ f t = true
  | [] => by simp [decRow]
  | t' :: ts => by
    have ih := mem_decRow_map f t ts
    simp only [List.map_cons, decRow]
    by_cases h : f t' = true
    · simp only [h, ite_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · simp only [h, ite_false, Bool.false_eq_true, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

theorem decRow_sublist : ∀ (ts : List Vertex) (cs : List Bool), (decRow ts cs).Sublist ts
  | [], _ => by simp [decRow]
  | _ :: _, [] => by simp [decRow]
  | t :: ts, c :: cs => by
    simp only [decRow]
    split
    · exact (decRow_sublist ts cs).cons_cons t
    · exact (decRow_sublist ts cs).cons t

theorem length_decRow_map (f : Vertex → Bool) :
    ∀ ts : List Vertex, (decRow ts (ts.map f)).length = (ts.map f).count true
  | [] => by simp [decRow]
  | t :: ts => by
    have ih := length_decRow_map f ts
    simp only [List.map_cons, decRow, List.count_cons]
    cases f t <;> simp [ih]

/-- Decoding rows into a set of pairs. -/
def decode : List Vertex → List Vertex → List (List Bool) → Shuffle
  | s :: ss, VT, r :: rs => (decRow VT r).map (fun t => (s, t)) ++ decode ss VT rs
  | _, _, _ => []

theorem mem_decode_map (VT : List Vertex) (g : Vertex → List Bool) (p : Vertex × Vertex) :
    ∀ VS : List Vertex, p ∈ decode VS VT (VS.map g) ↔ p.1 ∈ VS ∧ p.2 ∈ decRow VT (g p.1)
  | [] => by simp [decode]
  | s :: ss => by
    have ih := mem_decode_map VT g p ss
    simp only [List.map_cons, decode, List.mem_append, List.mem_map, ih, List.mem_cons]
    obtain ⟨p1, p2⟩ := p
    constructor
    · rintro (⟨t, ht, he⟩ | ⟨h1, h2⟩)
      · cases he; exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · exact Or.inl ⟨p2, h2, rfl⟩
      · exact Or.inr ⟨h1, h2⟩

theorem nodup_decode_map (VT : List Vertex) (hT : VT.Nodup) (g : Vertex → List Bool) :
    ∀ VS : List Vertex, VS.Nodup → (decode VS VT (VS.map g)).Nodup
  | [] => by simp [decode]
  | s :: ss => by
    intro hS
    rw [List.nodup_cons] at hS
    simp only [List.map_cons, decode]
    rw [List.nodup_append]
    refine ⟨?_, nodup_decode_map VT hT g ss hS.2, ?_⟩
    · exact ((decRow_sublist VT (g s)).nodup hT).map (fun t => (s, t))
        (fun a b hab he => hab (Prod.mk.inj he).2)
    · intro a ha b hb hab
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      have := ((mem_decode_map VT g b ss).mp hb).1
      rw [← hab] at this
      exact hS.1 this

/-- Number of `true` entries. -/
def total (rs : List (List Bool)) : Nat := sumList (rs.map fun r => r.count true)

theorem length_decode_encode (VT : List Vertex) (A : Shuffle) :
    ∀ VS : List Vertex, (decode VS VT (encode VS VT A)).length = total (encode VS VT A)
  | [] => by simp [decode, encode, total, sumList]
  | s :: ss => by
    have ih := length_decode_encode VT A ss
    simp only [encode, List.map_cons, decode, List.length_append, List.length_map,
      total, sumList] at ih ⊢
    rw [ih, row, length_decRow_map]

theorem mem_decode_encode {VS VT : List Vertex} {A : Shuffle} (p : Vertex × Vertex) :
    p ∈ decode VS VT (encode VS VT A) ↔ p.1 ∈ VS ∧ p.2 ∈ VT ∧ p ∈ A := by
  unfold encode
  rw [mem_decode_map, row, mem_decRow_map]
  simp

theorem setEq_decode_encode {VS VT : List Vertex} {A : Shuffle}
    (hsub : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT) : SetEq A (decode VS VT (encode VS VT A)) := by
  intro p
  rw [mem_decode_encode]
  constructor
  · intro hp; exact ⟨(hsub p hp).1, (hsub p hp).2, hp⟩
  · intro h; exact h.2.2

theorem encode_inj {VS VT : List Vertex} {A B : Shuffle}
    (hA : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT) (hB : ∀ p ∈ B, p.1 ∈ VS ∧ p.2 ∈ VT)
    (h : encode VS VT A = encode VS VT B) : SetEq A B := by
  intro p
  rw [setEq_decode_encode hA p, setEq_decode_encode hB p, h]

theorem length_eq_total {VS VT : List Vertex} (hS : VS.Nodup) (hT : VT.Nodup) {A : Shuffle}
    (hsub : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT) (hn : A.Nodup) :
    A.length = total (encode VS VT A) := by
  have hp : A.Perm (decode VS VT (encode VS VT A)) :=
    (List.perm_ext_iff_of_nodup hn (nodup_decode_map VT hT _ VS hS)).mpr
      (setEq_decode_encode hsub)
  rw [hp.length_eq, length_decode_encode]

/-! ### The finite list of candidate encodings -/

def pref (a b : Vertex) : Bool := a.isPrefixOf b

theorem pref_iff {a b : Vertex} : pref a b = true ↔ a <+: b := List.isPrefixOf_iff_prefix

/-- A row is up-closed along prefixes of `VT`. -/
def upOK (VT : List Vertex) (r : List Bool) : Bool :=
  (VT.zip r).all fun x => (VT.zip r).all fun y => !(x.2 && pref x.1 y.1) || y.2

/-- Componentwise `≤` of rows. -/
def rowLe (r r' : List Bool) : Bool := (r.zip r').all fun x => !x.1 || x.2

/-- Rows shrink when the vertex of `S` grows. -/
def downOK (VS : List Vertex) (rs : List (List Bool)) : Bool :=
  (VS.zip rs).all fun x => (VS.zip rs).all fun y => !(pref y.1 x.1) || rowLe x.2 y.2

/-- The candidates: one up-closed row per vertex of `S`, rows shrinking upwards. -/
def cands (VS VT : List Vertex) : List (List (List Bool)) :=
  (prodLists (List.replicate VS.length ((allBools VT.length).filter (upOK VT)))).filter
    (downOK VS)

theorem upOK_row {VS VT : List Vertex} {A : Shuffle} (hA : AdmissibleF VS VT A) (s : Vertex) :
    upOK VT (row VT A s) = true := by
  unfold upOK row
  rw [zip_map_self]
  simp only [List.all_map, List.all_eq_true, Function.comp_def, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not]
  intro t _ t' ht'
  by_cases hm : (s, t) ∈ A
  · by_cases hp : pref t t' = true
    · exact Or.inr (hA.up (s, t) hm t' ht' (pref_iff.mp hp))
    · exact Or.inl (Or.inr (by simpa using hp))
  · exact Or.inl (Or.inl hm)

theorem downOK_encode {VS VT : List Vertex} {A : Shuffle} (hA : AdmissibleF VS VT A) :
    downOK VS (encode VS VT A) = true := by
  unfold downOK encode
  rw [zip_map_self]
  simp only [List.all_map, List.all_eq_true, Function.comp_def, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  intro s _ s' hs'
  by_cases hp : pref s' s = true
  · refine Or.inr ?_
    unfold rowLe row
    rw [zip_map_map]
    simp only [List.all_map, List.all_eq_true, Function.comp_def, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq]
    intro t _
    by_cases hm : (s, t) ∈ A
    · exact Or.inr (hA.down (s, t) hm s' hs' (pref_iff.mp hp))
    · exact Or.inl hm
  · exact Or.inl (by simpa using hp)

theorem encode_mem_cands {VS VT : List Vertex} {A : Shuffle} (hA : AdmissibleF VS VT A) :
    encode VS VT A ∈ cands VS VT := by
  unfold cands
  rw [List.mem_filter]
  refine ⟨?_, downOK_encode hA⟩
  have hl : (encode VS VT A).length = VS.length := by simp [encode]
  rw [← hl]
  apply mem_prodLists_replicate
  intro r hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_filter]
  refine ⟨?_, upOK_row hA s⟩
  have := mem_allBools (row VT A s)
  have hl' : (row VT A s).length = VT.length := by simp [row]
  rwa [hl'] at this

/-! ### Level bound from a finite check -/

/-- Every value of `total` on the candidates occurs at most `m` times. -/
def levelOK (VS VT : List Vertex) (m : Nat) : Bool :=
  ((cands VS VT).map total).all fun k => Nat.ble (((cands VS VT).map total).count k) m

theorem count_map_eq {α : Type} (f : α → Nat) (k : Nat) :
    ∀ l : List α, (l.map f).count k = (l.filter fun x => f x == k).length
  | [] => rfl
  | a :: l => by
    have ih := count_map_eq f k l
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    by_cases h : f a = k <;> simp [h]

/-- **Level bound.** If `levelOK VS VT m` holds, a family of pairwise distinct
admissible sets, all duplicate-free of the same length `k`, has at most `m`
members. -/
theorem level_bound_of_check {VS VT : List Vertex} (hS : VS.Nodup) (hT : VT.Nodup) {m : Nat}
    (h : levelOK VS VT m = true) (k : Nat) (L : List Shuffle)
    (hL : ∀ A ∈ L, AdmissibleF VS VT A ∧ A.Nodup ∧ A.length = k)
    (hd : L.Pairwise fun A B => ¬ SetEq A B) : L.length ≤ m := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons A₀ L' =>
    have hnd : ((A₀ :: L').map (encode VS VT)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hd
      intro A B hA hB hne he
      exact hne (encode_inj (hL A hA).1.sub (hL B hB).1.sub he)
    have htot : ∀ A ∈ A₀ :: L', total (encode VS VT A) = k := by
      intro A hA
      obtain ⟨hadm, hn, hk⟩ := hL A hA
      rw [← length_eq_total hS hT hadm.sub hn, hk]
    have hsub : ∀ b ∈ (A₀ :: L').map (encode VS VT),
        b ∈ (cands VS VT).filter fun x => total x == k := by
      intro b hb
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_filter]
      exact ⟨encode_mem_cands (hL A hA).1, by simp [htot A hA]⟩
    have h1 := length_le_of_nodup_subset hnd hsub
    rw [List.length_map, ← count_map_eq] at h1
    have hmem : k ∈ (cands VS VT).map total := by
      have h0 := htot A₀ (List.mem_cons_self ..)
      exact List.mem_map.mpr ⟨_, encode_mem_cands (hL A₀ (List.mem_cons_self ..)).1, h0⟩
    unfold levelOK at h
    rw [List.all_eq_true] at h
    have h2 := Nat.le_of_ble_eq_true (h k hmem)
    omega

/-! ### Antichain bound from a chain cover -/

def rowsLe (rs rs' : List (List Bool)) : Bool := (rs.zip rs').all fun x => rowLe x.1 x.2

/-- A list of encodings forming a chain (each entry `≤` all later ones). -/
def chainB : List (List (List Bool)) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => rowsLe x y) && chainB xs

theorem zip_self {α : Type} : ∀ l : List α, l.zip l = l.map fun a => (a, a)
  | [] => rfl
  | a :: l => by simp [zip_self l]

theorem rowLe_refl (r : List Bool) : rowLe r r = true := by
  simp only [rowLe, zip_self, List.all_map, List.all_eq_true, Function.comp_def]
  intro b _; cases b <;> rfl

theorem rowsLe_refl (rs : List (List Bool)) : rowsLe rs rs = true := by
  simp only [rowsLe, zip_self, List.all_map, List.all_eq_true, Function.comp_def]
  intro r _; exact rowLe_refl r

theorem chainB_comparable : ∀ (c : List (List (List Bool))), chainB c = true →
    ∀ x ∈ c, ∀ y ∈ c, rowsLe x y = true ∨ rowsLe y x = true
  | [], _ => by simp
  | z :: zs, h => by
    simp only [chainB, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx y hy
    rcases List.mem_cons.mp hx with hx1 | hx1 <;> rcases List.mem_cons.mp hy with hy1 | hy1
    · subst hx1 hy1; exact Or.inl (rowsLe_refl _)
    · subst hx1; exact Or.inl (h.1 y hy1)
    · subst hy1; exact Or.inr (h.1 x hx1)
    · exact chainB_comparable zs h.2 x hx1 y hy1

/-- If the encodings are componentwise `≤`, the sets are contained. -/
theorem subset_of_rowsLe {VS VT : List Vertex} {A B : Shuffle}
    (hA : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT)
    (h : rowsLe (encode VS VT A) (encode VS VT B) = true) : ∀ p ∈ A, p ∈ B := by
  intro p hp
  obtain ⟨hs, ht⟩ := hA p hp
  unfold rowsLe encode at h
  rw [zip_map_map] at h
  simp only [List.all_map, List.all_eq_true, Function.comp_def] at h
  have h1 := h p.1 hs
  unfold rowLe row at h1
  rw [zip_map_map] at h1
  simp only [List.all_map, List.all_eq_true, Function.comp_def, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq] at h1
  rcases h1 p.2 ht with h2 | h2
  · exact absurd hp h2
  · exact h2

/-- Index of the first chain containing `x`. -/
def findChain (x : List (List Bool)) : List (List (List (List Bool))) → Nat
  | [] => 0
  | c :: cs => if x ∈ c then 0 else findChain x cs + 1

theorem findChain_lt (x : List (List Bool)) :
    ∀ cs : List (List (List (List Bool))), (∃ c ∈ cs, x ∈ c) → findChain x cs < cs.length
  | [], h => by simp at h
  | c :: cs, h => by
    simp only [findChain, List.length_cons]
    split
    · omega
    · rename_i hx
      have : ∃ c' ∈ cs, x ∈ c' := by
        obtain ⟨c', hc', hxc⟩ := h
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact absurd hxc hx
        · exact ⟨c', hc', hxc⟩
      have := findChain_lt x cs this
      omega

theorem findChain_eq (x y : List (List Bool)) :
    ∀ cs : List (List (List (List Bool))), (∃ c ∈ cs, x ∈ c) → (∃ c ∈ cs, y ∈ c) →
      findChain x cs = findChain y cs → ∃ c ∈ cs, x ∈ c ∧ y ∈ c
  | [], h, _, _ => by simp at h
  | c :: cs, hx, hy, he => by
    have rest : ∀ z, (∃ c' ∈ c :: cs, z ∈ c') → z ∉ c → ∃ c' ∈ cs, z ∈ c' := by
      intro z ⟨c', hc', hzc⟩ hz
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact absurd hzc hz
      · exact ⟨c', hc', hzc⟩
    simp only [findChain] at he
    by_cases hxc : x ∈ c <;> by_cases hyc : y ∈ c <;> simp only [hxc, hyc, ite_true, ite_false] at he
    · exact ⟨c, List.mem_cons_self .., hxc, hyc⟩
    · omega
    · omega
    · obtain ⟨c', hc', h'⟩ :=
        findChain_eq x y cs (rest x hx hxc) (rest y hy hyc) (by omega)
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-- The chain-cover certificate: every entry is a chain, every candidate is covered. -/
def chainsOK (VS VT : List Vertex) (cs : List (List (List (List Bool)))) : Bool :=
  cs.all chainB && (cands VS VT).all fun x => cs.any fun c => decide (x ∈ c)

/-- **Antichain bound (Dilworth certificate).** If `chainsOK VS VT cs` holds, every
list of pairwise incomparable admissible sets has at most `cs.length` entries. -/
theorem antichain_bound_of_chains {VS VT : List Vertex} {cs : List (List (List (List Bool)))}
    (h : chainsOK VS VT cs = true) (L : List Shuffle)
    (hL : ∀ A ∈ L, AdmissibleF VS VT A) (hinc : L.Pairwise Incomp) : L.length ≤ cs.length := by
  unfold chainsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hch, hcov⟩ := h
  have cov : ∀ A ∈ L, ∃ c ∈ cs, encode VS VT A ∈ c :=
    fun A hA => hcov _ (encode_mem_cands (hL A hA))
  let f : Shuffle → Nat := fun A => findChain (encode VS VT A) cs
  have hnd : (L.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hinc
    intro A B hA hB hAB he
    obtain ⟨c, hc, hxa, hxb⟩ := findChain_eq _ _ cs (cov A hA) (cov B hB) he
    rcases chainB_comparable c (hch c hc) _ hxa _ hxb with h1 | h1
    · exact hAB.1 (subset_of_rowsLe (hL A hA).sub h1)
    · exact hAB.2 (subset_of_rowsLe (hL B hB).sub h1)
  have hsub : ∀ n ∈ L.map f, n ∈ List.range cs.length := by
    intro n hn
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (findChain_lt _ cs (cov A hA))
  have := length_le_of_nodup_subset hnd hsub
  rwa [List.length_map, List.length_range] at this

/-! ## Instances -/

def C : Tree := node []

theorem vertices_C : vertices C = [[]] := by
  simp [C, vertices, withIdx]

def L2 : Tree := node [node []]

theorem vertices_L2 : vertices L2 = [[], [0]] := by
  simp [L2, vertices, withIdx]

/-! ### `(C, Tstar)`: `Tstar` is the 11-vertex tree of Jacobson–Kézdy–Seif (two brooms `B_{3,2}`, `B_{2,3}` glued at the root) plus a leaf at the root -/
def Tstar : Tree := node [node [], node [node [node [], node [], node []]], node [node [node [node [], node []]]]]
theorem vertices_Tstar : vertices Tstar = [[], [0], [1], [1,0], [1,0,0], [1,0,1], [1,0,2], [2], [2,0], [2,0,0], [2,0,0,0], [2,0,0,1]] := by
  simp [Tstar, vertices, withIdx]
-- lattice size 141, levels (paper orientation) [1, 1, 3, 5, 9, 16, 21, 21, 21, 21, 15, 6, 1], width 22
def antichain_C_Tstar : List Shuffle := [
  [([], [0]), ([], [1,0,0]), ([], [1,0,1]), ([], [1,0,2])],
  [([], [0]), ([], [1,0,0]), ([], [1,0,1]), ([], [2,0,0,0])],
  [([], [0]), ([], [1,0,0]), ([], [1,0,1]), ([], [2,0,0,1])],
  [([], [0]), ([], [1,0,0]), ([], [1,0,2]), ([], [2,0,0,0])],
  [([], [0]), ([], [1,0,0]), ([], [1,0,2]), ([], [2,0,0,1])],
  [([], [0]), ([], [1,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [0]), ([], [1,0,1]), ([], [1,0,2]), ([], [2,0,0,0])],
  [([], [0]), ([], [1,0,1]), ([], [1,0,2]), ([], [2,0,0,1])],
  [([], [0]), ([], [1,0,1]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [0]), ([], [1,0,2]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1]), ([], [1,0]), ([], [1,0,0]), ([], [1,0,1]), ([], [1,0,2])],
  [([], [2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0]), ([], [1,0,0]), ([], [1,0,1]), ([], [1,0,2]), ([], [2,0,0,0])],
  [([], [1,0]), ([], [1,0,0]), ([], [1,0,1]), ([], [1,0,2]), ([], [2,0,0,1])],
  [([], [1,0,0]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0,1]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0,2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0,0]), ([], [1,0,1]), ([], [1,0,2]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0,0]), ([], [1,0,1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0,0]), ([], [1,0,2]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])],
  [([], [1,0,1]), ([], [1,0,2]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1])]]

set_option maxRecDepth 100000 in
theorem antichain_C_Tstar_ok : antichain_C_Tstar.length = 22 ∧
    (∀ A ∈ antichain_C_Tstar, Admissible C Tstar A) ∧ antichain_C_Tstar.Pairwise Incomp := by
  unfold Admissible; rw [vertices_C, vertices_Tstar]; decide +kernel

set_option maxRecDepth 100000 in
theorem levelOK_C_Tstar : levelOK [[]] [[], [0], [1], [1,0], [1,0,0], [1,0,1], [1,0,2], [2], [2,0], [2,0,0], [2,0,0,0], [2,0,0,1]] 21 = true := by decide +kernel

/-- **Not Sperner.** An antichain of 22 admissible sets, while every level has at most
21 elements. -/
theorem not_sperner_C_Tstar :
    (∃ L : List Shuffle, L.length = 22 ∧ (∀ A ∈ L, Admissible C Tstar A) ∧
        L.Pairwise Incomp) ∧
    (∀ (k : Nat) (L : List Shuffle),
        (∀ A ∈ L, Admissible C Tstar A ∧ A.Nodup ∧ A.length = k) →
        L.Pairwise (fun A B => ¬ SetEq A B) → L.length ≤ 21) := by
  refine ⟨⟨antichain_C_Tstar, antichain_C_Tstar_ok⟩, ?_⟩
  intro k L hL hd
  have hS : (vertices C).Nodup := by rw [vertices_C]; decide
  have hT : (vertices Tstar).Nodup := by rw [vertices_Tstar]; decide
  have h := levelOK_C_Tstar
  rw [← vertices_C, ← vertices_Tstar] at h
  exact level_bound_of_check hS hT h k L hL hd

/-! ### `(L₂, T10)`: the root of `T10` has a leaf and a path of four vertices, the last one with two leaves and a child with one child -/
def T10 : Tree := node [node [], node [node [node [node [node [], node [], node [node []]]]]]]
theorem vertices_T10 : vertices T10 = [[], [0], [1], [1,0], [1,0,0], [1,0,0,0], [1,0,0,0,0], [1,0,0,0,1], [1,0,0,0,2], [1,0,0,0,2,0]] := by
  simp [T10, vertices, withIdx]
-- lattice size 369, levels (paper orientation) [1, 1, 3, 4, 6, 7, 11, 17, 24, 29, 33, 34, 34, 33, 34, 33, 29, 20, 11, 4, 1], width 35
def antichain_L2_T10 : List Shuffle := [
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([0], [0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,1])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,0])],
  [([], [0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,1])],
  [([], [0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,1])],
  [([], [0]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,1])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,1])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,2,0])],
  [([], [0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0])],
  [([], [1]), ([], [1,0]), ([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0])],
  [([], [1,0]), ([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0])],
  [([], [1,0]), ([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,1])],
  [([], [1,0]), ([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,1])],
  [([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,0]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,1]), ([0], [1,0,0,0,2,0])],
  [([], [1,0,0]), ([], [1,0,0,0]), ([], [1,0,0,0,0]), ([], [1,0,0,0,1]), ([], [1,0,0,0,2]), ([], [1,0,0,0,2,0]), ([0], [1,0,0,0,2]), ([0], [1,0,0,0,2,0])]]

set_option maxRecDepth 100000 in
theorem antichain_L2_T10_ok : antichain_L2_T10.length = 35 ∧
    (∀ A ∈ antichain_L2_T10, Admissible L2 T10 A) ∧ antichain_L2_T10.Pairwise Incomp := by
  unfold Admissible; rw [vertices_L2, vertices_T10]; decide +kernel

set_option maxRecDepth 100000 in
theorem levelOK_L2_T10 : levelOK [[], [0]] [[], [0], [1], [1,0], [1,0,0], [1,0,0,0], [1,0,0,0,0], [1,0,0,0,1], [1,0,0,0,2], [1,0,0,0,2,0]] 34 = true := by decide +kernel

/-- **Not Sperner.** An antichain of 35 admissible sets, while every level has at most
34 elements. -/
theorem not_sperner_L2_T10 :
    (∃ L : List Shuffle, L.length = 35 ∧ (∀ A ∈ L, Admissible L2 T10 A) ∧
        L.Pairwise Incomp) ∧
    (∀ (k : Nat) (L : List Shuffle),
        (∀ A ∈ L, Admissible L2 T10 A ∧ A.Nodup ∧ A.length = k) →
        L.Pairwise (fun A B => ¬ SetEq A B) → L.length ≤ 34) := by
  refine ⟨⟨antichain_L2_T10, antichain_L2_T10_ok⟩, ?_⟩
  intro k L hL hd
  have hS : (vertices L2).Nodup := by rw [vertices_L2]; decide
  have hT : (vertices T10).Nodup := by rw [vertices_T10]; decide
  have h := levelOK_L2_T10
  rw [← vertices_L2, ← vertices_T10] at h
  exact level_bound_of_check hS hT h k L hL hd

/-! ### `(L₂, T6)`: the first non-unimodal pair of `prop:nounimodal` -/
def T6 : Tree := node [node [node [], node [node [], node []]]]
theorem vertices_T6 : vertices T6 = [[], [0], [0,0], [0,1], [0,1,0], [0,1,1]] := by
  simp [T6, vertices, withIdx]
-- lattice size 65, levels (paper orientation) [1, 1, 2, 3, 6, 8, 9, 8, 9, 8, 6, 3, 1], width 9
def level_L2_T6 : List Shuffle := [
  [([], []), ([], [0]), ([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1])],
  [([], [0]), ([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,0])],
  [([], [0,0]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,0]), ([0], [0,1,0]), ([0], [0,1,1])],
  [([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,0]), ([0], [0,1,0])],
  [([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,0]), ([0], [0,1,1])],
  [([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,1]), ([0], [0,1,0]), ([0], [0,1,1])],
  [([], [0]), ([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,1,0])],
  [([], [0]), ([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,1,1])],
  [([], [0,0]), ([], [0,1]), ([], [0,1,0]), ([], [0,1,1]), ([0], [0,1,0]), ([0], [0,1,1])]]
def chains_L2_T6 : List (List (List (List Bool))) := [
  [[[false, false, false, false, false, false], [false, false, false, false, false, false]], [[false, false, false, false, false, true], [false, false, false, false, false, false]], [[false, false, false, false, false, true], [false, false, false, false, false, true]], [[false, false, false, false, true, true], [false, false, false, false, false, true]], [[false, false, false, false, true, true], [false, false, false, false, true, true]], [[false, false, false, true, true, true], [false, false, false, false, true, true]], [[false, false, false, true, true, true], [false, false, false, true, true, true]], [[false, false, true, true, true, true], [false, false, false, true, true, true]], [[false, false, true, true, true, true], [false, false, true, true, true, true]], [[false, true, true, true, true, true], [false, false, true, true, true, true]], [[false, true, true, true, true, true], [false, true, true, true, true, true]], [[true, true, true, true, true, true], [false, true, true, true, true, true]], [[true, true, true, true, true, true], [true, true, true, true, true, true]]],
  [[[false, false, true, false, true, false], [false, false, false, false, false, false]], [[false, false, true, false, true, false], [false, false, false, false, true, false]], [[false, false, true, false, true, true], [false, false, false, false, true, false]], [[false, false, true, true, true, true], [false, false, false, false, true, true]], [[false, true, true, true, true, true], [false, false, false, false, true, true]], [[false, true, true, true, true, true], [false, false, false, true, true, true]], [[true, true, true, true, true, true], [false, false, false, true, true, true]], [[true, true, true, true, true, true], [false, false, true, true, true, true]]],
  [[[false, false, true, false, true, true], [false, false, false, false, false, false]], [[false, false, true, false, true, true], [false, false, false, false, false, true]], [[false, false, true, false, true, true], [false, false, false, false, true, true]], [[false, false, true, false, true, true], [false, false, true, false, true, true]], [[false, false, true, true, true, true], [false, false, true, false, true, true]], [[false, true, true, true, true, true], [false, false, true, false, true, true]], [[true, true, true, true, true, true], [false, false, true, false, true, true]]],
  [[[false, false, true, false, true, false], [false, false, true, false, false, false]], [[false, false, true, false, true, false], [false, false, true, false, true, false]], [[false, false, true, false, true, true], [false, false, true, false, true, false]], [[false, false, true, true, true, true], [false, false, true, false, true, false]], [[false, true, true, true, true, true], [false, false, true, false, true, false]], [[true, true, true, true, true, true], [false, false, true, false, true, false]]],
  [[[false, false, true, false, false, true], [false, false, false, false, false, false]], [[false, false, true, false, false, true], [false, false, false, false, false, true]], [[false, false, true, false, false, true], [false, false, true, false, false, true]], [[false, false, true, false, true, true], [false, false, true, false, false, true]], [[false, false, true, true, true, true], [false, false, true, false, false, true]], [[false, true, true, true, true, true], [false, false, true, false, false, true]], [[true, true, true, true, true, true], [false, false, true, false, false, true]]],
  [[[false, false, true, false, false, false], [false, false, false, false, false, false]], [[false, false, true, false, false, false], [false, false, true, false, false, false]], [[false, false, true, false, false, true], [false, false, true, false, false, false]], [[false, false, true, false, true, true], [false, false, true, false, false, false]], [[false, false, true, true, true, true], [false, false, true, false, false, false]], [[false, true, true, true, true, true], [false, false, true, false, false, false]], [[true, true, true, true, true, true], [false, false, true, false, false, false]]],
  [[[false, false, false, false, true, true], [false, false, false, false, false, false]], [[false, false, false, true, true, true], [false, false, false, false, false, false]], [[false, false, false, true, true, true], [false, false, false, false, false, true]], [[false, false, true, true, true, true], [false, false, false, false, false, true]], [[false, true, true, true, true, true], [false, false, false, false, false, true]], [[true, true, true, true, true, true], [false, false, false, false, false, true]], [[true, true, true, true, true, true], [false, false, false, false, true, true]]],
  [[[false, false, false, false, true, false], [false, false, false, false, false, false]], [[false, false, false, false, true, false], [false, false, false, false, true, false]], [[false, false, false, false, true, true], [false, false, false, false, true, false]], [[false, false, false, true, true, true], [false, false, false, false, true, false]], [[false, false, true, true, true, true], [false, false, false, false, true, false]], [[false, true, true, true, true, true], [false, false, false, false, true, false]], [[true, true, true, true, true, true], [false, false, false, false, true, false]]],
  [[[false, false, true, true, true, true], [false, false, false, false, false, false]], [[false, true, true, true, true, true], [false, false, false, false, false, false]], [[true, true, true, true, true, true], [false, false, false, false, false, false]]]]

set_option maxRecDepth 100000 in
theorem level_L2_T6_ok : level_L2_T6.length = 9 ∧
    (∀ A ∈ level_L2_T6, Admissible L2 T6 A ∧ A.Nodup ∧ A.length = 6) ∧
    level_L2_T6.Pairwise Incomp := by
  unfold Admissible; rw [vertices_L2, vertices_T6]; decide +kernel

set_option maxRecDepth 100000 in
theorem chains_L2_T6_ok : chainsOK [[], [0]] [[], [0], [0,0], [0,1], [0,1,0], [0,1,1]] chains_L2_T6 = true ∧
    chains_L2_T6.length = 9 := by decide +kernel

/-- **Sperner.** A level with 9 pairwise incomparable admissible sets, and no antichain
has more than 9 elements. -/
theorem sperner_L2_T6 :
    (∃ L : List Shuffle, L.length = 9 ∧
        (∀ A ∈ L, Admissible L2 T6 A ∧ A.Nodup ∧ A.length = 6) ∧ L.Pairwise Incomp) ∧
    (∀ L : List Shuffle, (∀ A ∈ L, Admissible L2 T6 A) → L.Pairwise Incomp →
        L.length ≤ 9) := by
  refine ⟨⟨level_L2_T6, level_L2_T6_ok⟩, ?_⟩
  intro L hL hinc
  have h := chains_L2_T6_ok.1
  rw [← vertices_L2, ← vertices_T6] at h
  have := antichain_bound_of_chains h L hL hinc
  rwa [chains_L2_T6_ok.2] at this

/-! ### `(L₂, T6b)` (`T'` in the paper): the second non-unimodal pair of `prop:nounimodal` -/
def T6b : Tree := node [node [node [node []], node [node []]]]
theorem vertices_T6b : vertices T6b = [[], [0], [0,0], [0,0,0], [0,1], [0,1,0]] := by
  simp [T6b, vertices, withIdx]
-- lattice size 57, levels (paper orientation) [1, 1, 2, 3, 6, 7, 8, 7, 8, 6, 5, 2, 1], width 8
def level_L2_T6b : List Shuffle := [
  [([], []), ([], [0]), ([], [0,0]), ([], [0,0,0]), ([], [0,1]), ([], [0,1,0])],
  [([], [0,0]), ([], [0,0,0]), ([], [0,1,0]), ([0], [0,0]), ([0], [0,0,0]), ([0], [0,1,0])],
  [([], [0,0]), ([], [0,0,0]), ([], [0,1]), ([], [0,1,0]), ([0], [0,0]), ([0], [0,0,0])],
  [([], [0,0,0]), ([], [0,1]), ([], [0,1,0]), ([0], [0,0,0]), ([0], [0,1]), ([0], [0,1,0])],
  [([], [0,0]), ([], [0,0,0]), ([], [0,1]), ([], [0,1,0]), ([0], [0,1]), ([0], [0,1,0])],
  [([], [0]), ([], [0,0]), ([], [0,0,0]), ([], [0,1]), ([], [0,1,0]), ([0], [0,0,0])],
  [([], [0]), ([], [0,0]), ([], [0,0,0]), ([], [0,1]), ([], [0,1,0]), ([0], [0,1,0])],
  [([], [0,0]), ([], [0,0,0]), ([], [0,1]), ([], [0,1,0]), ([0], [0,0,0]), ([0], [0,1,0])]]
def chains_L2_T6b : List (List (List (List Bool))) := [
  [[[false, false, false, true, false, true], [false, false, false, false, false, false]], [[false, false, false, true, false, true], [false, false, false, false, false, true]], [[false, false, false, true, false, true], [false, false, false, true, false, true]], [[false, false, false, true, true, true], [false, false, false, true, false, true]], [[false, false, false, true, true, true], [false, false, false, true, true, true]], [[false, false, true, true, true, true], [false, false, false, true, true, true]], [[false, false, true, true, true, true], [false, false, true, true, true, true]], [[false, true, true, true, true, true], [false, false, true, true, true, true]], [[false, true, true, true, true, true], [false, true, true, true, true, true]], [[true, true, true, true, true, true], [false, true, true, true, true, true]], [[true, true, true, true, true, true], [true, true, true, true, true, true]]],
  [[[false, false, false, false, false, false], [false, false, false, false, false, false]], [[false, false, false, false, false, true], [false, false, false, false, false, false]], [[false, false, false, false, false, true], [false, false, false, false, false, true]], [[false, false, false, false, true, true], [false, false, false, false, false, true]], [[false, false, false, false, true, true], [false, false, false, false, true, true]], [[false, false, false, true, true, true], [false, false, false, false, true, true]], [[false, false, true, true, true, true], [false, false, false, false, true, true]], [[false, true, true, true, true, true], [false, false, false, false, true, true]], [[false, true, true, true, true, true], [false, false, false, true, true, true]], [[true, true, true, true, true, true], [false, false, false, true, true, true]], [[true, true, true, true, true, true], [false, false, true, true, true, true]]],
  [[[false, false, true, true, false, false], [false, false, false, false, false, false]], [[false, false, true, true, false, false], [false, false, false, true, false, false]], [[false, false, true, true, false, false], [false, false, true, true, false, false]], [[false, false, true, true, false, true], [false, false, true, true, false, false]], [[false, false, true, true, false, true], [false, false, true, true, false, true]], [[false, false, true, true, true, true], [false, false, true, true, false, true]], [[false, true, true, true, true, true], [false, false, true, true, false, true]], [[true, true, true, true, true, true], [false, false, true, true, false, true]]],
  [[[false, false, true, true, false, true], [false, false, false, true, false, false]], [[false, false, true, true, true, true], [false, false, true, true, false, false]], [[false, true, true, true, true, true], [false, false, true, true, false, false]], [[true, true, true, true, true, true], [false, false, true, true, false, false]]],
  [[[false, false, false, false, true, true], [false, false, false, false, false, false]], [[false, false, false, true, true, true], [false, false, false, false, false, false]], [[false, false, false, true, true, true], [false, false, false, false, false, true]], [[false, false, true, true, true, true], [false, false, false, false, false, true]], [[false, true, true, true, true, true], [false, false, false, false, false, true]], [[true, true, true, true, true, true], [false, false, false, false, false, true]], [[true, true, true, true, true, true], [false, false, false, false, true, true]]],
  [[[false, false, true, true, false, true], [false, false, false, false, false, false]], [[false, false, true, true, false, true], [false, false, false, false, false, true]], [[false, false, true, true, false, true], [false, false, false, true, false, true]], [[false, false, true, true, true, true], [false, false, false, true, false, true]], [[false, true, true, true, true, true], [false, false, false, true, false, true]], [[true, true, true, true, true, true], [false, false, false, true, false, true]]],
  [[[false, false, false, true, false, false], [false, false, false, false, false, false]], [[false, false, false, true, false, false], [false, false, false, true, false, false]], [[false, false, false, true, false, true], [false, false, false, true, false, false]], [[false, false, false, true, true, true], [false, false, false, true, false, false]], [[false, false, true, true, true, true], [false, false, false, true, false, false]], [[false, true, true, true, true, true], [false, false, false, true, false, false]], [[true, true, true, true, true, true], [false, false, false, true, false, false]]],
  [[[false, false, true, true, true, true], [false, false, false, false, false, false]], [[false, true, true, true, true, true], [false, false, false, false, false, false]], [[true, true, true, true, true, true], [false, false, false, false, false, false]]]]

set_option maxRecDepth 100000 in
theorem level_L2_T6b_ok : level_L2_T6b.length = 8 ∧
    (∀ A ∈ level_L2_T6b, Admissible L2 T6b A ∧ A.Nodup ∧ A.length = 6) ∧
    level_L2_T6b.Pairwise Incomp := by
  unfold Admissible; rw [vertices_L2, vertices_T6b]; decide +kernel

set_option maxRecDepth 100000 in
theorem chains_L2_T6b_ok : chainsOK [[], [0]] [[], [0], [0,0], [0,0,0], [0,1], [0,1,0]] chains_L2_T6b = true ∧
    chains_L2_T6b.length = 8 := by decide +kernel

/-- **Sperner.** A level with 8 pairwise incomparable admissible sets, and no antichain
has more than 8 elements. -/
theorem sperner_L2_T6b :
    (∃ L : List Shuffle, L.length = 8 ∧
        (∀ A ∈ L, Admissible L2 T6b A ∧ A.Nodup ∧ A.length = 6) ∧ L.Pairwise Incomp) ∧
    (∀ L : List Shuffle, (∀ A ∈ L, Admissible L2 T6b A) → L.Pairwise Incomp →
        L.length ≤ 8) := by
  refine ⟨⟨level_L2_T6b, level_L2_T6b_ok⟩, ?_⟩
  intro L hL hinc
  have h := chains_L2_T6b_ok.1
  rw [← vertices_L2, ← vertices_T6b] at h
  have := antichain_bound_of_chains h L hL hinc
  rwa [chains_L2_T6b_ok.2] at this

/-! ### `(L₂, T10b)` (`T'₁₀` in the paper): not Sperner although `F` is unimodal -/
def T10b : Tree := node [node [], node [], node [node [node [node [], node [node [], node []]]]]]
theorem vertices_T10b : vertices T10b = [[], [0], [1], [2], [2,0], [2,0,0], [2,0,0,0], [2,0,0,1], [2,0,0,1,0], [2,0,0,1,1]] := by
  simp [T10b, vertices, withIdx]
-- lattice size 755, levels (paper orientation) [1, 1, 4, 7, 11, 16, 25, 36, 49, 60, 71, 77, 79, 77, 74, 65, 50, 31, 15, 5, 1], width 80
def antichain_L2_T10b : List Shuffle := [
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([0], [0]), ([0], [1]), ([0], [2,0,0,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [1]), ([0], [2,0,0,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([0], [0]), ([0], [1]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [1]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [1])],
  [([], [0]), ([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([0], [0]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0])],
  [([], [0]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,0])],
  [([], [0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0])],
  [([], [0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([0], [1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1])],
  [([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,0])],
  [([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1])],
  [([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,0])],
  [([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0])],
  [([], [0]), ([], [1]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1])],
  [([], [0]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0])],
  [([], [0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0])],
  [([], [0]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,1])],
  [([], [0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1])],
  [([], [1]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0])],
  [([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0])],
  [([], [1]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,1])],
  [([], [1]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0])],
  [([], [2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0])],
  [([], [2]), ([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,1])],
  [([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0])],
  [([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,1])],
  [([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,0]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])],
  [([], [2,0]), ([], [2,0,0]), ([], [2,0,0,0]), ([], [2,0,0,1]), ([], [2,0,0,1,0]), ([], [2,0,0,1,1]), ([0], [2,0,0,1,0]), ([0], [2,0,0,1,1])]]

set_option maxRecDepth 100000 in
theorem antichain_L2_T10b_ok : antichain_L2_T10b.length = 80 ∧
    (∀ A ∈ antichain_L2_T10b, Admissible L2 T10b A) ∧ antichain_L2_T10b.Pairwise Incomp := by
  unfold Admissible; rw [vertices_L2, vertices_T10b]; decide +kernel

set_option maxRecDepth 100000 in
theorem levelOK_L2_T10b : levelOK [[], [0]] [[], [0], [1], [2], [2,0], [2,0,0], [2,0,0,0], [2,0,0,1], [2,0,0,1,0], [2,0,0,1,1]] 79 = true := by decide +kernel

/-- **Not Sperner.** An antichain of 80 admissible sets, while every level has at most
79 elements. -/
theorem not_sperner_L2_T10b :
    (∃ L : List Shuffle, L.length = 80 ∧ (∀ A ∈ L, Admissible L2 T10b A) ∧
        L.Pairwise Incomp) ∧
    (∀ (k : Nat) (L : List Shuffle),
        (∀ A ∈ L, Admissible L2 T10b A ∧ A.Nodup ∧ A.length = k) →
        L.Pairwise (fun A B => ¬ SetEq A B) → L.length ≤ 79) := by
  refine ⟨⟨antichain_L2_T10b, antichain_L2_T10b_ok⟩, ?_⟩
  intro k L hL hd
  have hS : (vertices L2).Nodup := by rw [vertices_L2]; decide
  have hT : (vertices T10b).Nodup := by rw [vertices_T10b]; decide
  have h := levelOK_L2_T10b
  rw [← vertices_L2, ← vertices_T10b] at h
  exact level_bound_of_check hS hT h k L hL hd

end Tree
end ShuffleSperner
