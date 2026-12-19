/-!
# Shuffle counts of special families of trees (Lean 4 core, no Mathlib)

Self-contained companion to `ShuffleCount.lean`, `ShuffleTheorems.lean` and
`ShuffleLattice.lean` (same conventions: a tree is its vertex poset, `node cs`
a vertex with children `cs`, bare leaf edges omitted; `sh` is the same
recursion, copied verbatim).

Families: `L n` linear tree with `n+1` vertices, `St m` star with `m`
vertices above the root, `B p` complete binary tree with `2^(p+1) - 1`
vertices.

Proved here:
* `sh_B_B`      β(p+1,q+1) = β(p,q+1)² + β(p+1,q)²  (complete binary trees),
* `sh_C`        sh(S, C) = d(S), the number of ideals (root-containing
                subtrees plus ∅) of V(S),
* `sh_L_St`     sh(L_n, St_m) = Σ_{i=1}^{n+2} i^m,
* `sh_S_St`     sh(S, St_m) = Σ_{A ∈ J(V(S))} |↑A|^m, with `upCounts S` the
                list of the numbers |↑A| of ideals containing `A`,
* `length_upCounts`  `upCounts S` has one entry per ideal (`d S` entries),
* the covering structure of the shuffle lattice (`exists_cover_step`,
  `covers_iff`): covers add exactly one cell of `V(S) × V(T)`, so maximal
  chains ⊥ → ⊤ correspond to orderings of the cells all of whose prefixes are
  admissible, i.e. linear extensions of `V(S) × V(T)^op`: `linExt_maxChain`
  (linear extension ⇒ its prefix chain is a maximal chain), `maxChain_linExt`
  (maximal chain ⇒ the cells added along it form a linear extension whose
  prefix chain is the given chain, as sets), `exists_linExt`,
  `linExtCount_pos` (the computable count of linear extensions is ≥ 1).

Not proved: that the computable `maxChainCount` (chains of the enumeration
`shuffles S T`) equals `linExtCount` in general; it is checked by evaluation
and `native_decide` on examples. Nothing is admitted; the axioms used are only
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace ShuffleFamilies

inductive Tree where
  | node : List Tree → Tree
deriving Repr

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

theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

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

/-! ## Generic list lemmas -/

theorem prodList_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : prodList (l.map f) = prodList (l.map g) := by
  rw [List.map_congr_left h]

theorem sumList_map_mul_left (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_left f k xs, Nat.mul_add]

theorem prodList_replicate (m x : Nat) : prodList (List.replicate m x) = x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, prodList, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## The families -/

/-- The corolla / single vertex. -/
def C : Tree := node []

/-- The linear tree with `n+1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

/-- The star: a root with `m` vertices above it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

/-- The complete binary tree of depth `p`: `2^(p+1) - 1` vertices. -/
def B : Nat → Tree
  | 0 => node []
  | p + 1 => node [B p, B p]

/-- β(p, q) = sh(B_p, B_q). -/
def beta (p q : Nat) : Nat := sh (B p) (B q)

/-! ## A. Complete binary trees -/

/-- **β(p+1, q+1) = β(p, q+1)² + β(p+1, q)².** -/
theorem sh_B_B (p q : Nat) :
    sh (B (p + 1)) (B (q + 1)) = sh (B p) (B (q + 1)) ^ 2 + sh (B (p + 1)) (B q) ^ 2 := by
  have hp : B (p + 1) = node [B p, B p] := rfl
  have hq : B (q + 1) = node [B q, B q] := rfl
  rw [hp, hq, sh.eq_1]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [← hp, ← hq, Nat.pow_two, Nat.pow_two]

theorem beta_succ_succ (p q : Nat) :
    beta (p + 1) (q + 1) = beta p (q + 1) ^ 2 + beta (p + 1) q ^ 2 :=
  sh_B_B p q

/-! ## The number of ideals `d S` and `sh(S, C)` -/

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

/-- **sh(C, S) = d(S).** -/
theorem sh_C' : ∀ S : Tree, sh (node []) S = d S
  | node cs => by
    rw [sh.eq_1, d]
    simp only [List.map_nil, prodList]
    congr 1
    exact prodList_map_congr fun s hs => sh_C' s
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›)
  all_goals omega

theorem d_C : d (node []) = 2 := by rw [d]; rfl

theorem d_L (n : Nat) : d (L n) = n + 2 := by
  induction n with
  | zero => exact d_C
  | succ n ih =>
    show d (node [L n]) = n + 3
    rw [d]; simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, ih]; omega

theorem sh_L_C (n : Nat) : sh (L n) (node []) = n + 2 := by rw [sh_C, d_L]

theorem sh_St_C (m : Nat) : sh (St m) (node []) = 1 + 2 ^ m := by
  rw [sh_C, St, d, List.map_replicate, prodList_replicate, d_C]

/-! ## A. Linear tree against a star: power sums -/

/-- **sh(L_n, St_m) = Σ_{i=1}^{n+2} i^m** (as `Σ_{i<n+2} (i+1)^m`). -/
theorem sh_L_St (m : Nat) :
    ∀ n, sh (L n) (St m) = sumList ((List.range (n + 2)).map fun i => (i + 1) ^ m)
  | 0 => by
    show sh (node []) (node (List.replicate m (node []))) = _
    rw [sh.eq_1]
    simp only [List.map_nil, prodList, List.map_replicate, prodList_replicate, sh_C, d_C]
    simp [List.range_succ, sumList]
  | n + 1 => by
    show sh (node [L n]) (node (List.replicate m (node []))) = _
    rw [sh.eq_1]
    simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, List.map_replicate,
      prodList_replicate]
    rw [show node [L n] = L (n + 1) from rfl, sh_C, d_L,
        show node (List.replicate m (node [])) = St m from rfl, sh_L_St m n]
    have : List.range (n + 1 + 2) = List.range (n + 2) ++ [n + 2] := List.range_succ
    rw [this, List.map_append, sumList_append]
    simp [sumList]

/-- The same, written with `List.range' 1 (n+2) = [1, …, n+2]`. -/
theorem sh_L_St' (m n : Nat) :
    sh (L n) (St m) = sumList ((List.range' 1 (n + 2)).map fun i => i ^ m) := by
  rw [sh_L_St, List.range'_eq_map_range, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp [Nat.add_comm]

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

/-! ### Sanity checks (evaluated) -/

#eval sh (L 1) (St 2)          -- 14 = 1 + 4 + 9
#eval sh (L 2) (St 3)          -- 100 = 1 + 8 + 27 + 64
#eval sh (B 1) (B 1)           -- 50
#eval beta 1 1                 -- 50
#eval beta 2 1                 -- 50^2 + β(2,0)^2 ; β(2,0) = d(B 2) = 1 + 5^2 = 26 → 2500 + 676 = 3176
#eval upCounts (node [node [], node []])   -- [5, 1, 2, 2, 4]
#eval sh (B 1) (St 2)          -- 50 = 25 + 1 + 4 + 4 + 16
#eval sh (B 2) (St 3)
#eval sumList ((upCounts (B 2)).map (· ^ 3))
#eval sh (L 3) (St 4)          -- 1 + 16 + 81 + 256 + 625 = 979

example : sh (L 1) (St 2) = 14 := by native_decide
example : sh (L 2) (St 3) = 100 := by native_decide
example : sh (B 1) (B 1) = 50 := by native_decide
example : sh (B 1) (St 2) = 50 := by native_decide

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

/-! ### Vertices, admissibility and `shuffles` (from `ShuffleLattice.lean`) -/

abbrev Vertex := List Nat

def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)

abbrev Shuffle := List (Vertex × Vertex)

structure AdmissibleF (VS VT : List Vertex) (A : Shuffle) : Prop where
  sub  : ∀ p ∈ A, p.1 ∈ VS ∧ p.2 ∈ VT
  down : ∀ p ∈ A, ∀ s' ∈ VS, s' <+: p.1 → (s', p.2) ∈ A
  up   : ∀ p ∈ A, ∀ t' ∈ VT, p.2 <+: t' → (p.1, t') ∈ A

def Admissible (S T : Tree) (A : Shuffle) : Prop :=
  AdmissibleF (vertices S) (vertices T) A

def SetEq (A B : Shuffle) : Prop := ∀ p, p ∈ A ↔ p ∈ B

def column (VT : List Vertex) : Shuffle := VT.map fun t => ([], t)
def tagS (i : Nat) (A : Shuffle) : Shuffle := A.map fun p => (i :: p.1, p.2)
def tagT (j : Nat) (A : Shuffle) : Shuffle := A.map fun p => (p.1, j :: p.2)

def product : List Shuffle → List Shuffle → List Shuffle
  | [], _ => []
  | A :: L, M => M.map (A ++ ·) ++ product L M

def prodS : Nat → List (List Shuffle) → List Shuffle
  | _, [] => [[]]
  | i, L :: Ls => product (L.map (tagS i)) (prodS (i + 1) Ls)

def prodT : Nat → List (List Shuffle) → List Shuffle
  | _, [] => [[]]
  | j, L :: Ls => product (L.map (tagT j)) (prodT (j + 1) Ls)

def shuffles : Tree → Tree → List Shuffle
  | node ss, node ts =>
    (prodS 0 (ss.map fun s => shuffles s (node ts))).map (fun A => column (vertices (node ts)) ++ A)
    ++ prodT 0 (ts.map fun t => shuffles (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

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

/-! ### Sanity checks (evaluated): hook-length values for grids -/

#eval linExtCount (L 1) (L 1)      -- 2  (2×2 grid)
#eval linExtCount (L 1) (L 2)      -- 5  (2×3 grid)
#eval linExtCount (L 2) (L 2)      -- 42 (3×3 grid)
#eval linExtCount (L 2) (L 3)      -- 462 (3×4 grid)
#eval maxChainCount (L 1) (L 1)    -- 2
#eval maxChainCount (L 1) (L 2)    -- 5
#eval maxChainCount (L 2) (L 2)    -- 42
#eval maxChainCount (L 2) (L 3)    -- 462
#eval linExtCount (B 1) (B 1)
#eval maxChainCount (B 1) (B 1)
#eval linExtCount (B 1) (L 1)
#eval maxChainCount (B 1) (L 1)
#eval linExtCount (St 2) (L 1)
#eval maxChainCount (St 2) (L 1)
#eval (shuffles (L 1) (L 1)).length  -- 6 = sh (L 1) (L 1)

example : linExtCount (L 1) (L 1) = 2 := by native_decide
example : linExtCount (L 1) (L 2) = 5 := by native_decide
example : linExtCount (L 2) (L 2) = 42 := by native_decide
example : maxChainCount (L 2) (L 2) = 42 := by native_decide
example : maxChainCount (L 2) (L 3) = linExtCount (L 2) (L 3) := by native_decide
example : maxChainCount (B 1) (B 1) = linExtCount (B 1) (B 1) := by native_decide

end Tree
end ShuffleFamilies
