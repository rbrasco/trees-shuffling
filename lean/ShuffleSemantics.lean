import Shuffle.Semantics
import ShuffleRank

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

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

section

namespace Tree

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
end
