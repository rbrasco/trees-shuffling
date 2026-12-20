/-!
# Triple shuffles: isolation of the coincidences `|L| = |R|` (Lean 4 core, no Mathlib)

Standalone continuation of `ShuffleAssoc.lean`, whose definitions and lemmas
are copied literally below (namespace `Tree.PTree`). New results (after the
copied part), with `Lcount S T U = |L(S,T,U)| = Σ_{R'∈Sh(S,T)} sh(R',U)` and
`Rcount S T U = |R(S,T,U)| = Σ_{R'∈Sh(T,U)} sh(S,R')`:

* `lam2_mono_cons`, `Lcount_mono_cons`, `Lam_mono_cons`  adding an input to the
  root of the first tree does not decrease the counts;
* `Lcount_lt_cons_leaf`  for `T, U ≠ η`, adding a leaf to the root of `S`
  strictly increases `|L(S,T,U)|`;
* `assoc_addLeaves_unique`  for `T, U ≠ η` and fixed inputs `ss`, at most one
  number `j` of extra root leaves gives `|L| = |R|`;
* `assoc_C_right_unique`  for `S, T ≠ η` at most one corolla `U = C_p` gives
  `|L| = |R|`; `assoc_C_left_unique`  for `T, U ≠ η` at most one `S = C_m`;
* `CTC_assoc_iff`  `|L(C_m,T,C_p)| = |R(C_m,T,C_p)| ↔ m = p` for every `T ≠ η`;
* `assoc_family`, `assoc_family_value`, `Sk_ne_C2`  the infinite family
  `(C_2[L_k,η], C_2, C_2)` of non-trivial coincidences, with common value
  `2·Σ_{i=1}^{k+2} i² = (k+2)(k+3)(2k+5)/3` (`Sk k = C_2[L_k,η]`, `Lk k` the
  linear tree with `k` vertices).

Not formalised: anything about sizes or shapes of the triple shuffles (the
paper proof that the size distributions differ in the family counts the
triple shuffles of minimum size), nor the searches (`scripts/shuffle_assoc2.py`).
The `example`s use `native_decide`; no theorem does.
-/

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

/-! ## Exponential bounds -/

/-! ## Trees with leaf edges

For k-fold shuffles the leaf edges matter (crossing a vertex with m leaf
inputs first spawns m copies of the remaining problem), so here trees carry
their leaves: `leaf` is a bare edge η, `node cs` a vertex whose inputs are the
trees `cs`. -/

inductive PTree where
  | leaf : PTree
  | node : List PTree → PTree

namespace PTree

/-- Number of vertices. -/
def size : PTree → Nat
  | leaf => 0
  | node cs => 1 + sumList (cs.map size)

theorem size_lt_of_mem {c : PTree} {cs : List PTree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [size]; omega

/-- The thesis recursion, with η: sh(η,T) = sh(S,η) = 1. -/
def sh : PTree → PTree → Nat
  | leaf, _ => 1
  | node _, leaf => 1
  | node ss, node ts =>
    prodList (ss.map fun s => sh s (node ts)) + prodList (ts.map fun t => sh (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- Remove the leaf edges, keeping the vertex poset; η becomes `none`. -/
def prune : PTree → Option Tree
  | leaf => none
  | node cs => some (Tree.node (cs.filterMap prune))

def shO : Option Tree → Option Tree → Nat
  | none, _ => 1
  | some _, none => 1
  | some S, some T => Tree.sh S T

theorem prodList_shO_filterMap (X : Tree) :
    ∀ l : List PTree,
      prodList (l.map fun s => shO (prune s) (some X)) =
        prodList ((l.filterMap prune).map fun s' => Tree.sh s' X)
  | [] => rfl
  | leaf :: l => by
    rw [List.map_cons, List.filterMap_cons_none (by rw [prune.eq_1]), prune.eq_1, shO.eq_1,
        prodList, Nat.one_mul, prodList_shO_filterMap X l]
  | node cs :: l => by
    rw [List.map_cons, List.filterMap_cons_some (by rw [prune.eq_2]), prune.eq_2, shO.eq_3,
        List.map_cons, prodList, prodList, prodList_shO_filterMap X l]

theorem prodList_shO_filterMap' (X : Tree) :
    ∀ l : List PTree,
      prodList (l.map fun t => shO (some X) (prune t)) =
        prodList ((l.filterMap prune).map fun t' => Tree.sh X t')
  | [] => rfl
  | leaf :: l => by
    rw [List.map_cons, List.filterMap_cons_none (by rw [prune.eq_1]), prune.eq_1, shO.eq_2,
        prodList, Nat.one_mul, prodList_shO_filterMap' X l]
  | node cs :: l => by
    rw [List.map_cons, List.filterMap_cons_some (by rw [prune.eq_2]), prune.eq_2, shO.eq_3,
        List.map_cons, prodList, prodList, prodList_shO_filterMap' X l]

/-- **Leaf edges do not change the number of shuffles of two trees.** -/
theorem sh_prune : ∀ (S T : PTree), sh S T = shO (prune S) (prune T)
  | leaf, _ => by simp [sh, prune, shO]
  | node _, leaf => by simp [sh, prune, shO]
  | node ss, node ts => by
    rw [sh.eq_3, prune.eq_2, prune.eq_2, shO.eq_3, Tree.sh.eq_1]
    have h1 : ss.map (fun s => sh s (node ts)) =
        ss.map (fun s => shO (prune s) (some (Tree.node (ts.filterMap prune)))) :=
      List.map_congr_left fun s _ => by rw [sh_prune s (node ts), prune.eq_2]
    have h2 : ts.map (fun t => sh (node ss) t) =
        ts.map (fun t => shO (some (Tree.node (ss.filterMap prune))) (prune t)) :=
      List.map_congr_left fun t _ => by rw [sh_prune (node ss) t, prune.eq_2]
    rw [h1, h2, prodList_shO_filterMap, prodList_shO_filterMap']
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-! ## k-fold shuffles

`shk [S_1, …, S_k]` is the number of k-fold shuffles:
    shk [] = 1,   a unit tree η in the list is dropped,
    shk ts = Σ_i ∏_{c input of ts_i} shk (ts with ts_i replaced by c).
`shkAux done todo` sums over the choice of the root vertex among `todo`,
with `done` the trees already passed over. -/

def total (ts : List PTree) : Nat := sumList (ts.map size)

mutual
def shk : List PTree → Nat
  | [] => 1
  | leaf :: ts => shk ts
  | node cs :: ts => shkAux [] (node cs :: ts)
termination_by ts => (total ts, ts.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, total, List.map, sumList, size]
  all_goals omega

def shkAux : List PTree → List PTree → Nat
  | _, [] => 0
  | done, leaf :: todo => shkAux done todo
  | done, node cs :: todo =>
    prodList (cs.map fun c => shk (done ++ c :: todo)) + shkAux (done ++ [node cs]) todo
termination_by done todo => (total done + total todo, todo.length)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def]
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [total, List.map_append, List.map_cons, List.map_nil, sumList_append,
    sumList, size] at *
  all_goals omega
end

theorem prodList_map_one {α : Type} : ∀ l : List α, prodList (l.map fun _ => 1) = 1
  | [] => rfl
  | _ :: l => by simp [prodList, prodList_map_one l]

theorem sh_leaf_right : ∀ c : PTree, sh c leaf = 1
  | leaf => by rw [sh.eq_1]
  | node _ => by rw [sh.eq_2]

/-- A single tree has exactly one 1-fold shuffle. -/
theorem shk_single : ∀ T : PTree, shk [T] = 1
  | leaf => by rw [shk.eq_2, shk.eq_1]
  | node cs => by
    rw [shk.eq_3, shkAux.eq_3, shkAux.eq_1]
    simp only [List.nil_append, Nat.add_zero]
    have : cs.map (fun c => shk [c]) = cs.map (fun _ => 1) :=
      List.map_congr_left fun c _ => shk_single c
    rw [this, prodList_map_one]
termination_by T => T.size
decreasing_by
  simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- **The k-fold recursion restricted to two trees is the thesis recursion.** -/
theorem shk_pair : ∀ (S T : PTree), shk [S, T] = sh S T
  | leaf, T => by rw [shk.eq_2, shk_single, sh.eq_1]
  | node ss, leaf => by
    rw [shk.eq_3, shkAux.eq_3, shkAux.eq_2, shkAux.eq_1, sh.eq_2]
    simp only [List.nil_append, Nat.add_zero]
    have : ss.map (fun c => shk [c, leaf]) = ss.map (fun _ => 1) :=
      List.map_congr_left fun c _ => by rw [shk_pair c leaf, sh_leaf_right]
    rw [this, prodList_map_one]
  | node ss, node ts => by
    rw [sh.eq_3, shk.eq_3, shkAux.eq_3, shkAux.eq_3, shkAux.eq_1]
    simp only [List.nil_append, List.singleton_append, Nat.add_zero]
    have h1 : ss.map (fun c => shk [c, node ts]) = ss.map (fun s => sh s (node ts)) :=
      List.map_congr_left fun c _ => shk_pair c (node ts)
    have h2 : ts.map (fun c => shk [node ss, c]) = ts.map (fun t => sh (node ss) t) :=
      List.map_congr_left fun c _ => shk_pair (node ss) c
    rw [h1, h2]
termination_by S T => S.size + T.size
decreasing_by
  all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-! ## Basic list arithmetic -/

theorem sumList_map_add {α : Type} (f g : α → Nat) : ∀ l : List α,
    sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_add f g l]; omega

theorem sumList_map_mul_left' {α : Type} (f : α → Nat) (k : Nat) : ∀ l : List α,
    sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_mul_left' f k l, Nat.mul_add]

theorem sumList_map_mul_right' {α : Type} (f : α → Nat) (k : Nat) : ∀ l : List α,
    sumList (l.map fun x => f x * k) = sumList (l.map f) * k
  | [] => by simp [sumList]
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_mul_right' f k l, Nat.add_mul]

theorem sumList_flatMap {α β : Type} (h : α → List β) (F : β → Nat) : ∀ l : List α,
    sumList ((l.flatMap h).map F) = sumList (l.map fun x => sumList ((h x).map F))
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.map_append, sumList_append, sumList_flatMap h F l]; rfl

theorem sumList_map_const_one {α : Type} : ∀ l : List α, sumList (l.map fun _ => 1) = l.length
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, sumList, sumList_map_const_one l, List.length_cons]; omega

theorem prodList_le_prodList {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → prodList (l.map f) ≤ prodList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, prodList]
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (prodList_le_prodList f g l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prodList_pos {α : Type} (f : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, 0 < f x) → 0 < prodList (l.map f)
  | [], _ => by simp [prodList]
  | x :: l, h => by
    simp only [List.map_cons, prodList]
    exact Nat.mul_pos (h x (List.mem_cons_self ..))
      (prodList_pos f l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prodList_replicate (k : Nat) : ∀ m : Nat, prodList (List.replicate m k) = k ^ m
  | 0 => rfl
  | m + 1 => by rw [List.replicate_succ, prodList, prodList_replicate k m, Nat.pow_succ, Nat.mul_comm]

/-- `Σ_x f x · g x ≤ (Σ_x f x)(Σ_x g x)` in ℕ. -/
theorem sum_mul_le {α : Type} (f g : α → Nat) : ∀ l : List α,
    sumList (l.map fun x => f x * g x) ≤ sumList (l.map f) * sumList (l.map g)
  | [] => by simp [sumList]
  | x :: l => by
    have ih := sum_mul_le f g l
    simp only [List.map_cons, sumList, Nat.add_mul, Nat.mul_add]
    omega

/-- Strict version: two points and positive values give a cross term. -/
theorem sum_mul_lt {α : Type} (f g : α → Nat) (x y : α) (l : List α)
    (hf : ∀ z ∈ x :: y :: l, 0 < f z) (hg : ∀ z ∈ x :: y :: l, 0 < g z) :
    sumList ((x :: y :: l).map fun z => f z * g z) <
      sumList ((x :: y :: l).map f) * sumList ((x :: y :: l).map g) := by
  have ih := sum_mul_le f g (y :: l)
  have h1 : 0 < f x * g y :=
    Nat.mul_pos (hf x (by simp)) (hg y (by simp))
  simp only [List.map_cons, sumList, Nat.add_mul, Nat.mul_add] at *
  omega

/-- `Σ_x ∏_j F_j x ≤ ∏_j Σ_x F_j x` for a nonempty family `(F_j)`. -/
theorem sum_prod_le {α β : Type} (F : β → α → Nat) (xs : List α) :
    ∀ us : List β, us ≠ [] →
      sumList (xs.map fun x => prodList (us.map fun u => F u x)) ≤
        prodList (us.map fun u => sumList (xs.map (F u)))
  | [], h => absurd rfl h
  | [u], _ => by
    simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
    exact Nat.le_refl _
  | u :: v :: us, _ => by
    have ih := sum_prod_le F xs (v :: us) (by simp)
    simp only [List.map_cons, prodList] at *
    calc sumList (xs.map fun x => F u x * (F v x * prodList (us.map fun u => F u x)))
        ≤ sumList (xs.map (F u)) * sumList (xs.map fun x => F v x * prodList (us.map fun u => F u x)) :=
          sum_mul_le (F u) (fun x => F v x * prodList (us.map fun u => F u x)) xs
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-! ## Cartesian products of lists and the enumeration of binary shuffles -/

/-- All ways of choosing one element from each list. -/
def listProd {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (listProd ls).map (x :: ·)

theorem length_listProd {α : Type} : ∀ ls : List (List α),
    (listProd ls).length = prodList (ls.map List.length)
  | [] => rfl
  | l :: ls => by
    have key : ∀ l : List α,
        (l.flatMap fun x => (listProd ls).map (x :: ·)).length = l.length * (listProd ls).length := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
                          List.length_cons, Nat.succ_mul]; omega
    rw [listProd, key, length_listProd ls, List.map_cons, prodList]

/-- **Sums of products over a cartesian product factor.** -/
theorem sum_listProd {α : Type} (g : α → Nat) : ∀ ls : List (List α),
    sumList ((listProd ls).map fun xs => prodList (xs.map g)) =
      prodList (ls.map fun l => sumList (l.map g))
  | [] => by simp [listProd, sumList, prodList]
  | l :: ls => by
    rw [listProd, sumList_flatMap, List.map_cons, prodList]
    have : ∀ x ∈ l, sumList (((listProd ls).map (x :: ·)).map fun xs => prodList (xs.map g)) =
        g x * prodList (ls.map fun l => sumList (l.map g)) := by
      intro x _
      rw [List.map_map, Function.comp_def]
      simp only [List.map_cons, prodList]
      rw [sumList_map_mul_left' (fun xs : List α => prodList (xs.map g)) (g x) (listProd ls),
        sum_listProd g ls]
    rw [List.map_congr_left this, sumList_map_mul_right']

/-- **The binary shuffles of two trees with leaves**, as a list of shapes (with
multiplicity: different shuffles may have the same shape). The root of a
shuffle is the root of `S` or the root of `T`; above its inputs sit
independent shuffles. -/
def shuffles : PTree → PTree → List PTree
  | leaf, T => [T]
  | node ss, leaf => [node ss]
  | node ss, node ts =>
    (listProd (ss.map fun s => shuffles s (node ts))).map node ++
      (listProd (ts.map fun t => shuffles (node ss) t)).map node
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- The enumeration has `sh S T` elements. -/
theorem length_shuffles : ∀ S T : PTree, (shuffles S T).length = sh S T
  | leaf, T => by rw [shuffles.eq_1, sh.eq_1]; rfl
  | node ss, leaf => by rw [shuffles.eq_2, sh.eq_2]; rfl
  | node ss, node ts => by
    rw [shuffles.eq_3, sh.eq_3, List.length_append, List.length_map, List.length_map,
      length_listProd, length_listProd, List.map_map, List.map_map]
    congr 2
    · exact List.map_congr_left fun s _ => length_shuffles s (node ts)
    · exact List.map_congr_left fun t _ => length_shuffles (node ss) t
termination_by S T => S.size + T.size
decreasing_by
  all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-! ## The two iterated counts -/

/-- `|L(S,T,U)| = Σ_{R' ∈ Sh(S,T)} sh(R',U)`: the triple shuffles seen by
`(S ⊗ T) ⊗ U` (for open trees; the identification is proved on paper only). -/
def Lcount (S T U : PTree) : Nat := sumList ((shuffles S T).map fun R => sh R U)

/-- `|R(S,T,U)| = Σ_{R' ∈ Sh(T,U)} sh(S,R')`: the triple shuffles seen by
`S ⊗ (T ⊗ U)`. -/
def Rcount (S T U : PTree) : Nat := sumList ((shuffles T U).map fun R => sh S R)

/-- `Λ(S,T; U_1,…,U_p) = Σ_{R' ∈ Sh(S,T)} ∏_j sh(R',U_j)`: `p`-tuples of
left-consistent shuffles with a common `(S,T)`-part. -/
def Lam (S T : PTree) (us : List PTree) : Nat :=
  sumList ((shuffles S T).map fun R => prodList (us.map fun u => sh R u))

theorem Lam_single (S T U : PTree) : Lam S T [U] = Lcount S T U := by
  simp only [Lam, Lcount, List.map_cons, List.map_nil, prodList, Nat.mul_one]

theorem Lcount_leaf_left (T U : PTree) : Lcount leaf T U = sh T U := by
  simp only [Lcount, shuffles.eq_1, List.map_cons, List.map_nil, sumList, Nat.add_zero]

theorem Lcount_leaf_mid (S U : PTree) : Lcount S leaf U = sh S U := by
  cases S with
  | leaf => rw [Lcount_leaf_left]
  | node ss => simp only [Lcount, shuffles.eq_2, List.map_cons, List.map_nil, sumList, Nat.add_zero]

theorem Lcount_leaf_right (S T : PTree) : Lcount S T leaf = sh S T := by
  unfold Lcount
  rw [List.map_congr_left (fun R _ => sh_leaf_right R), sumList_map_const_one, length_shuffles]

theorem sumList_shuffles_node (ss ts : List PTree) (F : List PTree → Nat) :
    sumList ((shuffles (node ss) (node ts)).map fun R => match R with
      | node rs => F rs | leaf => 0) =
    sumList ((listProd (ss.map fun s => shuffles s (node ts))).map F) +
      sumList ((listProd (ts.map fun t => shuffles (node ss) t)).map F) := by
  rw [shuffles.eq_3, List.map_append, sumList_append, List.map_map, List.map_map]; rfl

/-- **Recursion for the left count** (all three trees with a root vertex).
Compare `shk_rec3`: the third term is `Σ_{R'} ∏_j` instead of `∏_j Σ_{R'}`. -/
theorem Lcount_rec (ss ts us : List PTree) :
    Lcount (node ss) (node ts) (node us) =
      prodList (ss.map fun s => Lcount s (node ts) (node us)) +
      prodList (ts.map fun t => Lcount (node ss) t (node us)) +
      Lam (node ss) (node ts) us := by
  let P1 : List PTree → Nat := fun rs => prodList (rs.map fun r => sh r (node us))
  let P2 : List PTree → Nat := fun rs => prodList (us.map fun u => sh (node rs) u)
  have hL : Lcount (node ss) (node ts) (node us) =
      sumList ((shuffles (node ss) (node ts)).map fun R => match R with
        | node rs => P1 rs + P2 rs | leaf => 0) := by
    unfold Lcount; congr 1
    rw [shuffles.eq_3]
    apply List.map_congr_left
    intro R hR
    simp only [List.mem_append, List.mem_map] at hR
    rcases hR with ⟨rs, _, rfl⟩ | ⟨rs, _, rfl⟩ <;> rw [sh.eq_3]
  have hM : Lam (node ss) (node ts) us =
      sumList ((shuffles (node ss) (node ts)).map fun R => match R with
        | node rs => P2 rs | leaf => 0) := by
    unfold Lam; congr 1
    rw [shuffles.eq_3]
    apply List.map_congr_left
    intro R hR
    simp only [List.mem_append, List.mem_map] at hR
    rcases hR with ⟨rs, _, rfl⟩ | ⟨rs, _, rfl⟩ <;> rfl
  rw [hL, hM, sumList_shuffles_node, sumList_shuffles_node, sumList_map_add, sumList_map_add,
    sum_listProd, sum_listProd, List.map_map, List.map_map]
  simp only [Function.comp_def]
  have e1 : (ss.map fun s => sumList ((shuffles s (node ts)).map fun r => sh r (node us))) =
      ss.map fun s => Lcount s (node ts) (node us) := rfl
  have e2 : (ts.map fun t => sumList ((shuffles (node ss) t).map fun r => sh r (node us))) =
      ts.map fun t => Lcount (node ss) t (node us) := rfl
  rw [e1, e2]
  omega

/-! ## Facts about `shk` for three trees -/

/-- **Recursion for all triple shuffles** (`shk` unfolded for three roots). -/
theorem shk_rec3 (ss ts us : List PTree) :
    shk [node ss, node ts, node us] =
      prodList (ss.map fun s => shk [s, node ts, node us]) +
      prodList (ts.map fun t => shk [node ss, t, node us]) +
      prodList (us.map fun u => shk [node ss, node ts, u]) := by
  rw [shk.eq_3, shkAux.eq_3, shkAux.eq_3, shkAux.eq_3, shkAux.eq_1]
  simp only [List.nil_append, List.cons_append, Nat.add_zero, Nat.add_assoc]

theorem shk_leaf_first (T U : PTree) : shk [leaf, T, U] = sh T U := by
  rw [shk.eq_2, shk_pair]

theorem shk_leaf_mid : ∀ S U : PTree, shk [S, leaf, U] = sh S U
  | leaf, U => by rw [shk.eq_2, shk.eq_2, shk_single, sh.eq_1]
  | node ss, leaf => by
    rw [shk.eq_3, shkAux.eq_3, shkAux.eq_2, shkAux.eq_2, shkAux.eq_1, sh.eq_2]
    simp only [List.nil_append, Nat.add_zero]
    rw [List.map_congr_left fun s _ => by rw [shk_leaf_mid s leaf, sh_leaf_right],
      prodList_map_one]
  | node ss, node us => by
    rw [shk.eq_3, shkAux.eq_3, shkAux.eq_2, shkAux.eq_3, shkAux.eq_1, sh.eq_3]
    simp only [List.nil_append, List.singleton_append, Nat.add_zero]
    rw [List.map_congr_left fun s _ => shk_leaf_mid s (node us),
      List.map_congr_left fun u _ => shk_pair (node ss) u]
termination_by S => S.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem shk_leaf_last : ∀ S T : PTree, shk [S, T, leaf] = sh S T
  | leaf, T => by rw [shk_leaf_first, sh_leaf_right, sh.eq_1]
  | node ss, leaf => by rw [shk_leaf_mid, sh.eq_2]
  | node ss, node ts => by
    rw [shk.eq_3, shkAux.eq_3, shkAux.eq_3, shkAux.eq_2, shkAux.eq_1, sh.eq_3]
    simp only [List.nil_append, List.cons_append, Nat.add_zero]
    rw [List.map_congr_left fun s _ => shk_leaf_last s (node ts),
      List.map_congr_left fun t _ => shk_leaf_last (node ss) t]
termination_by S T => S.size + T.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem sh_pos : ∀ S T : PTree, 0 < sh S T
  | leaf, _ => by rw [sh.eq_1]; omega
  | node _, leaf => by rw [sh.eq_2]; omega
  | node ss, node ts => by
    rw [sh.eq_3]
    have := prodList_pos (fun s => sh s (node ts)) ss fun s _ => sh_pos s (node ts)
    omega
termination_by S T => S.size + T.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem two_le_sh (ss ts : List PTree) : 2 ≤ sh (node ss) (node ts) := by
  rw [sh.eq_3]
  have := prodList_pos (fun s => sh s (node ts)) ss fun s _ => sh_pos s (node ts)
  have := prodList_pos (fun t => sh (node ss) t) ts fun t _ => sh_pos (node ss) t
  omega

theorem sh_comm : ∀ S T : PTree, sh S T = sh T S
  | leaf, leaf => rfl
  | leaf, node _ => by rw [sh.eq_1, sh.eq_2]
  | node _, leaf => by rw [sh.eq_1, sh.eq_2]
  | node ss, node ts => by
    rw [sh.eq_3, sh.eq_3, Nat.add_comm,
      List.map_congr_left fun s _ => sh_comm s (node ts),
      List.map_congr_left fun t _ => sh_comm (node ss) t]
termination_by S T => S.size + T.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- `shk` of three trees is invariant under reversing the order. -/
theorem shk_rev : ∀ S T U : PTree, shk [S, T, U] = shk [U, T, S]
  | leaf, T, U => by rw [shk_leaf_first, shk_leaf_last, sh_comm]
  | node ss, T, leaf => by rw [shk_leaf_first, shk_leaf_last, sh_comm]
  | node ss, leaf, node us => by rw [shk_leaf_mid, shk_leaf_mid, sh_comm]
  | node ss, node ts, node us => by
    rw [shk_rec3, shk_rec3,
      List.map_congr_left fun s _ => shk_rev s (node ts) (node us),
      List.map_congr_left fun t _ => shk_rev (node ss) t (node us),
      List.map_congr_left fun u _ => shk_rev (node ss) (node ts) u]
    omega
termination_by S T U => S.size + T.size + U.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-! ## Open and linear trees; the comparison `|L| ≤ |all|` -/

/-- Open tree: every vertex has at least one input (no stumps). -/
def IsOpen : PTree → Prop
  | leaf => True
  | node cs => cs ≠ [] ∧ ∀ c ∈ cs, IsOpen c
termination_by T => T.size
decreasing_by simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- Linear tree `L_n`: every vertex has exactly one input. -/
def IsLin : PTree → Prop
  | leaf => True
  | node [] => False
  | node [c] => IsLin c
  | node (_ :: _ :: _) => False
termination_by T => T.size
decreasing_by simp_wf; simp [size, sumList]

theorem IsOpen_node {cs : List PTree} (h : IsOpen (node cs)) : cs ≠ [] ∧ ∀ c ∈ cs, IsOpen c := by
  rw [IsOpen.eq_2] at h; exact h

/-- **`|L(S,T,U)| ≤ |Sh(S,T,U)|`** as soon as `U` is open. (Openness of `U` is
needed: for `U = C_0` the inequality fails, see `stump_breaks_le`.) -/
theorem Lcount_le_shk : ∀ S T U : PTree, IsOpen U → Lcount S T U ≤ shk [S, T, U]
  | leaf, T, U, _ => Nat.le_of_eq (by rw [Lcount_leaf_left, shk_leaf_first])
  | node ss, leaf, U, _ => Nat.le_of_eq (by rw [Lcount_leaf_mid, shk_leaf_mid])
  | node ss, node ts, leaf, _ => Nat.le_of_eq (by rw [Lcount_leaf_right, shk_leaf_last])
  | node ss, node ts, node us, hU => by
    have ⟨hne, hus⟩ := IsOpen_node hU
    rw [Lcount_rec, shk_rec3]
    have h1 := prodList_le_prodList (fun s => Lcount s (node ts) (node us))
      (fun s => shk [s, node ts, node us]) ss fun s _ => Lcount_le_shk s _ _ hU
    have h2 := prodList_le_prodList (fun t => Lcount (node ss) t (node us))
      (fun t => shk [node ss, t, node us]) ts fun t _ => Lcount_le_shk _ t _ hU
    have h3 : Lam (node ss) (node ts) us ≤ prodList (us.map fun u => shk [node ss, node ts, u]) :=
      calc Lam (node ss) (node ts) us
          ≤ prodList (us.map fun u => Lcount (node ss) (node ts) u) :=
            sum_prod_le (fun u R => sh R u) _ us hne
        _ ≤ _ := prodList_le_prodList _ _ us fun u hu => Lcount_le_shk _ _ u (hus u hu)
    omega
termination_by S T U => S.size + T.size + U.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- **If `U` is linear, `(S ⊗ T) ⊗ U` sees every triple shuffle**: `|L| = |all|`. -/
theorem Lcount_eq_shk_of_lin : ∀ S T U : PTree, IsLin U → Lcount S T U = shk [S, T, U]
  | leaf, T, U, _ => by rw [Lcount_leaf_left, shk_leaf_first]
  | node ss, leaf, U, _ => by rw [Lcount_leaf_mid, shk_leaf_mid]
  | node ss, node ts, leaf, _ => by rw [Lcount_leaf_right, shk_leaf_last]
  | node _, node _, node [], h => by rw [IsLin.eq_2] at h; exact h.elim
  | node _, node _, node (_ :: _ :: _), h => by rw [IsLin.eq_4] at h; exact h.elim
  | node ss, node ts, node [u], hU => by
    have hu : IsLin u := by rw [IsLin.eq_3] at hU; exact hU
    rw [Lcount_rec, shk_rec3, Lam_single,
      List.map_congr_left fun s _ => Lcount_eq_shk_of_lin s (node ts) (node [u]) hU,
      List.map_congr_left fun t _ => Lcount_eq_shk_of_lin (node ss) t (node [u]) hU,
      Lcount_eq_shk_of_lin (node ss) (node ts) u hu]
    simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
termination_by S T U => S.size + T.size + U.size
decreasing_by
  all_goals (simp_wf; try have := size_lt_of_mem ‹_›)
  all_goals (simp [size, sumList] at * <;> omega)

/-- **If `S, T` have vertices and the open tree `U` is not linear,
`(S ⊗ T) ⊗ U` misses some triple shuffle**: `|L| < |all|`. -/
theorem Lcount_lt_shk (ss ts : List PTree) :
    ∀ U : PTree, IsOpen U → ¬ IsLin U → Lcount (node ss) (node ts) U < shk [node ss, node ts, U]
  | leaf, _, h => absurd (by rw [IsLin.eq_1]; trivial) h
  | node [], hU, _ => absurd rfl (IsOpen_node hU).1
  | node [u], hU, hl => by
    have hu : IsOpen u := (IsOpen_node hU).2 u (List.mem_singleton_self u)
    have hl' : ¬ IsLin u := by rw [IsLin.eq_3] at hl; exact hl
    rw [Lcount_rec, shk_rec3, Lam_single]
    have h1 := prodList_le_prodList (fun s => Lcount s (node ts) (node [u]))
      (fun s => shk [s, node ts, node [u]]) ss fun s _ => Lcount_le_shk s _ _ hU
    have h2 := prodList_le_prodList (fun t => Lcount (node ss) t (node [u]))
      (fun t => shk [node ss, t, node [u]]) ts fun t _ => Lcount_le_shk _ t _ hU
    have h3 := Lcount_lt_shk ss ts u hu hl'
    simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
    omega
  | node (a :: b :: rest), hU, _ => by
    have ⟨_, hus⟩ := IsOpen_node hU
    rw [Lcount_rec, shk_rec3]
    have h1 := prodList_le_prodList (fun s => Lcount s (node ts) (node (a :: b :: rest)))
      (fun s => shk [s, node ts, node (a :: b :: rest)]) ss fun s _ => Lcount_le_shk s _ _ hU
    have h2 := prodList_le_prodList (fun t => Lcount (node ss) t (node (a :: b :: rest)))
      (fun t => shk [node ss, t, node (a :: b :: rest)]) ts fun t _ => Lcount_le_shk _ t _ hU
    obtain ⟨x, y, l, hxy⟩ : ∃ x y l, shuffles (node ss) (node ts) = x :: y :: l := by
      have h := length_shuffles (node ss) (node ts)
      have := two_le_sh ss ts
      match hs : shuffles (node ss) (node ts) with
      | [] => rw [hs] at h; simp at h; omega
      | [_] => rw [hs] at h; simp at h; omega
      | x :: y :: l => exact ⟨x, y, l, rfl⟩
    have key : Lam (node ss) (node ts) (a :: b :: rest) <
        Lcount (node ss) (node ts) a * Lam (node ss) (node ts) (b :: rest) := by
      unfold Lam Lcount; rw [hxy]
      exact sum_mul_lt (fun R => sh R a) (fun R => prodList ((b :: rest).map fun u => sh R u))
        x y l (fun z _ => sh_pos z a) (fun z _ => prodList_pos _ _ fun u _ => sh_pos z u)
    have hb : Lam (node ss) (node ts) (b :: rest) ≤
        prodList ((b :: rest).map fun u => Lcount (node ss) (node ts) u) :=
      sum_prod_le (fun u R => sh R u) _ (b :: rest) (by simp)
    have hc : prodList ((a :: b :: rest).map fun u => Lcount (node ss) (node ts) u) ≤
        prodList ((a :: b :: rest).map fun u => shk [node ss, node ts, u]) :=
      prodList_le_prodList _ _ _ fun u hu => Lcount_le_shk _ _ u (hus u hu)
    have h3 : Lam (node ss) (node ts) (a :: b :: rest) <
        prodList ((a :: b :: rest).map fun u => shk [node ss, node ts, u]) := by
      have := Nat.mul_le_mul_left (Lcount (node ss) (node ts) a) hb
      simp only [List.map_cons, prodList] at hc this ⊢
      omega
    omega
termination_by U => U.size
decreasing_by simp_wf; simp [size, sumList] <;> omega

/-- **Characterisation.** For `S, T` with a root vertex and `U` open:
`(S ⊗ T) ⊗ U` has all the triple shuffles iff `U` is linear. -/
theorem Lcount_eq_shk_iff (ss ts : List PTree) (U : PTree) (hU : IsOpen U) :
    Lcount (node ss) (node ts) U = shk [node ss, node ts, U] ↔ IsLin U :=
  ⟨fun h => Classical.byContradiction fun hl => Nat.lt_irrefl _ (h ▸ Lcount_lt_shk ss ts U hU hl),
   Lcount_eq_shk_of_lin _ _ _⟩

/-- If `S = η` or `T = η` there is nothing to compare. -/
theorem Lcount_eq_shk_of_leaf (S T U : PTree) (h : S = leaf ∨ T = leaf) :
    Lcount S T U = shk [S, T, U] := by
  rcases h with rfl | rfl
  · rw [Lcount_leaf_left, shk_leaf_first]
  · rw [Lcount_leaf_mid, shk_leaf_mid]

/-! ## Symmetry: the right count is the left count of the reversed triple -/

/-- Two lists with the same sums for every weight (i.e. the same multiset). -/
def SumEq {α : Type} (l l' : List α) : Prop := ∀ F : α → Nat, sumList (l.map F) = sumList (l'.map F)

theorem sumEq_listProd {α β : Type} (f g : β → List α) : ∀ l : List β,
    (∀ b ∈ l, SumEq (f b) (g b)) → SumEq (listProd (l.map f)) (listProd (l.map g))
  | [], _ => fun _ => rfl
  | b :: l, h => by
    intro F
    have ih := sumEq_listProd f g l fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, listProd, sumList_flatMap, List.map_map, Function.comp_def]
    rw [List.map_congr_left fun x _ => ih fun ys => F (x :: ys)]
    exact h b (List.mem_cons_self ..) _

theorem shuffles_sumEq : ∀ S T : PTree, SumEq (shuffles S T) (shuffles T S)
  | leaf, leaf => fun _ => rfl
  | leaf, node _ => fun _ => by rw [shuffles.eq_1, shuffles.eq_2]
  | node _, leaf => fun _ => by rw [shuffles.eq_1, shuffles.eq_2]
  | node ss, node ts => by
    intro F
    rw [shuffles.eq_3, shuffles.eq_3, List.map_append, List.map_append, sumList_append,
      sumList_append, List.map_map, List.map_map, List.map_map, List.map_map,
      sumEq_listProd (fun s => shuffles s (node ts)) (fun s => shuffles (node ts) s) ss
        (fun s _ => shuffles_sumEq s (node ts)),
      sumEq_listProd (fun t => shuffles (node ss) t) (fun t => shuffles t (node ss)) ts
        (fun t _ => shuffles_sumEq (node ss) t)]
    omega
termination_by S T => S.size + T.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- **`|R(S,T,U)| = |L(U,T,S)|`.** -/
theorem Rcount_eq_Lcount_rev (S T U : PTree) : Rcount S T U = Lcount U T S := by
  unfold Rcount Lcount
  rw [shuffles_sumEq T U (sh S)]
  exact congrArg sumList (List.map_congr_left fun R _ => sh_comm S R)

theorem Lcount_eq_Rcount_rev (S T U : PTree) : Lcount S T U = Rcount U T S :=
  (Rcount_eq_Lcount_rev U T S).symm

/-- Equal outer trees: both bracketings have the same count. -/
theorem Lcount_eq_Rcount_self (S T : PTree) : Lcount S T S = Rcount S T S :=
  Lcount_eq_Rcount_rev S T S

theorem Rcount_le_shk (S T U : PTree) (hS : IsOpen S) : Rcount S T U ≤ shk [S, T, U] := by
  rw [Rcount_eq_Lcount_rev, shk_rev]; exact Lcount_le_shk U T S hS

theorem Rcount_eq_shk_iff (S : PTree) (ts us : List PTree) (hS : IsOpen S) :
    Rcount S (node ts) (node us) = shk [S, node ts, node us] ↔ IsLin S := by
  rw [Rcount_eq_Lcount_rev, shk_rev]; exact Lcount_eq_shk_iff us ts S hS

theorem Rcount_eq_shk_of_leaf (S T U : PTree) (h : T = leaf ∨ U = leaf) :
    Rcount S T U = shk [S, T, U] := by
  rw [Rcount_eq_Lcount_rev, shk_rev]
  exact Lcount_eq_shk_of_leaf U T S (h.elim Or.inr Or.inl)

/-- **A unit tree anywhere: both bracketings see all triple shuffles.** -/
theorem assoc_of_leaf (S T U : PTree) (h : S = leaf ∨ T = leaf ∨ U = leaf) :
    Lcount S T U = shk [S, T, U] ∧ Rcount S T U = shk [S, T, U] := by
  rcases h with rfl | rfl | rfl
  · refine ⟨Lcount_eq_shk_of_leaf _ _ _ (Or.inl rfl), ?_⟩
    rw [Rcount_eq_Lcount_rev, Lcount_leaf_right, shk_leaf_first, sh_comm]
  · exact ⟨Lcount_eq_shk_of_leaf _ _ _ (Or.inr rfl), Rcount_eq_shk_of_leaf _ _ _ (Or.inl rfl)⟩
  · exact ⟨by rw [Lcount_leaf_right, shk_leaf_last], Rcount_eq_shk_of_leaf _ _ _ (Or.inr rfl)⟩

/-- Linear outer trees: both bracketings see all triple shuffles. -/
theorem assoc_of_lin (S T U : PTree) (hS : IsLin S) (hU : IsLin U) :
    Lcount S T U = shk [S, T, U] ∧ Rcount S T U = shk [S, T, U] := by
  refine ⟨Lcount_eq_shk_of_lin S T U hU, ?_⟩
  rw [Rcount_eq_Lcount_rev, shk_rev]; exact Lcount_eq_shk_of_lin U T S hS

/-! ## Leaves of the third tree are invisible to the left count -/

/-- `|L(S,T,U)|` depends on `U` only through its vertex poset `prune U`. -/
theorem Lcount_prune (S T U U' : PTree) (h : prune U = prune U') :
    Lcount S T U = Lcount S T U' := by
  unfold Lcount
  exact congrArg sumList (List.map_congr_left fun R _ => by rw [sh_prune, sh_prune R U', h])

/-- `|R(S,T,U)|` depends on `S` only through `prune S`. -/
theorem Rcount_prune (S S' T U : PTree) (h : prune S = prune S') :
    Rcount S T U = Rcount S' T U := by
  rw [Rcount_eq_Lcount_rev, Rcount_eq_Lcount_rev, Lcount_prune U T S S' h]

/-! ## Three corollas -/

/-- The corolla `C_m`: one vertex with `m` leaves (`C 1 = L_1`). -/
def C (m : Nat) : PTree := node (List.replicate m leaf)

theorem listProd_replicate_single {α : Type} (x : α) : ∀ m : Nat,
    listProd (List.replicate m [x]) = [List.replicate m x]
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, listProd, listProd_replicate_single x m, List.replicate_succ]; rfl

theorem shuffles_C_C (m n : Nat) :
    shuffles (C m) (C n) = [node (List.replicate m (C n)), node (List.replicate n (C m))] := by
  unfold C
  rw [shuffles.eq_3, List.map_replicate, List.map_replicate, shuffles.eq_1, shuffles.eq_2,
    listProd_replicate_single, listProd_replicate_single]
  rfl

theorem prodList_map_replicate {α : Type} (f : α → Nat) (x : α) (m : Nat) :
    prodList ((List.replicate m x).map f) = f x ^ m := by
  rw [List.map_replicate, prodList_replicate]

theorem sh_C_C (n p : Nat) : sh (C n) (C p) = 2 := by
  unfold C
  rw [sh.eq_3, prodList_map_replicate, prodList_map_replicate, sh.eq_1, sh.eq_2,
    Nat.one_pow, Nat.one_pow]

theorem sh_CC_C (m n p : Nat) : sh (node (List.replicate m (C n))) (C p) = 2 ^ m + 1 := by
  have : C p = node (List.replicate p leaf) := rfl
  rw [this, sh.eq_3, prodList_map_replicate, prodList_map_replicate, ← this, sh_C_C, sh.eq_2,
    Nat.one_pow]

/-- **All triple shuffles of three corollas: `2^m + 2^n + 2^p`.** -/
theorem shk_C (m n p : Nat) : shk [C m, C n, C p] = 2 ^ m + 2 ^ n + 2 ^ p := by
  unfold C
  rw [shk_rec3, prodList_map_replicate, prodList_map_replicate, prodList_map_replicate,
    shk_leaf_first, shk_leaf_mid, shk_leaf_last]
  have h := sh_C_C
  unfold C at h
  rw [h, h, h]

/-- **Left bracketing of three corollas: `2 + 2^m + 2^n`, independent of `p`.** -/
theorem Lcount_C (m n p : Nat) : Lcount (C m) (C n) (C p) = 2 ^ m + 2 ^ n + 2 := by
  unfold Lcount
  rw [shuffles_C_C]
  simp only [List.map_cons, List.map_nil, sumList, sh_CC_C]
  omega

/-- **Right bracketing of three corollas: `2 + 2^n + 2^p`, independent of `m`.** -/
theorem Rcount_C (m n p : Nat) : Rcount (C m) (C n) (C p) = 2 + 2 ^ n + 2 ^ p := by
  rw [Rcount_eq_Lcount_rev, Lcount_C]; omega

/-- **Referee's claim (true):** `(C_m ⊗ C_n) ⊗ C_p` has all triple shuffles iff `p = 1`. -/
theorem C_Lcount_eq_shk_iff (m n p : Nat) :
    Lcount (C m) (C n) (C p) = shk [C m, C n, C p] ↔ p = 1 := by
  rw [Lcount_C, shk_C]
  have := Nat.pow_right_inj (a := 2) (m := p) (n := 1) (by omega)
  simp only [Nat.pow_one] at this
  omega

theorem C_Rcount_eq_shk_iff (m n p : Nat) :
    Rcount (C m) (C n) (C p) = shk [C m, C n, C p] ↔ m = 1 := by
  rw [Rcount_C, shk_C]
  have := Nat.pow_right_inj (a := 2) (m := m) (n := 1) (by omega)
  simp only [Nat.pow_one] at this
  omega

/-- **The two bracketings of three corollas have the same count iff `m = p`.** -/
theorem C_Lcount_eq_Rcount_iff (m n p : Nat) :
    Lcount (C m) (C n) (C p) = Rcount (C m) (C n) (C p) ↔ m = p := by
  rw [Lcount_C, Rcount_C]
  have := Nat.pow_right_inj (a := 2) (m := m) (n := p) (by omega)
  omega

/-- The smallest non-associative example: `(L_1, L_1, C_2)` gives `6 ≠ 8`. -/
theorem noassoc_L1_L1_C2 :
    Lcount (C 1) (C 1) (C 2) = 6 ∧ Rcount (C 1) (C 1) (C 2) = 8 ∧ shk [C 1, C 1, C 2] = 8 := by
  rw [Lcount_C, Rcount_C, shk_C]; decide

/-- With any open `S, T`, the left count with a corolla does not depend on its
number of leaves and equals the count of all triple shuffles with `L_1 = C 1`. -/
theorem Lcount_C_right (S T : PTree) (p : Nat) : Lcount S T (C p) = shk [S, T, C 1] := by
  have hp : ∀ q : Nat, prune (C q) = some (Tree.node []) := by
    intro q; unfold C; rw [prune.eq_2]
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [List.replicate_succ, List.filterMap_cons_none (by rw [prune.eq_1])]; exact ih
  rw [Lcount_prune S T (C p) (C 1) (by rw [hp, hp])]
  apply Lcount_eq_shk_of_lin
  show IsLin (node [leaf])
  rw [IsLin.eq_3, IsLin.eq_1]; trivial

/-! ## Minimality of the corolla examples -/

theorem eq_zero_of_sumList_eq_zero {α : Type} (f : α → Nat) (l : List α)
    (h : sumList (l.map f) = 0) : ∀ x ∈ l, f x = 0 := fun x hx => by
  have := le_sumList_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩) (l := l.map f)
  omega

/-- A tree with exactly one vertex is a corolla. -/
theorem eq_C_of_size_one (T : PTree) (h : T.size = 1) : ∃ m, T = C m := by
  cases T with
  | leaf => simp [size] at h
  | node cs =>
    simp only [size] at h
    have h0 := eq_zero_of_sumList_eq_zero size cs (by omega)
    refine ⟨cs.length, ?_⟩
    unfold C
    congr 1
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun c hc => ?_⟩
    have := h0 c hc
    cases c with
    | leaf => rfl
    | node ds => simp [size] at this

theorem size_pos_of_node (cs : List PTree) : 1 ≤ (node cs).size := by simp [size]

/-- **Minimality.** If the two bracketings have different counts, the triple
has at least three vertices, and with exactly three it is a triple of corollas
`(C_m, C_n, C_p)` with `m ≠ p`; the smallest is `(L_1, L_1, C_2)` up to reversal. -/
theorem minimal_noassoc (S T U : PTree) (h : Lcount S T U ≠ Rcount S T U) :
    3 ≤ S.size + T.size + U.size ∧
    (S.size + T.size + U.size = 3 → ∃ m n p, S = C m ∧ T = C n ∧ U = C p ∧ m ≠ p) := by
  have hS : S ≠ leaf := fun e => h (by
    have := assoc_of_leaf S T U (Or.inl e); omega)
  have hT : T ≠ leaf := fun e => h (by
    have := assoc_of_leaf S T U (Or.inr (Or.inl e)); omega)
  have hU : U ≠ leaf := fun e => h (by
    have := assoc_of_leaf S T U (Or.inr (Or.inr e)); omega)
  have pos : ∀ X : PTree, X ≠ leaf → 1 ≤ X.size := fun X hX => by
    cases X with
    | leaf => exact absurd rfl hX
    | node cs => exact size_pos_of_node cs
  have a := pos S hS; have b := pos T hT; have c := pos U hU
  refine ⟨by omega, fun h3 => ?_⟩
  obtain ⟨m, eS⟩ := eq_C_of_size_one S (by omega)
  obtain ⟨n, eT⟩ := eq_C_of_size_one T (by omega)
  obtain ⟨p, eU⟩ := eq_C_of_size_one U (by omega)
  refine ⟨m, n, p, eS, eT, eU, fun hmp => h ?_⟩
  rw [eS, eT, eU, hmp]
  exact Lcount_eq_Rcount_self _ _

/-! ## The stump: why openness is needed -/

/-- With the stump `U = C_0` the inequality `|L| ≤ |all|` fails: the map from
iterated shuffles to triple shuffles is not injective. -/
theorem stump_breaks_le : shk [C 1, C 1, C 0] < Lcount (C 1) (C 1) (C 0) := by
  rw [shk_C, Lcount_C]; decide

/-! ## Sanity checks (kernel-free evaluation, only in examples) -/

def L1 : PTree := node [leaf]
def C2 : PTree := node [leaf, leaf]
def St2 : PTree := node [L1, L1]

example : Lcount L1 L1 St2 = 28 ∧ Rcount L1 L1 St2 = 46 ∧ shk [L1, L1, St2] = 46 := by native_decide
example : Lcount St2 L1 C2 = 46 ∧ Rcount St2 L1 C2 = 64 ∧ shk [St2, L1, C2] = 94 := by native_decide
example : Lcount (node [L1]) C2 C2 = 20 ∧ Rcount (node [L1]) C2 C2 = 28 := by native_decide
-- an "accidental" coincidence with S ≇ U: counts agree, shapes do not (see the paper)
example : Lcount (node [L1, leaf]) C2 C2 = 28 ∧ Rcount (node [L1, leaf]) C2 C2 = 28 := by native_decide

/-! ## A self-contained recursion for the left count

`lam2 S T as bs = Σ_{R' ∈ Sh(S,T)} ∏_{A ∈ as} sh°(R',A) · ∏_{B ∈ bs} sh(R',B)`, where
`sh°(R',A)` counts the shuffles of `R'` and `A` whose root is the root of `R'`
(`shRoot`). It is computed without enumerating `Sh(S,T)`:
* a leaf in `bs` is dropped,
* a tree `B = node us` in `bs` either waits for the root of `R'` (moves to `as`)
  or has its root crossed first (is replaced by its inputs `us`),
* when `bs = []` the root of `R'` is crossed: the root of `S` or of `T`, and the
  trees of `as` become free again above each of its inputs.
`|L(S,T,U)| = lam2 S T [] [U]` (`Lcount_eq_lam2`). -/

def shRoot : PTree → PTree → Nat
  | leaf, _ => 0
  | node rs, A => prodList (rs.map fun r => sh r A)

def lam2 : PTree → PTree → List PTree → List PTree → Nat
  | S, T, as, leaf :: bs => lam2 S T as bs
  | S, T, as, node us :: bs => lam2 S T (node us :: as) bs + lam2 S T as (us ++ bs)
  | leaf, leaf, [], [] => 1
  | leaf, leaf, _ :: _, [] => 0
  | leaf, node ts, as, [] => prodList (ts.map fun t => lam2 leaf t [] as)
  | node ss, leaf, as, [] => prodList (ss.map fun s => lam2 s leaf [] as)
  | node ss, node ts, as, [] =>
    prodList (ss.map fun s => lam2 s (node ts) [] as) + prodList (ts.map fun t => lam2 (node ss) t [] as)
termination_by S T _ bs => (S.size + T.size, sumList (bs.map size), bs.length)
decreasing_by
  all_goals simp_wf
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [Prod.lex_def, sumList_append, sumList, size, true_and] at *
  all_goals omega

theorem prodList_map_mul {α : Type} (f g : α → Nat) : ∀ l : List α,
    prodList (l.map fun x => f x * g x) = prodList (l.map f) * prodList (l.map g)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, prodList, prodList_map_mul f g l, Nat.mul_assoc, Nat.mul_left_comm]

theorem prodList_append (a b : List Nat) : prodList (a ++ b) = prodList a * prodList b := by
  induction a with
  | nil => simp [prodList]
  | cons x xs ih => simp [prodList, ih, Nat.mul_assoc]

theorem prodList_swap {α β : Type} (F : α → β → Nat) (rs : List β) : ∀ as : List α,
    prodList (as.map fun a => prodList (rs.map fun r => F a r)) =
      prodList (rs.map fun r => prodList (as.map fun a => F a r))
  | [] => by simp only [List.map_nil, prodList]; exact (prodList_map_one rs).symm
  | a :: as => by
    simp only [List.map_cons, prodList]
    rw [prodList_swap F rs as, ← prodList_map_mul]

theorem sh_node_split (R : PTree) (us : List PTree) :
    sh R (node us) = shRoot R (node us) + prodList (us.map fun u => sh R u) := by
  cases R with
  | leaf =>
    rw [sh.eq_1, shRoot.eq_1, List.map_congr_left fun u _ => sh.eq_1 u, prodList_map_one]
  | node rs => rw [sh.eq_3, shRoot.eq_2]

/-- The value `lam2` is meant to compute. -/
def lamSum (S T : PTree) (as bs : List PTree) : Nat :=
  sumList ((shuffles S T).map fun R => prodList (as.map (shRoot R)) * prodList (bs.map (sh R)))

theorem lamSum_nil (S T : PTree) (bs : List PTree) :
    lamSum S T [] bs = sumList ((shuffles S T).map fun R => prodList (bs.map (sh R))) := by
  simp only [lamSum, List.map_nil, prodList, Nat.one_mul]

theorem shuffles_leaf_right : ∀ S : PTree, shuffles S leaf = [S]
  | leaf => by rw [shuffles.eq_1]
  | node _ => by rw [shuffles.eq_2]

theorem shRoot_node_sum (ss : List PTree) (f : PTree → List PTree) (as : List PTree) :
    sumList (((listProd (ss.map f)).map node).map fun R =>
        prodList (as.map (shRoot R)) * prodList ([].map (sh R))) =
      prodList (ss.map fun s => sumList ((f s).map fun r => prodList (as.map (sh r)))) := by
  have hR : ∀ rs : List PTree, as.map (shRoot (node rs)) =
      as.map fun a => prodList (rs.map fun r => sh r a) := fun _ => rfl
  rw [List.map_map]
  simp only [Function.comp_def, List.map_nil, prodList, Nat.mul_one, hR]
  rw [List.map_congr_left fun rs _ => prodList_swap (fun a r => sh r a) rs as,
    sum_listProd (fun r => prodList (as.map fun a => sh r a)), List.map_map]
  rfl

theorem lam2_eq : ∀ (S T : PTree) (as bs : List PTree), lam2 S T as bs = lamSum S T as bs
  | S, T, as, leaf :: bs => by
    rw [lam2.eq_1, lam2_eq S T as bs]
    unfold lamSum
    congr 1; apply List.map_congr_left; intro R _
    rw [List.map_cons, prodList, sh_leaf_right, Nat.one_mul]
  | S, T, as, node us :: bs => by
    rw [lam2.eq_2, lam2_eq S T (node us :: as) bs, lam2_eq S T as (us ++ bs)]
    unfold lamSum
    rw [← sumList_map_add]
    congr 1; apply List.map_congr_left; intro R _
    simp only [List.map_cons, List.map_append, prodList, prodList_append, sh_node_split R us,
      Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  | leaf, leaf, [], [] => by
    rw [lam2.eq_3]; simp [lamSum, shuffles.eq_1, prodList, sumList]
  | leaf, leaf, a :: as, [] => by
    rw [lam2.eq_4]; simp [lamSum, shuffles.eq_1, shRoot.eq_1, prodList, sumList]
  | leaf, node ts, as, [] => by
    rw [lam2.eq_5]
    simp only [lamSum, shuffles.eq_1, List.map_cons, List.map_nil, prodList, sumList, Nat.mul_one,
      Nat.add_zero]
    show _ = prodList (as.map fun a => prodList (ts.map fun r => sh r a))
    rw [prodList_swap (fun a r => sh r a) ts as]
    congr 1; apply List.map_congr_left; intro t ht
    rw [lam2_eq leaf t [] as, lamSum_nil, shuffles.eq_1]
    simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
  | node ss, leaf, as, [] => by
    rw [lam2.eq_6]
    simp only [lamSum, shuffles.eq_2, List.map_cons, List.map_nil, prodList, sumList, Nat.mul_one,
      Nat.add_zero]
    show _ = prodList (as.map fun a => prodList (ss.map fun r => sh r a))
    rw [prodList_swap (fun a r => sh r a) ss as]
    congr 1; apply List.map_congr_left; intro s hs
    rw [lam2_eq s leaf [] as, lamSum_nil, shuffles_leaf_right]
    simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
  | node ss, node ts, as, [] => by
    rw [lam2.eq_7]
    have e : lamSum (node ss) (node ts) as [] =
        sumList ((((listProd (ss.map fun s => shuffles s (node ts))).map node) ++
          ((listProd (ts.map fun t => shuffles (node ss) t)).map node)).map fun R =>
            prodList (as.map (shRoot R)) * prodList ([].map (sh R))) := by
      rw [lamSum, ← shuffles.eq_3]
    rw [e, List.map_append, sumList_append, shRoot_node_sum, shRoot_node_sum,
      List.map_congr_left fun s _ => (lam2_eq s (node ts) [] as).trans (lamSum_nil _ _ _),
      List.map_congr_left fun t _ => (lam2_eq (node ss) t [] as).trans (lamSum_nil _ _ _)]
termination_by S T _ bs => (S.size + T.size, sumList (bs.map size), bs.length)
decreasing_by
  all_goals simp_wf
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [Prod.lex_def, sumList_append, sumList, size, true_and] at *
  all_goals omega

/-- **A recursion for `|L|` analogous to `shk`**: `|L(S,T,U)| = lam2 S T [] [U]`. -/
theorem Lcount_eq_lam2 (S T U : PTree) : Lcount S T U = lam2 S T [] [U] := by
  rw [lam2_eq, lamSum_nil]
  simp only [Lcount, List.map_cons, List.map_nil, prodList, Nat.mul_one]

/-- The same for the right count: `|R(S,T,U)| = lam2 U T [] [S]`. -/
theorem Rcount_eq_lam2 (S T U : PTree) : Rcount S T U = lam2 U T [] [S] := by
  rw [Rcount_eq_Lcount_rev, Lcount_eq_lam2]

theorem Lam_eq_lam2 (S T : PTree) (us : List PTree) : Lam S T us = lam2 S T [] us := by
  rw [lam2_eq, lamSum_nil]; rfl

example : lam2 (node [L1]) (node [L1]) [] [node [L1, L1]] = Lcount (node [L1]) (node [L1]) (node [L1, L1]) := by
  native_decide


/-! ## ShuffleAssoc2: monotonicity, isolation of coincidences, an infinite family

Everything below is new (the definitions above are copied literally from
`ShuffleAssoc.lean`). -/

theorem one_le_sumList {α : Type} (f : α → Nat) :
    ∀ l : List α, l ≠ [] → (∀ x ∈ l, 1 ≤ f x) → 1 ≤ sumList (l.map f)
  | [], h, _ => absurd rfl h
  | x :: l, _, h => by
    simp only [List.map_cons, sumList]
    have := h x (List.mem_cons_self ..)
    omega

theorem shuffles_ne_nil (S T : PTree) : shuffles S T ≠ [] := by
  intro h
  have h1 := length_shuffles S T
  have h2 := sh_pos S T
  rw [h, List.length_nil] at h1
  omega

/-- `Λ(S,T;∅;ℬ) ≥ 1`. -/
theorem lam2_nil_pos (S T : PTree) (bs : List PTree) : 1 ≤ lam2 S T [] bs := by
  rw [lam2_eq, lamSum_nil]
  exact one_le_sumList _ _ (shuffles_ne_nil S T)
    fun R _ => prodList_pos (sh R) bs fun b _ => sh_pos R b

theorem Lcount_pos (S T U : PTree) : 1 ≤ Lcount S T U := by
  rw [Lcount_eq_lam2]; exact lam2_nil_pos S T [U]

/-- **Monotonicity.** Adding an input `x` to the root of the first tree does not
decrease `lam2` (hence neither `Lcount` nor `Lam`). -/
theorem lam2_mono_cons (x : PTree) (ss : List PTree) :
    ∀ (T : PTree) (as bs : List PTree), lam2 (node ss) T as bs ≤ lam2 (node (x :: ss)) T as bs
  | T, as, leaf :: bs => by
    rw [lam2.eq_1, lam2.eq_1]; exact lam2_mono_cons x ss T as bs
  | T, as, node us :: bs => by
    rw [lam2.eq_2, lam2.eq_2]
    have h1 := lam2_mono_cons x ss T (node us :: as) bs
    have h2 := lam2_mono_cons x ss T as (us ++ bs)
    omega
  | leaf, as, [] => by
    rw [lam2.eq_6, lam2.eq_6, List.map_cons, prodList]
    exact Nat.le_mul_of_pos_left _ (lam2_nil_pos x leaf as)
  | node ts, as, [] => by
    rw [lam2.eq_7, lam2.eq_7, List.map_cons, prodList]
    have h1 : prodList (ss.map fun s => lam2 s (node ts) [] as) ≤
        lam2 x (node ts) [] as * prodList (ss.map fun s => lam2 s (node ts) [] as) :=
      Nat.le_mul_of_pos_left _ (lam2_nil_pos x (node ts) as)
    have h2 : prodList (ts.map fun t => lam2 (node ss) t [] as) ≤
        prodList (ts.map fun t => lam2 (node (x :: ss)) t [] as) :=
      prodList_le_prodList _ _ ts fun t _ => lam2_mono_cons x ss t [] as
    omega
termination_by T _ bs => (T.size, sumList (bs.map size), bs.length)
decreasing_by
  all_goals simp_wf
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [Prod.lex_def, sumList_append, sumList, size, true_and] at *
  all_goals omega

theorem Lcount_mono_cons (x : PTree) (ss : List PTree) (T U : PTree) :
    Lcount (node ss) T U ≤ Lcount (node (x :: ss)) T U := by
  rw [Lcount_eq_lam2, Lcount_eq_lam2]; exact lam2_mono_cons x ss T [] [U]

theorem Lam_mono_cons (x : PTree) (ss : List PTree) (T : PTree) (us : List PTree) :
    Lam (node ss) T us ≤ Lam (node (x :: ss)) T us := by
  rw [Lam_eq_lam2, Lam_eq_lam2]; exact lam2_mono_cons x ss T [] us

/-- **Strict growth.** If `T, U ≠ η`, adding a leaf to the root of `S` strictly
increases the left count (the first term of `Lcount_rec` gains the factor
`sh(T,U) ≥ 2`). -/
theorem Lcount_lt_cons_leaf (ss ts us : List PTree) :
    Lcount (node ss) (node ts) (node us) < Lcount (node (leaf :: ss)) (node ts) (node us) := by
  rw [Lcount_rec, Lcount_rec, List.map_cons, prodList, Lcount_leaf_left]
  have h2 := two_le_sh ts us
  have hP : 0 < prodList (ss.map fun s => Lcount s (node ts) (node us)) :=
    prodList_pos _ ss fun s _ => Lcount_pos s (node ts) (node us)
  have h3 : 2 * prodList (ss.map fun s => Lcount s (node ts) (node us)) ≤
      sh (node ts) (node us) * prodList (ss.map fun s => Lcount s (node ts) (node us)) :=
    Nat.mul_le_mul_right _ h2
  have h4 : prodList (ts.map fun t => Lcount (node ss) t (node us)) ≤
      prodList (ts.map fun t => Lcount (node (leaf :: ss)) t (node us)) :=
    prodList_le_prodList _ _ ts fun t _ => Lcount_mono_cons leaf ss t (node us)
  have h5 := Lam_mono_cons leaf ss (node ts) us
  omega

/-- `S` with `j` extra leaves at the root. -/
def addLeaves (j : Nat) (ss : List PTree) : PTree := node (List.replicate j leaf ++ ss)

theorem C_eq_addLeaves (m : Nat) : C m = addLeaves m [] := by
  simp only [C, addLeaves, List.append_nil]

theorem Lcount_addLeaves_lt_succ (j : Nat) (ss ts us : List PTree) :
    Lcount (addLeaves j ss) (node ts) (node us) <
      Lcount (addLeaves (j + 1) ss) (node ts) (node us) := by
  unfold addLeaves; rw [List.replicate_succ, List.cons_append]
  exact Lcount_lt_cons_leaf _ ts us

theorem Lcount_addLeaves_lt (ss ts us : List PTree) : ∀ j d : Nat,
    Lcount (addLeaves j ss) (node ts) (node us) <
      Lcount (addLeaves (j + d + 1) ss) (node ts) (node us)
  | j, 0 => Lcount_addLeaves_lt_succ j ss ts us
  | j, d + 1 => Nat.lt_trans (Lcount_addLeaves_lt ss ts us j d)
      (by have := Lcount_addLeaves_lt_succ (j + d + 1) ss ts us
          rwa [show j + (d + 1) + 1 = j + d + 1 + 1 by omega])

/-- **`j ↦ |L(addLeaves j ss, T, U)|` is injective** for `T, U ≠ η`. -/
theorem Lcount_addLeaves_inj (ss ts us : List PTree) {j j' : Nat}
    (h : Lcount (addLeaves j ss) (node ts) (node us) =
      Lcount (addLeaves j' ss) (node ts) (node us)) : j = j' := by
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := Lcount_addLeaves_lt ss ts us j (j' - j - 1)
    rw [show j + (j' - j - 1) + 1 = j' by omega] at this; omega
  · exact hj
  · have := Lcount_addLeaves_lt ss ts us j' (j - j' - 1)
    rw [show j' + (j - j' - 1) + 1 = j by omega] at this; omega

theorem Lcount_C_inj (ts us : List PTree) {m m' : Nat}
    (h : Lcount (C m) (node ts) (node us) = Lcount (C m') (node ts) (node us)) : m = m' := by
  rw [C_eq_addLeaves, C_eq_addLeaves] at h; exact Lcount_addLeaves_inj [] ts us h

theorem prune_addLeaves (j : Nat) (ss : List PTree) :
    prune (addLeaves j ss) = prune (node ss) := by
  unfold addLeaves; rw [prune.eq_2, prune.eq_2]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, List.filterMap_cons_none (by rw [prune.eq_1])]
    exact ih

/-- **Isolation in the root arity of `S`.** For `T, U ≠ η` and a fixed list
`ss` of inputs, at most one `j` makes the two bracketings of
`(addLeaves j ss, T, U)` have the same count: `|R|` does not depend on `j`
(it only sees `V(S)`), `|L|` is strictly increasing in `j`. -/
theorem assoc_addLeaves_unique (ss ts us : List PTree) {j j' : Nat}
    (hj : Lcount (addLeaves j ss) (node ts) (node us) = Rcount (addLeaves j ss) (node ts) (node us))
    (hj' : Lcount (addLeaves j' ss) (node ts) (node us) =
      Rcount (addLeaves j' ss) (node ts) (node us)) : j = j' := by
  apply Lcount_addLeaves_inj ss ts us
  rw [hj, hj', Rcount_prune _ (node ss) _ _ (prune_addLeaves j ss),
    Rcount_prune _ (node ss) _ _ (prune_addLeaves j' ss)]

/-- **Isolation in the corolla `U = C_p`.** For `S, T ≠ η` at most one `p`
satisfies `|L(S,T,C_p)| = |R(S,T,C_p)|`: the left count does not depend on `p`
(`Lcount_C_right`) and the right one is strictly increasing in `p`. -/
theorem assoc_C_right_unique (ss ts : List PTree) {p q : Nat}
    (hp : Lcount (node ss) (node ts) (C p) = Rcount (node ss) (node ts) (C p))
    (hq : Lcount (node ss) (node ts) (C q) = Rcount (node ss) (node ts) (C q)) : p = q := by
  rw [Rcount_eq_Lcount_rev] at hp hq
  apply Lcount_C_inj ts ss
  rw [← hp, ← hq, Lcount_C_right, Lcount_C_right]

/-- The same for a corolla `S = C_m` on the left. -/
theorem assoc_C_left_unique (ts us : List PTree) {m m' : Nat}
    (hm : Lcount (C m) (node ts) (node us) = Rcount (C m) (node ts) (node us))
    (hm' : Lcount (C m') (node ts) (node us) = Rcount (C m') (node ts) (node us)) : m = m' := by
  simp only [C_eq_addLeaves] at hm hm'
  exact assoc_addLeaves_unique [] ts us hm hm'

/-- **Two corollas outside, any `T ≠ η` in the middle:** the two bracketings of
`(C_m, T, C_p)` have the same count iff `m = p`. Generalises
`C_Lcount_eq_Rcount_iff` (the case `T = C_n`). -/
theorem CTC_assoc_iff (m p : Nat) (ts : List PTree) :
    Lcount (C m) (node ts) (C p) = Rcount (C m) (node ts) (C p) ↔ m = p := by
  constructor
  · intro h
    rw [Rcount_eq_Lcount_rev, Lcount_C_right, Lcount_C_right,
      ← Lcount_C_right (C m) (node ts) 1, ← Lcount_C_right (C p) (node ts) 1] at h
    exact Lcount_C_inj ts [leaf] h
  · rintro rfl; exact Lcount_eq_Rcount_self _ _

/-! ### An infinite family of non-trivial coincidences

`S_k = C_2[L_k, η]`, `T = U = C_2`: `|L| = |R|` for every `k`
(`= 2·Σ_{i ≤ k+2} i²`), although `S_k ≇ U` and `S_k` is not linear for `k ≥ 1`.
Here `Lk k` is the linear tree with `k` vertices (`Lk 0 = η`). -/

def Lk : Nat → PTree
  | 0 => leaf
  | k + 1 => node [Lk k]

def Sk (k : Nat) : PTree := node [Lk k, leaf]

theorem Lk_succ (k : Nat) : Lk (k + 1) = node [Lk k] := rfl
theorem Lk_zero : Lk 0 = leaf := rfl

/-- `C_2[C_2, C_2]`, the shape of both shuffles of `C_2` and `C_2`. -/
def B2 : PTree := node [C 2, C 2]

theorem C2_eq : C 2 = node [leaf, leaf] := rfl
theorem C1_eq : C 1 = node [leaf] := rfl

theorem sh_C2_Lk : ∀ k : Nat, sh (C 2) (Lk k) = k + 1
  | 0 => by rw [Lk_zero, C2_eq, sh.eq_2]
  | k + 1 => by
    rw [Lk_succ, C2_eq, sh.eq_3]
    simp only [List.map_cons, List.map_nil, prodList, sh.eq_1]
    rw [← C2_eq, sh_C2_Lk k]; omega

theorem sh_Lk_C1 : ∀ k : Nat, sh (Lk k) (C 1) = k + 1
  | 0 => by rw [Lk_zero, sh.eq_1]
  | k + 1 => by
    rw [Lk_succ, C1_eq, sh.eq_3]
    simp only [List.map_cons, List.map_nil, prodList, sh_leaf_right]
    rw [← C1_eq, sh_Lk_C1 k]; omega

theorem sh_Lk_C2 (k : Nat) : sh (Lk k) (C 2) = k + 1 := by rw [sh_comm, sh_C2_Lk]

theorem sh_Sk_C1 (k : Nat) : sh (Sk k) (C 1) = k + 2 := by
  rw [Sk, C1_eq, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, sh.eq_1, sh_leaf_right]
  rw [← C1_eq, sh_Lk_C1]; omega

theorem sh_Sk_C2 (k : Nat) : sh (Sk k) (C 2) = k + 2 := by
  rw [Sk, C2_eq, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, sh.eq_1, sh_leaf_right]
  rw [← C2_eq, sh_Lk_C2]; omega

theorem sh_C2_Sk (k : Nat) : sh (C 2) (Sk k) = k + 2 := by rw [sh_comm, sh_Sk_C2]

theorem sh_B2_Lk_succ (k : Nat) :
    sh B2 (Lk (k + 1)) = (k + 2) * (k + 2) + sh B2 (Lk k) := by
  rw [B2, Lk_succ, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [← Lk_succ, sh_C2_Lk]

theorem sh_B2_Sk (k : Nat) : sh B2 (Sk k) = (k + 2) * (k + 2) + sh B2 (Lk k) := by
  rw [B2, Sk, sh.eq_3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, sh_leaf_right]
  rw [← Sk, sh_C2_Sk, ← B2]

theorem shk_Lk_C2_C1_zero : shk [Lk 0, C 2, C 1] = 2 := by
  rw [Lk_zero, shk_leaf_first, sh_C_C]

theorem shk_Lk_C2_C1_succ (k : Nat) :
    shk [Lk (k + 1), C 2, C 1] = shk [Lk k, C 2, C 1] + (k + 2) * (k + 2) + (k + 2) := by
  rw [Lk_succ, C2_eq, C1_eq, shk_rec3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [shk_leaf_mid, shk_leaf_last, ← Lk_succ, ← C1_eq, ← C2_eq, sh_Lk_C1, sh_Lk_C2]

theorem shk_Sk_C2_C1 (k : Nat) :
    shk [Sk k, C 2, C 1] = 2 * shk [Lk k, C 2, C 1] + (k + 2) * (k + 2) + (k + 2) := by
  rw [Sk, C2_eq, C1_eq, shk_rec3]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [shk_leaf_first, shk_leaf_mid, shk_leaf_last, ← Sk, ← C1_eq, ← C2_eq, sh_C_C, sh_Sk_C1,
    sh_Sk_C2]
  omega

theorem family_key : ∀ k : Nat,
    2 * sh B2 (Lk k) + (k + 2) * (k + 2) = 2 * shk [Lk k, C 2, C 1] + (k + 2)
  | 0 => by
    rw [shk_Lk_C2_C1_zero, Lk_zero, sh_leaf_right]
  | k + 1 => by
    have ih := family_key k
    rw [sh_B2_Lk_succ, shk_Lk_C2_C1_succ]
    have e : (k + 1 + 2) * (k + 1 + 2) = (k + 2) * (k + 2) + 2 * (k + 2) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega

theorem Rcount_Sk (k : Nat) : Rcount (Sk k) (C 2) (C 2) = 2 * sh B2 (Sk k) := by
  rw [Rcount_eq_Lcount_rev]
  unfold Lcount
  rw [shuffles_C_C]
  simp only [List.map_cons, List.map_nil, sumList]
  show sh B2 (Sk k) + (sh B2 (Sk k) + 0) = 2 * sh B2 (Sk k)
  omega

/-- **The infinite family:** `|L(S_k, C_2, C_2)| = |R(S_k, C_2, C_2)|` for all `k`. -/
theorem assoc_family (k : Nat) : Lcount (Sk k) (C 2) (C 2) = Rcount (Sk k) (C 2) (C 2) := by
  rw [Rcount_Sk, Lcount_C_right, shk_Sk_C2_C1, sh_B2_Sk]
  have := family_key k
  omega

/-- `Σ_{i=1}^n i²`. -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

theorem sh_B2_Lk : ∀ k : Nat, sh B2 (Lk k) = sumSq (k + 1)
  | 0 => by rw [Lk_zero, sh_leaf_right]; rfl
  | k + 1 => by rw [sh_B2_Lk_succ, sh_B2_Lk k, sumSq.eq_2 (k + 1), show k + 1 + 1 = k + 2 by omega]; omega

/-- The common value is `2·Σ_{i=1}^{k+2} i²` (`= (k+2)(k+3)(2k+5)/3`). -/
theorem assoc_family_value (k : Nat) : Rcount (Sk k) (C 2) (C 2) = 2 * sumSq (k + 2) := by
  rw [Rcount_Sk, sh_B2_Sk, sh_B2_Lk, sumSq.eq_2 (k + 1), show k + 1 + 1 = k + 2 by omega]; omega

/-- `S_k` is neither `U = C_2` nor linear for `k ≥ 1` (so the coincidence is not
one of the trivial ones). -/
theorem Sk_ne_C2 (k : Nat) (hk : 1 ≤ k) : Sk k ≠ C 2 ∧ ¬ IsLin (Sk k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  constructor
  · intro h; rw [Sk, C2_eq, Lk_succ] at h; cases h
  · intro h; rw [Sk, IsLin] at h; simp at h

example : Lcount (Sk 1) (C 2) (C 2) = 28 ∧ Lcount (Sk 5) (C 2) (C 2) = 280 := by native_decide
example : Lcount (node [leaf, leaf]) (node [leaf]) (node [node [node [node [leaf, leaf], leaf]], leaf])
    = 70 ∧ Rcount (node [leaf, leaf]) (node [leaf]) (node [node [node [node [leaf, leaf], leaf]], leaf])
    = 70 := by native_decide

end PTree
end Tree
