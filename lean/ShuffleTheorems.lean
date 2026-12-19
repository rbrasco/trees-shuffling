/-!
# Shuffles of trees: exponential bounds and k-fold shuffles (Lean 4 core, no Mathlib)

Companion to `ShuffleCount.lean`, which proves symmetry, the binomial formula
for linear trees, the two-star formula and `sh(S, L_1) = 1 + ∏ sh(S_i, L_1)`.
This file is self-contained (same conventions: a tree is its vertex poset,
`node cs` a vertex with children `cs`, bare leaf edges omitted).

Proved here:
* `sh_le_two_pow`  sh(S,T) ≤ 2^(|V(S)|·|V(T)|),
* `two_pow_le_sh`  2^(w(S)·w(T)) ≤ sh(S,T), w = number of maximal vertices,
* `shk_pair`       the k-fold shuffle recursion restricted to k = 2 is the
                   thesis recursion with η (`PTree.sh`, on trees with leaves),
* `sh_prune`       leaf edges never change the binary count: `PTree.sh S T`
                   equals `sh` of the pruned trees. For k ≥ 3 this fails, which
                   is why `shk` lives on `PTree`.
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
theorem prodList_le_two_pow {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ 2 ^ g x) →
      prodList (l.map f) ≤ 2 ^ sumList (l.map g)
  | [], _ => by simp [prodList, sumList]
  | x :: xs, h => by
    simp only [List.map, prodList, sumList, Nat.pow_add]
    exact Nat.mul_le_mul (h x (List.Mem.head _))
      (prodList_le_two_pow f g xs fun y hy => h y (List.Mem.tail _ hy))

theorem two_pow_le_prodList {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, 2 ^ g x ≤ f x) →
      2 ^ sumList (l.map g) ≤ prodList (l.map f)
  | [], _ => by simp [prodList, sumList]
  | x :: xs, h => by
    simp only [List.map, prodList, sumList, Nat.pow_add]
    exact Nat.mul_le_mul (h x (List.Mem.head _))
      (two_pow_le_prodList f g xs fun y hy => h y (List.Mem.tail _ hy))

theorem sumList_map_mul_right (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => f x * k) = sumList (l.map f) * k
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_right f k xs, Nat.add_mul]

theorem sumList_map_mul_left (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_left f k xs, Nat.mul_add]

/-- **sh(S,T) ≤ 2^(|V(S)|·|V(T)|)**. -/
theorem sh_le_two_pow : ∀ (S T : Tree), sh S T ≤ 2 ^ (S.size * T.size)
  | node ss, node ts => by
    rw [sh.eq_1]
    have hA : prodList (ss.map fun s => sh s (node ts))
        ≤ 2 ^ sumList (ss.map fun s => s.size * (node ts).size) :=
      prodList_le_two_pow _ _ ss fun s _ => sh_le_two_pow s (node ts)
    have hB : prodList (ts.map fun t => sh (node ss) t)
        ≤ 2 ^ sumList (ts.map fun t => (node ss).size * t.size) :=
      prodList_le_two_pow _ _ ts fun t _ => sh_le_two_pow (node ss) t
    rw [sumList_map_mul_right] at hA
    rw [sumList_map_mul_left] at hB
    simp only [size] at hA hB ⊢
    generalize sumList (ss.map size) = p at *
    generalize sumList (ts.map size) = q at *
    have e : (1 + p) * (1 + q) = (p + q + p * q) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [e, Nat.pow_succ]
    have hA' : p * (1 + q) ≤ p + q + p * q := by rw [Nat.mul_add]; omega
    have hB' : (1 + p) * q ≤ p + q + p * q := by rw [Nat.add_mul]; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hA'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hB'
    omega
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- Number of maximal vertices (leaves of the tree with bare edges removed). -/
def width : Tree → Nat
  | node [] => 1
  | node (c :: cs) => width c + sumList (cs.map width)

theorem width_cons (c : Tree) (cs : List Tree) :
    width (node (c :: cs)) = sumList ((c :: cs).map width) := by
  simp [width, sumList]

/-- **2^(w(S)·w(T)) ≤ sh(S,T)**. -/
theorem two_pow_le_sh : ∀ (S T : Tree), 2 ^ (S.width * T.width) ≤ sh S T
  | node ss, node ts => by
    rw [sh.eq_1]
    have hA : 2 ^ sumList (ss.map fun s => s.width * (node ts).width)
        ≤ prodList (ss.map fun s => sh s (node ts)) :=
      two_pow_le_prodList _ _ ss fun s _ => two_pow_le_sh s (node ts)
    have hB : 2 ^ sumList (ts.map fun t => (node ss).width * t.width)
        ≤ prodList (ts.map fun t => sh (node ss) t) :=
      two_pow_le_prodList _ _ ts fun t _ => two_pow_le_sh (node ss) t
    rw [sumList_map_mul_right] at hA
    rw [sumList_map_mul_left] at hB
    cases ss with
    | cons s ss' =>
      rw [← width_cons] at hA
      omega
    | nil =>
      cases ts with
      | cons t ts' =>
        rw [← width_cons] at hB
        omega
      | nil => simp [width, prodList]
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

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

/-! ## Sanity values (evaluated, not proved) -/

def L1 : PTree := node [leaf]
def C2 : PTree := node [leaf, leaf]

#eval sh (node [L1]) (node [L1])                    -- README example: 6
#eval sh (node [L1]) (node [L1, L1])                -- Hoffbeck–Moerdijk Ex. 1.6: 14
#eval shk [L1, L1, C2]                              -- 8: the leaves of C2 matter
#eval shk [L1, L1, L1]                              -- 3! = 6
#eval shk [node [L1], node [L1], node [L1]]         -- 6!/(2!2!2!) = 90

end PTree
end Tree
