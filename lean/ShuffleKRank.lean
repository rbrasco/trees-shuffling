/-!
# A q-analogue of the k-fold shuffle recursion (Lean 4 core, no Mathlib)

Companion to `ShuffleTheorems.lean` (trees with leaves `PTree`, the k-fold
count `shk`) and `ShuffleRank.lean` (the rank polynomial `rankPoly` of the
lattice of shuffles of two trees). This file is self-contained: the
definitions below are copied literally from those two files.

Polynomials are coefficient lists (`List Nat`, coefficient of `q^k` at index
`k`). For a weight `w : List PTree → Nat` (evaluated on the list of non-unit
trees passed over), `shkq w ts` is the q-analogue of the k-fold recursion

    F(S_1,…,S_k) = Σ_i q^{w(S_1,…,S_{i-1})} ∏_{c input of S_i} F(S_1,…,c,…,S_k).

Two weights matter (see `latex/extensiones/borradores/krank.tex`):
* `invW`  = total number of vertices of the earlier trees: `shkq invW` is the
  generating function of the inversion statistic;
* `kapW`  = Σ_l |V(S_l)|·∏_{l'<l} (#leaves of S_{l'}): `shkq kapW` is the rank
  generating function of the exchange order whenever that order is graded.

Proved here:
* `sum_shkq`           for every weight, evaluation at q = 1 is `shk`;
* `shkq_pair`          for any weight with w [] = 0 and w [S] = |V(S)|
                       (both `invW` and `kapW`), two trees give the PTree
                       version `rankPolyP` of the rank polynomial;
* `rankPolyP_prune`    `rankPolyP S T` is `rankPoly` of the pruned trees
                       (so for k = 2 we recover `rankPoly`, Prop. qrec);
* `coeff0_shkq_invW`, `coeff0_shkq_kapW`  the constant coefficient is 1
                       (a unique shuffle of statistic 0);
* `invW_eq_kapW_lin`, `shkq_kapW_lin`  on linear trees the two weights, and
                       the two polynomials, coincide;
* `shkq_lin_pair`      two linear trees: the Gaussian binomial (exact lists);
* `shkq_lin_multinomial` (`ev_shkq_lin`)  for linear trees, `shkq invW`
                       evaluated at any natural x is the q-multinomial
                       ∏_i [n_1+…+n_i choose n_i]_x.
Not formalised: k-fold shuffles as trees, the identification of `shkq` with
the distribution of the statistics, the exchange order and its grading
criterion, the two-variable inversion law.
-/

inductive Tree where
  | node : List Tree → Tree

namespace Tree

/-! ## Trees, sizes and the shuffle count (as in `ShuffleTheorems.lean`) -/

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
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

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

theorem polyAdd_cons_right_ne_nil : ∀ (p : List Nat) (b : Nat) (q : List Nat),
    polyAdd p (b :: q) ≠ []
  | [], _, _ => List.cons_ne_nil _ _
  | _ :: _, _, _ => List.cons_ne_nil _ _

theorem polyMul_ne_nil : ∀ (p q : List Nat), p ≠ [] → polyMul p q ≠ []
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => polyAdd_cons_right_ne_nil _ _ _

theorem polyProd_ne_nil : ∀ ps : List (List Nat), (∀ p ∈ ps, p ≠ []) → polyProd ps ≠ []
  | [], _ => List.cons_ne_nil _ _
  | p :: _, h => polyMul_ne_nil _ _ (h p (List.Mem.head _))

/-! ## Small polynomial facts -/

theorem polyAdd_ne_nil_left : ∀ (p q : List Nat), p ≠ [] → polyAdd p q ≠ []
  | [], _, h => absurd rfl h
  | _ :: _, [], _ => List.cons_ne_nil _ _
  | _ :: _, _ :: _, _ => List.cons_ne_nil _ _

theorem shiftBy_zero (p : List Nat) : shiftBy 0 p = p := by simp [shiftBy]

theorem polyMul_one_left : ∀ p : List Nat, p ≠ [] → polyMul [1] p = p
  | [], h => absurd rfl h
  | a :: p, _ => by
    simp only [polyMul, List.map_cons, Nat.one_mul, polyAdd, Nat.add_zero]
    congr 1
    induction p with
    | nil => rfl
    | cons b p _ => simp [polyAdd]

theorem polyMul_one_right : ∀ p : List Nat, polyMul p [1] = p
  | [] => rfl
  | a :: p => by
    simp only [polyMul, List.map_cons, List.map_nil, Nat.mul_one, polyAdd, Nat.add_zero,
      polyMul_one_right p]

theorem polyProd_map_one {α : Type} : ∀ l : List α, polyProd (l.map fun _ => [1]) = [1]
  | [] => rfl
  | _ :: l => by
    simp only [List.map_cons, polyProd, polyProd_map_one l]; rfl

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


/-- Remove the leaf edges, keeping the vertex poset; η becomes `none`. -/
def prune : PTree → Option Tree
  | leaf => none
  | node cs => some (Tree.node (cs.filterMap prune))

/-! ## k-fold shuffles (copied from `ShuffleTheorems.lean`)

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

/-! ## The q-analogue of the k-fold recursion

`shkq w ts` mirrors `shk`/`shkAux` literally; choosing the root among `todo`
after passing over the (non-unit) trees `done` contributes the factor
`q^(w done)`. -/

/-- Number of leaves (bare edges) of a tree; η has one. -/
def leaves : PTree → Nat
  | leaf => 1
  | node cs => sumList (cs.map leaves)

/-- The inversion weight: vertices of the earlier trees. -/
def invW (done : List PTree) : Nat := total done

/-- The rank weight: `Σ_l |V(S_l)| · ∏_{l'<l} leaves(S_l')`, the number of
vertices of the minimal shuffle of `done` (copies counted). -/
def kapW : List PTree → Nat
  | [] => 0
  | t :: ts => t.size + leaves t * kapW ts

mutual
def shkq (w : List PTree → Nat) : List PTree → List Nat
  | [] => [1]
  | leaf :: ts => shkq w ts
  | node cs :: ts => shkqAux w [] (node cs :: ts)
termination_by ts => (total ts, ts.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, total, List.map, sumList, size]
  all_goals omega

def shkqAux (w : List PTree → Nat) : List PTree → List PTree → List Nat
  | _, [] => []
  | done, leaf :: todo => shkqAux w done todo
  | done, node cs :: todo =>
    polyAdd (shiftBy (w done) (polyProd (cs.map fun c => shkq w (done ++ c :: todo))))
      (shkqAux w (done ++ [node cs]) todo)
termination_by done todo => (total done + total todo, todo.length)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def]
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [total, List.map_append, List.map_cons, List.map_nil, sumList_append,
    sumList, size] at *
  all_goals omega
end

/-! ## Evaluation at q = 1 -/

mutual
/-- **For every weight, evaluating at q = 1 gives the number of k-fold shuffles.** -/
theorem sum_shkq (w : List PTree → Nat) : ∀ ts : List PTree, sumList (shkq w ts) = shk ts
  | [] => by rw [shkq.eq_1, shk.eq_1]; rfl
  | leaf :: ts => by rw [shkq.eq_2, shk.eq_2]; exact sum_shkq w ts
  | node cs :: ts => by rw [shkq.eq_3, shk.eq_3]; exact sum_shkqAux w [] (node cs :: ts)
termination_by ts => (total ts, ts.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, total, List.map, sumList, size]
  all_goals omega

theorem sum_shkqAux (w : List PTree → Nat) :
    ∀ done todo : List PTree, sumList (shkqAux w done todo) = shkAux done todo
  | _, [] => by rw [shkqAux.eq_1, shkAux.eq_1]; rfl
  | done, leaf :: todo => by
    rw [shkqAux.eq_2, shkAux.eq_2]; exact sum_shkqAux w done todo
  | done, node cs :: todo => by
    rw [shkqAux.eq_3, shkAux.eq_3, sumList_polyAdd, sumList_shiftBy, sumList_polyProd,
      List.map_map, sum_shkqAux w (done ++ [node cs]) todo]
    have h : cs.map (sumList ∘ fun c => shkq w (done ++ c :: todo)) =
        cs.map (fun c => shk (done ++ c :: todo)) :=
      List.map_congr_left fun c _ => by
        show sumList (shkq w (done ++ c :: todo)) = _
        exact sum_shkq w (done ++ c :: todo)
    rw [h]
termination_by done todo => (total done + total todo, todo.length)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def]
  all_goals (try have := size_lt_of_mem ‹_›)
  all_goals simp only [total, List.map_append, List.map_cons, List.map_nil, sumList_append,
    sumList, size] at *
  all_goals omega
end

theorem polySum_shkq (w : List PTree → Nat) (ts : List PTree) :
    polySum (shkq w ts) = shk ts := sum_shkq w ts

/-! ## Two trees: the rank polynomial -/

/-- The rank polynomial on trees with leaves (`rankPoly` with η). -/
def rankPolyP : PTree → PTree → List Nat
  | leaf, _ => [1]
  | node _, leaf => [1]
  | node ss, node ts =>
    polyAdd (polyProd (ss.map fun s => rankPolyP s (node ts)))
            (shiftBy (node ss).size (polyProd (ts.map fun t => rankPolyP (node ss) t)))
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

theorem rankPolyP_leaf_right : ∀ c : PTree, rankPolyP c leaf = [1]
  | leaf => by rw [rankPolyP.eq_1]
  | node _ => by rw [rankPolyP.eq_2]

theorem shkq_single (w : List PTree → Nat) (h0 : w [] = 0) : ∀ T : PTree, shkq w [T] = [1]
  | leaf => by rw [shkq.eq_2, shkq.eq_1]
  | node cs => by
    rw [shkq.eq_3, shkqAux.eq_3, shkqAux.eq_1]
    simp only [List.nil_append, h0, shiftBy_zero, polyAdd_nil_right]
    have : cs.map (fun c => shkq w [c]) = cs.map (fun _ => [1]) :=
      List.map_congr_left fun c _ => shkq_single w h0 c
    rw [this, polyProd_map_one]
termination_by T => T.size
decreasing_by
  simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- **For k = 2 the q-recursion is the rank recursion (Prop. qrec)**, for any
weight with `w [] = 0` and `w [S] = |V(S)|`. -/
theorem shkq_pair (w : List PTree → Nat) (h0 : w [] = 0)
    (h1 : ∀ cs : List PTree, w [node cs] = (node cs).size) :
    ∀ S T : PTree, shkq w [S, T] = rankPolyP S T
  | leaf, T => by rw [shkq.eq_2, shkq_single w h0, rankPolyP.eq_1]
  | node ss, leaf => by
    rw [shkq.eq_3, shkqAux.eq_3, shkqAux.eq_2, shkqAux.eq_1, rankPolyP.eq_2]
    simp only [List.nil_append, h0, shiftBy_zero, polyAdd_nil_right]
    have : ss.map (fun c => shkq w [c, leaf]) = ss.map (fun _ => [1]) :=
      List.map_congr_left fun c _ => by rw [shkq_pair w h0 h1 c leaf, rankPolyP_leaf_right]
    rw [this, polyProd_map_one]
  | node ss, node ts => by
    rw [rankPolyP.eq_3, shkq.eq_3, shkqAux.eq_3, shkqAux.eq_3, shkqAux.eq_1]
    simp only [List.nil_append, List.singleton_append, h0, h1, shiftBy_zero, polyAdd_nil_right]
    have e1 : ss.map (fun c => shkq w [c, node ts]) = ss.map (fun s => rankPolyP s (node ts)) :=
      List.map_congr_left fun c _ => shkq_pair w h0 h1 c (node ts)
    have e2 : ts.map (fun c => shkq w [node ss, c]) = ts.map (fun t => rankPolyP (node ss) t) :=
      List.map_congr_left fun c _ => shkq_pair w h0 h1 (node ss) c
    rw [e1, e2]
termination_by S T => S.size + T.size
decreasing_by
  all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem invW_nil : invW [] = 0 := rfl

theorem invW_single (cs : List PTree) : invW [node cs] = (node cs).size := by
  simp [invW, total, sumList]

theorem kapW_nil : kapW [] = 0 := rfl

theorem kapW_single (cs : List PTree) : kapW [node cs] = (node cs).size := by
  simp [kapW]

/-! ## Pruning the leaves: back to `rankPoly` on vertex posets -/

def rankPolyO : Option Tree → Option Tree → List Nat
  | none, _ => [1]
  | some _, none => [1]
  | some S, some T => rankPoly S T

theorem rankPoly_ne_nil : ∀ S T : Tree, rankPoly S T ≠ []
  | Tree.node ss, Tree.node ts => by
    rw [rankPoly.eq_1]
    apply polyAdd_ne_nil_left
    apply polyProd_ne_nil
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    exact rankPoly_ne_nil s (Tree.node ts)
termination_by S T => S.size + T.size
decreasing_by
  simp_wf; have := Tree.size_lt_of_mem hs; simp [Tree.size] at *; omega

theorem sumList_size_prune : ∀ l : List PTree,
    sumList ((l.filterMap prune).map Tree.size) = sumList (l.map size)
  | [] => rfl
  | leaf :: l => by
    rw [List.filterMap_cons_none (by rw [prune.eq_1]), sumList_size_prune l]
    simp [size, sumList]
  | node cs :: l => by
    rw [List.filterMap_cons_some (by rw [prune.eq_2]), List.map_cons, List.map_cons, sumList,
      sumList, sumList_size_prune l, Tree.size, sumList_size_prune cs, size]

theorem size_prune (cs : List PTree) :
    (Tree.node (cs.filterMap prune)).size = (node cs).size := by
  rw [Tree.size, sumList_size_prune, size]

theorem polyProd_prune_left (X : Tree) :
    ∀ l : List PTree,
      polyProd (l.map fun s => rankPolyO (prune s) (some X)) =
        polyProd ((l.filterMap prune).map fun s' => rankPoly s' X)
  | [] => rfl
  | leaf :: l => by
    rw [List.map_cons, List.filterMap_cons_none (by rw [prune.eq_1]), prune.eq_1, rankPolyO.eq_1,
      polyProd, polyProd_prune_left X l, polyMul_one_left]
    apply polyProd_ne_nil
    intro p hp
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
    exact rankPoly_ne_nil s X
  | node cs :: l => by
    rw [List.map_cons, List.filterMap_cons_some (by rw [prune.eq_2]), prune.eq_2, rankPolyO.eq_3,
      List.map_cons, polyProd, polyProd, polyProd_prune_left X l]

theorem polyProd_prune_right (X : Tree) :
    ∀ l : List PTree,
      polyProd (l.map fun t => rankPolyO (some X) (prune t)) =
        polyProd ((l.filterMap prune).map fun t' => rankPoly X t')
  | [] => rfl
  | leaf :: l => by
    rw [List.map_cons, List.filterMap_cons_none (by rw [prune.eq_1]), prune.eq_1, rankPolyO.eq_2,
      polyProd, polyProd_prune_right X l, polyMul_one_left]
    apply polyProd_ne_nil
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact rankPoly_ne_nil X t
  | node cs :: l => by
    rw [List.map_cons, List.filterMap_cons_some (by rw [prune.eq_2]), prune.eq_2, rankPolyO.eq_3,
      List.map_cons, polyProd, polyProd, polyProd_prune_right X l]

/-- **Leaf edges do not change the rank polynomial of two trees.** -/
theorem rankPolyP_prune : ∀ S T : PTree, rankPolyP S T = rankPolyO (prune S) (prune T)
  | leaf, _ => by rw [rankPolyP.eq_1, prune.eq_1, rankPolyO.eq_1]
  | node _, leaf => by rw [rankPolyP.eq_2, prune.eq_1, prune.eq_2, rankPolyO.eq_2]
  | node ss, node ts => by
    rw [rankPolyP.eq_3, prune.eq_2, prune.eq_2, rankPolyO.eq_3, rankPoly.eq_1, size_prune]
    have h1 : ss.map (fun s => rankPolyP s (node ts)) =
        ss.map (fun s => rankPolyO (prune s) (some (Tree.node (ts.filterMap prune)))) :=
      List.map_congr_left fun s _ => by rw [rankPolyP_prune s (node ts), prune.eq_2]
    have h2 : ts.map (fun t => rankPolyP (node ss) t) =
        ts.map (fun t => rankPolyO (some (Tree.node (ss.filterMap prune))) (prune t)) :=
      List.map_congr_left fun t _ => by rw [rankPolyP_prune (node ss) t, prune.eq_2]
    rw [h1, h2, polyProd_prune_left, polyProd_prune_right]
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- **k = 2, inversion weight: the k-fold q-polynomial of two trees is the rank
polynomial `rankPoly` of their vertex posets** (with `[1]` if one is η). -/
theorem shkq_invW_pair (S T : PTree) :
    shkq invW [S, T] = rankPolyO (prune S) (prune T) := by
  rw [shkq_pair invW invW_nil invW_single, rankPolyP_prune]

/-- The same for the rank weight `kapW`. -/
theorem shkq_kapW_pair (S T : PTree) :
    shkq kapW [S, T] = rankPolyO (prune S) (prune T) := by
  rw [shkq_pair kapW kapW_nil kapW_single, rankPolyP_prune]

/-! ## The constant coefficient: a unique shuffle of statistic 0 -/

/-- Coefficient of `q^n`. -/
def coeff (p : List Nat) (n : Nat) : Nat := p.getD n 0

theorem coeff0_polyAdd : ∀ p q : List Nat, coeff (polyAdd p q) 0 = coeff p 0 + coeff q 0
  | [], q => by simp [polyAdd, coeff]
  | a :: p, [] => by simp [polyAdd, coeff]
  | a :: p, b :: q => by simp [polyAdd, coeff]

theorem coeff0_map_mul (a : Nat) : ∀ q : List Nat, coeff (q.map fun x => a * x) 0 = a * coeff q 0
  | [] => by simp [coeff]
  | b :: q => by simp [coeff]

theorem coeff0_polyMul : ∀ p q : List Nat, coeff (polyMul p q) 0 = coeff p 0 * coeff q 0
  | [], q => by simp [polyMul, coeff]
  | a :: p, q => by
    rw [polyMul, coeff0_polyAdd, coeff0_map_mul]
    simp [coeff]

theorem coeff0_polyProd : ∀ ps : List (List Nat),
    coeff (polyProd ps) 0 = prodList (ps.map fun p => coeff p 0)
  | [] => rfl
  | p :: ps => by rw [polyProd, coeff0_polyMul, coeff0_polyProd ps]; rfl

theorem coeff0_shiftBy_succ (n : Nat) (p : List Nat) : coeff (shiftBy (n + 1) p) 0 = 0 := by
  simp [shiftBy, coeff, List.replicate_succ]

/-- With a non-empty list of passed-over trees every term carries a positive
power of `q`. -/
theorem coeff0_shkqAux_cons (w : List PTree → Nat) (hw : ∀ cs d, 0 < w (node cs :: d))
    (cs : List PTree) : ∀ rest todo : List PTree, coeff (shkqAux w (node cs :: rest) todo) 0 = 0
  | _, [] => by rw [shkqAux.eq_1]; rfl
  | rest, leaf :: todo => by rw [shkqAux.eq_2]; exact coeff0_shkqAux_cons w hw cs rest todo
  | rest, node cs' :: todo => by
    rw [shkqAux.eq_3, coeff0_polyAdd, List.cons_append,
      coeff0_shkqAux_cons w hw cs (rest ++ [node cs']) todo]
    obtain ⟨n, hn⟩ : ∃ n, w (node cs :: rest) = n + 1 :=
      ⟨w (node cs :: rest) - 1, by have := hw cs rest; omega⟩
    rw [hn, coeff0_shiftBy_succ]

theorem prodList_map_one' {α : Type} (f : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x = 1) → prodList (l.map f) = 1
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, prodList, h x (List.Mem.head _),
      prodList_map_one' f l fun y hy => h y (List.Mem.tail _ hy)]

/-- **The constant coefficient is 1**: exactly one k-fold shuffle has statistic
0, for both weights (it is the minimum of the exchange order). -/
theorem coeff0_shkq (w : List PTree → Nat) (h0 : w [] = 0) (hw : ∀ cs d, 0 < w (node cs :: d)) :
    ∀ ts : List PTree, coeff (shkq w ts) 0 = 1
  | [] => by rw [shkq.eq_1]; rfl
  | leaf :: ts => by rw [shkq.eq_2]; exact coeff0_shkq w h0 hw ts
  | node cs :: ts => by
    rw [shkq.eq_3, shkqAux.eq_3, coeff0_polyAdd, List.nil_append [node cs],
      coeff0_shkqAux_cons w hw cs [] ts]
    simp only [List.nil_append, h0, shiftBy_zero, coeff0_polyProd, List.map_map, Nat.add_zero]
    rw [prodList_map_one']
    intro c hc
    show coeff (shkq w (c :: ts)) 0 = 1
    exact coeff0_shkq w h0 hw (c :: ts)
termination_by ts => (total ts, ts.length)
decreasing_by
  · simp_wf; simp only [Prod.lex_def, total, List.map_cons, sumList, size]; omega
  · simp_wf; have := size_lt_of_mem ‹_›
    simp only [Prod.lex_def, total, List.map_cons, sumList, size] at *; omega

theorem invW_pos (cs d : List PTree) : 0 < invW (node cs :: d) := by
  simp only [invW, total, List.map_cons, sumList, size]; omega

theorem kapW_pos (cs d : List PTree) : 0 < kapW (node cs :: d) := by
  simp only [kapW, size]; omega

theorem coeff0_shkq_invW (ts : List PTree) : coeff (shkq invW ts) 0 = 1 :=
  coeff0_shkq invW invW_nil invW_pos ts

theorem coeff0_shkq_kapW (ts : List PTree) : coeff (shkq kapW ts) 0 = 1 :=
  coeff0_shkq kapW kapW_nil kapW_pos ts

/-! ## Linear trees: Gaussian binomials and q-multinomials -/

/-- The linear tree `L_n` with its leaf: `n` vertices in a chain. -/
def lin : Nat → PTree
  | 0 => leaf
  | n + 1 => node [lin n]

theorem size_lin : ∀ n : Nat, (lin n).size = n
  | 0 => by simp [lin, size]
  | n + 1 => by simp only [lin, size, List.map_cons, List.map_nil, sumList, size_lin n]; omega

theorem leaves_lin : ∀ n : Nat, leaves (lin n) = 1
  | 0 => by simp [lin, leaves]
  | n + 1 => by simp only [lin, leaves, List.map_cons, List.map_nil, sumList, leaves_lin n]

theorem total_map_lin : ∀ ns : List Nat, total (ns.map lin) = sumList ns
  | [] => rfl
  | n :: ns => by
    have := total_map_lin ns
    simp only [total, List.map_cons, sumList, size_lin] at *; omega

/-- **On linear trees the two weights agree** (every leaf count is 1). -/
theorem invW_eq_kapW_lin : ∀ ns : List Nat, invW (ns.map lin) = kapW (ns.map lin)
  | [] => rfl
  | n :: ns => by
    have := invW_eq_kapW_lin ns
    simp only [invW, total, kapW, List.map_cons, sumList, leaves_lin, size_lin,
      Nat.one_mul] at *
    omega

/-- The Gaussian binomial `[a+b choose b]_q` by the q-Pascal rule. -/
def qbinom : Nat → Nat → List Nat
  | 0, _ => [1]
  | _ + 1, 0 => [1]
  | a + 1, b + 1 => polyAdd (qbinom a (b + 1)) (shiftBy (a + 1) (qbinom (a + 1) b))
termination_by a b => a + b

theorem polyProd_single (p : List Nat) : polyProd [p] = p := by
  rw [polyProd, polyProd, polyMul_one_right]

theorem rankPolyP_lin : ∀ a b : Nat, rankPolyP (lin a) (lin b) = qbinom a b
  | 0, b => by rw [lin, rankPolyP.eq_1, qbinom.eq_1]
  | a + 1, 0 => by rw [lin, lin, rankPolyP.eq_2, qbinom.eq_2]
  | a + 1, b + 1 => by
    rw [qbinom.eq_3, ← rankPolyP_lin a (b + 1), ← rankPolyP_lin (a + 1) b]
    simp only [lin, rankPolyP.eq_3, List.map_cons, List.map_nil, polyProd_single]
    rw [show (node [lin a]).size = a + 1 from size_lin (a + 1)]
termination_by a b => a + b

/-- **Two linear trees: the Gaussian binomial coefficient** (exact lists). -/
theorem shkq_lin_pair (a b : Nat) : shkq invW [lin a, lin b] = qbinom a b := by
  rw [shkq_pair invW invW_nil invW_single, rankPolyP_lin]

/-! ### Evaluation and the q-multinomial

`ev x p` is the value of `p` at `q = x`. A polynomial identity with natural
coefficients holds iff it holds at every natural `x`, so the evaluated
statement below is the polynomial identity. -/

def ev (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: p => a + x * ev x p

theorem ev_polyAdd (x : Nat) : ∀ p q : List Nat, ev x (polyAdd p q) = ev x p + ev x q
  | [], q => by simp [polyAdd, ev]
  | a :: p, [] => by simp [polyAdd, ev]
  | a :: p, b :: q => by
    simp only [polyAdd, ev, ev_polyAdd x p q, Nat.mul_add]; omega

theorem ev_map_mul (x a : Nat) : ∀ q : List Nat, ev x (q.map fun y => a * y) = a * ev x q
  | [] => by simp [ev]
  | b :: q => by
    simp only [List.map_cons, ev, ev_map_mul x a q, Nat.mul_add, Nat.mul_left_comm]

theorem ev_polyMul (x : Nat) : ∀ p q : List Nat, ev x (polyMul p q) = ev x p * ev x q
  | [], q => by simp [polyMul, ev]
  | a :: p, q => by
    rw [polyMul, ev_polyAdd, ev_map_mul, ev, ev, ev_polyMul x p q, Nat.add_mul, Nat.zero_add,
      Nat.mul_assoc]

theorem ev_polyProd (x : Nat) : ∀ ps : List (List Nat),
    ev x (polyProd ps) = prodList (ps.map (ev x))
  | [] => by simp [polyProd, ev, prodList]
  | p :: ps => by rw [polyProd, ev_polyMul, ev_polyProd x ps]; rfl

theorem ev_shiftBy (x : Nat) : ∀ (n : Nat) (p : List Nat), ev x (shiftBy n p) = x ^ n * ev x p
  | 0, p => by simp [shiftBy]
  | n + 1, p => by
    have ih := ev_shiftBy x n p
    simp only [shiftBy, List.replicate_succ, List.cons_append] at *
    rw [ev, ih, Nat.pow_succ, Nat.zero_add, Nat.mul_comm (x ^ n) x, Nat.mul_assoc]

/-- The Gaussian binomial `[a+b choose b]` evaluated at `x`. -/
def gb (x a b : Nat) : Nat := ev x (qbinom a b)

theorem gb_zero_left (x b : Nat) : gb x 0 b = 1 := by simp [gb, qbinom, ev]

theorem gb_zero_right (x : Nat) : ∀ a : Nat, gb x a 0 = 1
  | 0 => by simp [gb, qbinom, ev]
  | _ + 1 => by simp [gb, qbinom, ev]

theorem gb_pascal (x a b : Nat) :
    gb x (a + 1) (b + 1) = gb x a (b + 1) + x ^ (a + 1) * gb x (a + 1) b := by
  simp only [gb]; rw [qbinom.eq_3, ev_polyAdd, ev_shiftBy]

/-- `qmAux x D [n_1,…,n_k] = ∏_i [D+n_1+…+n_i choose n_i]` at `x`. -/
def qmAux (x : Nat) : Nat → List Nat → Nat
  | _, [] => 1
  | D, n :: ns => gb x D n * qmAux x (D + n) ns

/-- **The q-multinomial coefficient** `[n_1+…+n_k; n_1,…,n_k]` at `x`. -/
def qmultinomial (x : Nat) (ns : List Nat) : Nat := qmAux x 0 ns

/-- `Σ_j x^{D+n_1+…+n_{j-1}} · qmAux x D (ns with n_j lowered by one)` over the
non-zero entries `n_j`. -/
def tsum (x : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | D, 0 :: ns => tsum x D ns
  | D, (n + 1) :: ns => x ^ D * qmAux x D (n :: ns) + gb x D (n + 1) * tsum x (D + n + 1) ns

theorem qmAux_append (x : Nat) : ∀ (D : Nat) (ds l : List Nat),
    qmAux x D (ds ++ l) = qmAux x D ds * qmAux x (D + sumList ds) l
  | D, [], l => by simp [qmAux, sumList]
  | D, d :: ds, l => by
    rw [List.cons_append, qmAux, qmAux, qmAux_append x (D + d) ds l, sumList, Nat.mul_assoc,
      Nat.add_assoc]

/-- The q-Pascal recursion for q-multinomials, in summed form. -/
theorem tsum_succ (x : Nat) : ∀ (D : Nat) (ns : List Nat),
    tsum x (D + 1) ns + qmAux x D ns = qmAux x (D + 1) ns
  | D, [] => by simp [tsum, qmAux]
  | D, 0 :: ns => by
    rw [tsum, qmAux, qmAux, gb_zero_right, gb_zero_right]
    simp only [Nat.add_zero, Nat.one_mul]
    exact tsum_succ x D ns
  | D, (n + 1) :: ns => by
    have ih := tsum_succ x (D + n + 1) ns
    rw [tsum, qmAux, qmAux, qmAux, gb_pascal]
    have e1 : D + (n + 1) = D + n + 1 := by omega
    have e2 : D + 1 + (n + 1) = D + n + 1 + 1 := by omega
    have e3 : D + 1 + n = D + n + 1 := by omega
    simp only [e1, e2, e3]
    rw [← ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega

theorem tsum_zero_succ (x n : Nat) (ns : List Nat) :
    tsum x 0 ((n + 1) :: ns) = qmAux x 0 ((n + 1) :: ns) := by
  rw [tsum, qmAux, qmAux, gb_zero_left, gb_zero_left]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  rw [← tsum_succ x n ns]
  omega

mutual
theorem ev_shkq_lin (x : Nat) : ∀ ns : List Nat,
    ev x (shkq invW (ns.map lin)) = qmAux x 0 ns
  | [] => by simp [shkq.eq_1, ev, qmAux]
  | 0 :: ns => by
    rw [List.map_cons, lin, shkq.eq_2, ev_shkq_lin x ns, qmAux, gb_zero_right, Nat.one_mul]
  | (n + 1) :: ns => by
    rw [List.map_cons, lin, shkq.eq_3, ← tsum_zero_succ]
    have := ev_shkqAux_lin x [] ((n + 1) :: ns)
    simp only [List.map_nil, List.map_cons, lin, qmAux, sumList, Nat.one_mul] at this
    exact this
termination_by ns => (sumList ns, ns.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, sumList]
  all_goals omega

theorem ev_shkqAux_lin (x : Nat) : ∀ ds ts : List Nat,
    ev x (shkqAux invW (ds.map lin) (ts.map lin)) = qmAux x 0 ds * tsum x (sumList ds) ts
  | ds, [] => by simp [shkqAux.eq_1, ev, tsum]
  | ds, 0 :: ts => by
    rw [List.map_cons, lin, shkqAux.eq_2, ev_shkqAux_lin x ds ts, tsum]
  | ds, (n + 1) :: ts => by
    rw [List.map_cons, lin, shkqAux.eq_3, ev_polyAdd, ev_shiftBy, List.map_cons, List.map_nil,
      polyProd_single, invW, total_map_lin]
    have e1 : ds.map lin ++ lin n :: ts.map lin = (ds ++ n :: ts).map lin := by simp
    have e2 : ds.map lin ++ [node [lin n]] = (ds ++ [n + 1]).map lin := by simp [lin]
    rw [e1, e2, ev_shkq_lin x (ds ++ n :: ts), ev_shkqAux_lin x (ds ++ [n + 1]) ts,
      qmAux_append, qmAux_append, sumList_append, tsum]
    simp only [qmAux, sumList, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mul_add,
      Nat.add_assoc]
    rw [Nat.mul_left_comm (x ^ sumList ds)]
    simp only [Nat.mul_assoc]
termination_by ds ts => (sumList ds + sumList ts, ts.length)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, sumList, sumList_append]
  all_goals omega
end

/-- **Linear trees: the q-polynomial is the q-multinomial coefficient**
`[n_1+…+n_k; n_1,…,n_k]_q = ∏_i [n_1+…+n_i choose n_i]_q` (evaluated at every
natural `x`, which determines the polynomial), for both weights. -/
theorem shkq_lin_multinomial (x : Nat) (ns : List Nat) :
    ev x (shkq invW (ns.map lin)) = qmultinomial x ns := ev_shkq_lin x ns

mutual
theorem shkq_congr_lin (w w' : List PTree → Nat) (hw : ∀ ds : List Nat, w (ds.map lin) = w' (ds.map lin)) :
    ∀ ns : List Nat, shkq w (ns.map lin) = shkq w' (ns.map lin)
  | [] => by simp [shkq.eq_1]
  | 0 :: ns => by rw [List.map_cons, lin, shkq.eq_2, shkq.eq_2, shkq_congr_lin w w' hw ns]
  | (n + 1) :: ns => by
    rw [List.map_cons, lin, shkq.eq_3, shkq.eq_3]
    have := shkqAux_congr_lin w w' hw [] ((n + 1) :: ns)
    simp only [List.map_nil, List.map_cons, lin] at this
    exact this
termination_by ns => (sumList ns, ns.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, sumList]
  all_goals omega

theorem shkqAux_congr_lin (w w' : List PTree → Nat)
    (hw : ∀ ds : List Nat, w (ds.map lin) = w' (ds.map lin)) :
    ∀ ds ts : List Nat, shkqAux w (ds.map lin) (ts.map lin) = shkqAux w' (ds.map lin) (ts.map lin)
  | ds, [] => by simp [shkqAux.eq_1]
  | ds, 0 :: ts => by
    rw [List.map_cons, lin, shkqAux.eq_2, shkqAux.eq_2, shkqAux_congr_lin w w' hw ds ts]
  | ds, (n + 1) :: ts => by
    rw [List.map_cons, lin, shkqAux.eq_3, shkqAux.eq_3, List.map_cons, List.map_cons,
      List.map_nil, List.map_nil, hw ds]
    have e1 : ds.map lin ++ lin n :: ts.map lin = (ds ++ n :: ts).map lin := by simp
    have e2 : ds.map lin ++ [node [lin n]] = (ds ++ [n + 1]).map lin := by simp [lin]
    rw [e1, e2, shkq_congr_lin w w' hw (ds ++ n :: ts), shkqAux_congr_lin w w' hw (ds ++ [n + 1]) ts]
termination_by ds ts => (sumList ds + sumList ts, ts.length)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, sumList, sumList_append]
  all_goals omega
end

/-- **On linear trees the rank weight gives the same polynomial**, hence also
the q-multinomial coefficient. -/
theorem shkq_kapW_lin (ns : List Nat) : shkq kapW (ns.map lin) = shkq invW (ns.map lin) :=
  shkq_congr_lin kapW invW (fun ds => (invW_eq_kapW_lin ds).symm) ns

/-! ## Sanity values (evaluated, not proved) -/

def L1 : PTree := node [leaf]
def C2 : PTree := node [leaf, leaf]

example : shkq invW [L1, L1, C2] = [1, 2, 2, 2, 1] := by native_decide
example : shkq invW [C2, L1, L1] = [1, 3, 3, 1] := by native_decide
example : shkq kapW [L1, L1, C2] = [1, 2, 2, 2, 1] := by native_decide
example : shkq kapW [L1, C2, C2] = [1, 2, 3, 3, 1] := by native_decide

#eval shkq invW [node [L1], node [L1], node [L1]]   -- q-multinomial [6;2,2,2]
#eval shk [node [L1], node [L1], node [L1]]         -- 90
#eval shkq invW [C2, C2, C2]                        -- [1, 3, 4, 3, 1]

end PTree
end Tree
