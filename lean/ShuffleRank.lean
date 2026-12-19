/-!
# The rank polynomial of the shuffle lattice (Lean 4 core, no Mathlib)

Companion to `ShuffleCount.lean` and `ShuffleTheorems.lean` (same conventions:
a tree is its vertex poset, `node cs` a vertex with children `cs`, bare leaf
edges omitted, every tree has at least one vertex). This file is self-contained.

Polynomials in `q` with natural coefficients are coefficient lists
(`List Nat`, coefficient of `q^k` at index `k`; the zero polynomial is `[]`).
`rankPoly S T` is the rank generating function of the shuffle lattice,
heights measured from the bottom element, given by the `q`-analogue of the
Hoffbeck–Moerdijk recursion

    F(node ss, node ts) = ∏ᵢ F(sᵢ, node ts) + q^{|V(node ss)|} · ∏ⱼ F(node ss, tⱼ).

Proved here:
* `sum_rankPoly`      evaluating at q = 1 gives the shuffle count `sh S T`,
* `length_rankPoly`   `(rankPoly S T).length = S.size * T.size + 1`,
                      i.e. the lattice has rank |V(S)|·|V(T)|,
* `rankPoly_reverse`  `rankPoly T S = (rankPoly S T).reverse`
                      (the complement map is an anti-isomorphism),
* `reverse_polyMul`   the reciprocal polynomial is multiplicative, as an exact
                      list identity for non-empty coefficient lists.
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

/-! ## Sanity values (evaluated, not proved) -/

def C : Tree := node []
def L1 : Tree := node [node []]

#eval rankPoly C C                                  -- [1, 1]
#eval rankPoly L1 L1                                -- [1, 1, 2, 1, 1]
#eval rankPoly (node [node [node []]]) L1           -- sums to 10
#eval polySum (rankPoly (node [node [node []]]) L1) -- 10
#eval rankPoly (node [node [], node []]) L1         -- Ejemplo 4.6 with S, T swapped, sums to 14
#eval polySum (rankPoly (node [node [], node []]) L1)
#eval rankPoly (node [node [], node []]) (node [node [node []], node [node []]])
  -- [1, 2, 5, 11, 18, 28, 37, 43, 42, 37, 29, 21, 12, 7, 2, 1], length 16, sum 296
#eval polySum (rankPoly (node [node [], node []]) (node [node [node []], node [node []]]))
#eval (rankPoly (node [node [], node []]) (node [node [node []], node [node []]])).length
#eval rankPoly (node [node [node []], node [node []]]) (node [node [], node []])
  -- the reverse of the previous one

end Tree
