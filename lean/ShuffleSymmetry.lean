/-!
# When is the rank polynomial of the shuffle lattice palindromic? (Lean 4 core, no Mathlib)

Self-contained. The definitions and lemmas up to `rankPoly_self_palindromic`
are copied verbatim from `ShuffleRank.lean` (a tree is its vertex poset,
`node cs` a vertex with children `cs`; `rankPoly S T` is the coefficient list
of `F_{S,T}(q)`, defined by the `q`-recursion; `rankPoly_reverse` is the
reversal law `F_{T,S} = rev F_{S,T}`).

Question (Observación "Simetría" of the paper): `F_{S,T}` is palindromic iff
`S ≅ T` or both trees are linear. Proved here:

* `palindromic_iff_comm`   `F_{S,T}` palindromic ⟺ `F_{S,T} = F_{T,S}`;
* `palindromic_self`       sufficiency for `S = T`;
* `rankPoly_chain`, `gauss_rec2`, `gauss_comm`, `palindromic_chain_chain`
                           sufficiency for two linear trees (`F` is the
                           Gaussian binomial and both `q`-Pascal rules hold);
* `coeff_rankPoly_one`     `c₁(S,T) = w_S` (`leaves S`), hence
  `palindromic_leaves`     palindromic ⟹ `w_S = w_T`;
* `coeff_rankPoly_two`     `c₂(S,T) = d₂(S) + w_S · r_T`, with `d₂(S)` the
                           number of two-element descendant-closed vertex sets
                           and `r_T` the root degree; `d2_eq`:
                           `2 d₂ + w = w² + 2 a`, `a = ones S` the number of
                           vertices whose only child is a leaf;
* `palindromic_ones`       palindromic ⟹ `a_S + w r_T = a_T + w r_S`, hence
  `palindromic_rootDeg`    `r_S ≤ r_T + 1` (and symmetrically) and
  `palindromic_ones_eq`    `r_S = r_T ⟹ a_S = a_T`;
* `palindromic_chain_iff`  the conjecture when one tree is linear;
* `palindromic_star_iff`   the conjecture when one tree is a star `St_m`
                           (`m ≥ 2`; for `m = 1` the star is linear).

The general converse is open (checked exhaustively for all pairs of trees
with at most 12 vertices each by `scripts/shuffle_symmetry.py` and a hashed
search). No `sorry`, only Lean's standard axioms; `native_decide` appears
only in the `example`s at the end.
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

/-! ## Palindromicity and commutativity -/

/-- A coefficient list is palindromic if it reads the same backwards. -/
def Palindromic (p : List Nat) : Prop := p.reverse = p

/-- By the reversal law, `F_{S,T}` is palindromic iff `F_{S,T} = F_{T,S}`. -/
theorem palindromic_iff_comm (S T : Tree) :
    Palindromic (rankPoly S T) ↔ rankPoly S T = rankPoly T S := by
  unfold Palindromic
  rw [← rankPoly_reverse S T]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem palindromic_symm {S T : Tree} (h : Palindromic (rankPoly S T)) :
    Palindromic (rankPoly T S) :=
  (palindromic_iff_comm T S).mpr ((palindromic_iff_comm S T).mp h).symm

/-- **Sufficiency, first case**: `F_{S,S}` is palindromic. -/
theorem palindromic_self (S : Tree) : Palindromic (rankPoly S S) :=
  rankPoly_self_palindromic S

/-! ## Algebra of shifts -/

theorem polyAdd_left_comm (p q r : List Nat) :
    polyAdd p (polyAdd q r) = polyAdd q (polyAdd p r) := by
  rw [← polyAdd_assoc, polyAdd_comm p q, polyAdd_assoc]

theorem shiftBy_polyAdd : ∀ (n : Nat) (p q : List Nat),
    shiftBy n (polyAdd p q) = polyAdd (shiftBy n p) (shiftBy n q)
  | 0, _, _ => rfl
  | n + 1, p, q => by
    have ih := shiftBy_polyAdd n p q
    simp only [shiftBy, List.replicate_succ, List.cons_append] at ih ⊢
    rw [ih, polyAdd_zero_cons]

theorem shiftBy_shiftBy (m n : Nat) (p : List Nat) :
    shiftBy m (shiftBy n p) = shiftBy (m + n) p := by
  simp only [shiftBy, ← List.append_assoc, List.replicate_append_replicate]

/-! ## Linear trees: the Gaussian binomial is symmetric -/

/-- The linear tree with `n + 1` vertices. -/
def chain : Nat → Tree
  | 0 => node []
  | n + 1 => node [chain n]

/-- `gauss a b` is `[a+b choose a]_q`, by the `q`-Pascal rule. -/
def gauss : Nat → Nat → List Nat
  | 0, _ => [1]
  | _ + 1, 0 => [1]
  | a + 1, b + 1 => polyAdd (gauss a (b + 1)) (shiftBy (a + 1) (gauss (a + 1) b))
termination_by a b => a + b

theorem gauss_succ_succ (a b : Nat) :
    gauss (a + 1) (b + 1) = polyAdd (gauss a (b + 1)) (shiftBy (a + 1) (gauss (a + 1) b)) := by
  rw [gauss]

theorem gauss_zero_left (b : Nat) : gauss 0 b = [1] := by rw [gauss]

theorem gauss_zero_right (a : Nat) : gauss a 0 = [1] := by
  cases a <;> rw [gauss]

theorem polyMul_one : ∀ p : List Nat, polyMul p [1] = p
  | [] => rfl
  | a :: p => by
    show polyAdd [a * 1] (0 :: polyMul p [1]) = a :: p
    rw [polyMul_one p]
    show (a * 1 + 0) :: polyAdd [] p = a :: p
    rw [Nat.mul_one, Nat.add_zero]; rfl

theorem size_chain : ∀ n : Nat, (chain n).size = n + 1
  | 0 => by simp [chain, size, sumList]
  | n + 1 => by
    have ih := size_chain n
    simp only [chain, size, List.map, sumList] at ih ⊢
    omega

theorem rankPoly_chain : ∀ a b : Nat, rankPoly (chain a) (chain b) = gauss (a + 1) (b + 1)
  | 0, 0 => by
    have e0 : (node []).size = 1 := size_chain 0
    show rankPoly (node []) (node []) = _
    rw [rankPoly.eq_1, gauss_succ_succ, gauss_zero_left, gauss_zero_right, e0]; rfl
  | 0, b + 1 => by
    have e1 : rankPoly (node []) (chain b) = gauss 1 (b + 1) := rankPoly_chain 0 b
    show rankPoly (node []) (node [chain b]) = _
    rw [rankPoly.eq_1]
    simp only [List.map, polyProd, polyMul_one]
    have e0 : (node []).size = 1 := size_chain 0
    rw [e1, gauss_succ_succ 0 (b + 1), gauss_zero_left, e0]
  | a + 1, 0 => by
    have e1 : rankPoly (chain a) (node []) = gauss (a + 1) 1 := rankPoly_chain a 0
    have e3 : (node [chain a]).size = a + 2 := size_chain (a + 1)
    show rankPoly (node [chain a]) (node []) = _
    rw [rankPoly.eq_1]
    simp only [List.map, polyProd, polyMul_one]
    rw [e1, e3, gauss_succ_succ (a + 1) 0, gauss_zero_right]
  | a + 1, b + 1 => by
    have e1 : rankPoly (chain a) (node [chain b]) = gauss (a + 1) (b + 2) := rankPoly_chain a (b + 1)
    have e2 : rankPoly (node [chain a]) (chain b) = gauss (a + 2) (b + 1) := rankPoly_chain (a + 1) b
    have e3 : (node [chain a]).size = a + 2 := size_chain (a + 1)
    show rankPoly (node [chain a]) (node [chain b]) = _
    rw [rankPoly.eq_1]
    simp only [List.map, polyProd, polyMul_one]
    rw [e1, e2, e3, gauss_succ_succ (a + 1) (b + 1)]
termination_by a b => a + b

/-- The second `q`-Pascal rule. -/
theorem gauss_rec2 : ∀ a b : Nat,
    gauss (a + 1) (b + 1) = polyAdd (gauss (a + 1) b) (shiftBy (b + 1) (gauss a (b + 1)))
  | 0, 0 => by rw [gauss_succ_succ, gauss_zero_left, gauss_zero_right]
  | 0, b + 1 => by
    have L : gauss 1 (b + 2) = polyAdd [1] (polyAdd (shiftBy 1 (gauss 1 b)) (shiftBy (b + 2) [1])) := by
      rw [gauss_succ_succ 0 (b + 1), gauss_rec2 0 b, gauss_zero_left, gauss_zero_left,
        shiftBy_polyAdd, shiftBy_shiftBy, show 0 + 1 + (b + 1) = b + 2 by omega]
    have R : polyAdd (gauss 1 (b + 1)) (shiftBy (b + 2) (gauss 0 (b + 2))) =
        polyAdd (polyAdd [1] (shiftBy 1 (gauss 1 b))) (shiftBy (b + 2) [1]) := by
      rw [gauss_succ_succ 0 b, gauss_zero_left, gauss_zero_left]
    rw [L, R, polyAdd_assoc]
  | a + 1, 0 => by
    have L : gauss (a + 2) 1 = polyAdd (polyAdd [1] (shiftBy 1 (gauss a 1))) (shiftBy (a + 2) [1]) := by
      rw [gauss_succ_succ (a + 1) 0, gauss_rec2 a 0, gauss_zero_right, gauss_zero_right]
    have R : polyAdd (gauss (a + 2) 0) (shiftBy 1 (gauss (a + 1) 1)) =
        polyAdd [1] (polyAdd (shiftBy 1 (gauss a 1)) (shiftBy (a + 2) [1])) := by
      rw [gauss_succ_succ a 0, gauss_zero_right, gauss_zero_right, shiftBy_polyAdd, shiftBy_shiftBy,
        Nat.add_comm 1 (a + 1)]
    rw [L, R, polyAdd_assoc]
  | a + 1, b + 1 => by
    have L : gauss (a + 2) (b + 2) =
        polyAdd (polyAdd (gauss (a + 1) (b + 1)) (shiftBy (b + 2) (gauss a (b + 2))))
          (polyAdd (shiftBy (a + 2) (gauss (a + 2) b)) (shiftBy (a + b + 3) (gauss (a + 1) (b + 1)))) := by
      rw [gauss_succ_succ (a + 1) (b + 1), gauss_rec2 a (b + 1), gauss_rec2 (a + 1) b,
        shiftBy_polyAdd, shiftBy_shiftBy, show a + 1 + 1 + (b + 1) = a + b + 3 by omega]
    have R : polyAdd (gauss (a + 2) (b + 1)) (shiftBy (b + 2) (gauss (a + 1) (b + 2))) =
        polyAdd (polyAdd (gauss (a + 1) (b + 1)) (shiftBy (a + 2) (gauss (a + 2) b)))
          (polyAdd (shiftBy (b + 2) (gauss a (b + 2))) (shiftBy (a + b + 3) (gauss (a + 1) (b + 1)))) := by
      rw [gauss_succ_succ (a + 1) b, gauss_succ_succ a (b + 1), shiftBy_polyAdd, shiftBy_shiftBy,
        show b + 1 + 1 + (a + 1) = a + b + 3 by omega]
    rw [L, R]
    simp only [polyAdd_assoc]
    rw [polyAdd_left_comm (shiftBy (b + 2) _)]
termination_by a b => a + b

theorem gauss_comm : ∀ a b : Nat, gauss a b = gauss b a
  | 0, b => by rw [gauss_zero_left, gauss_zero_right]
  | a + 1, 0 => by rw [gauss_zero_left, gauss_zero_right]
  | a + 1, b + 1 => by
    rw [gauss_succ_succ, gauss_rec2 b a, gauss_comm a (b + 1), gauss_comm (a + 1) b]
termination_by a b => a + b

/-- **Sufficiency, second case**: two linear trees give a palindromic rank
polynomial (the Gaussian binomial). -/
theorem palindromic_chain_chain (a b : Nat) : Palindromic (rankPoly (chain a) (chain b)) := by
  rw [palindromic_iff_comm, rankPoly_chain, rankPoly_chain, gauss_comm]

/-! ## Low coefficients -/

/-- Coefficient of `q^k` (zero beyond the end of the list). -/
def coeff (p : List Nat) (k : Nat) : Nat := p.getD k 0

theorem coeff_nil (k : Nat) : coeff [] k = 0 := rfl
theorem coeff_cons_zero (a : Nat) (p : List Nat) : coeff (a :: p) 0 = a := rfl
theorem coeff_cons_succ (a : Nat) (p : List Nat) (k : Nat) :
    coeff (a :: p) (k + 1) = coeff p k := rfl

theorem coeff_polyAdd : ∀ (p q : List Nat) (k : Nat),
    coeff (polyAdd p q) k = coeff p k + coeff q k
  | [], q, k => by rw [coeff_nil, Nat.zero_add]; rfl
  | a :: p, [], k => by rw [coeff_nil, Nat.add_zero]; rfl
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => coeff_polyAdd p q k

theorem coeff_map_mul (a : Nat) : ∀ (q : List Nat) (k : Nat),
    coeff (q.map fun x => a * x) k = a * coeff q k
  | [], k => by rw [List.map_nil, coeff_nil, Nat.mul_zero]
  | x :: q, 0 => rfl
  | x :: q, k + 1 => coeff_map_mul a q k

theorem coeff_shiftBy_lt : ∀ (n : Nat) (p : List Nat) (k : Nat), k < n →
    coeff (shiftBy n p) k = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, 0, _ => rfl
  | n + 1, p, k + 1, h => coeff_shiftBy_lt n p k (by omega)

theorem coeff_shiftBy_add : ∀ (n : Nat) (p : List Nat) (k : Nat),
    coeff (shiftBy n p) (n + k) = coeff p k
  | 0, p, k => by rw [Nat.zero_add]; rfl
  | n + 1, p, k => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    exact coeff_shiftBy_add n p k

theorem coeff_polyMul_zero : ∀ p q : List Nat,
    coeff (polyMul p q) 0 = coeff p 0 * coeff q 0
  | [], q => by rw [coeff_nil, Nat.zero_mul]; rfl
  | a :: p, q => by
    rw [polyMul, coeff_polyAdd, coeff_map_mul, coeff_cons_zero, coeff_cons_zero, Nat.add_zero]

theorem coeff_polyMul_one : ∀ p q : List Nat,
    coeff (polyMul p q) 1 = coeff p 0 * coeff q 1 + coeff p 1 * coeff q 0
  | [], q => by rw [coeff_nil, coeff_nil, Nat.zero_mul, Nat.zero_mul]; rfl
  | a :: p, q => by
    rw [polyMul, coeff_polyAdd, coeff_map_mul, coeff_cons_succ, coeff_polyMul_zero,
      coeff_cons_zero, coeff_cons_succ]

theorem coeff_polyMul_two : ∀ p q : List Nat,
    coeff (polyMul p q) 2 = coeff p 0 * coeff q 2 + coeff p 1 * coeff q 1 + coeff p 2 * coeff q 0
  | [], q => by rw [coeff_nil, coeff_nil, coeff_nil, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]; rfl
  | a :: p, q => by
    rw [polyMul, coeff_polyAdd, coeff_map_mul, coeff_cons_succ, coeff_polyMul_one,
      coeff_cons_zero, coeff_cons_succ, coeff_cons_succ, Nat.add_assoc]

/-- Second elementary symmetric function of a list. -/
def e2 : List Nat → Nat
  | [] => 0
  | x :: xs => x * sumList xs + e2 xs

theorem coeff_polyProd_zero : ∀ ps : List (List Nat), (∀ p ∈ ps, coeff p 0 = 1) →
    coeff (polyProd ps) 0 = 1
  | [], _ => rfl
  | p :: ps, h => by
    rw [polyProd, coeff_polyMul_zero, h p (List.Mem.head _),
      coeff_polyProd_zero ps (fun q hq => h q (List.Mem.tail _ hq))]

theorem coeff_polyProd_one : ∀ ps : List (List Nat), (∀ p ∈ ps, coeff p 0 = 1) →
    coeff (polyProd ps) 1 = sumList (ps.map fun p => coeff p 1)
  | [], _ => rfl
  | p :: ps, h => by
    have h' : ∀ q ∈ ps, coeff q 0 = 1 := fun q hq => h q (List.Mem.tail _ hq)
    rw [polyProd, coeff_polyMul_one, h p (List.Mem.head _), coeff_polyProd_zero ps h',
      coeff_polyProd_one ps h', List.map_cons, sumList]
    omega

theorem coeff_polyProd_two : ∀ ps : List (List Nat), (∀ p ∈ ps, coeff p 0 = 1) →
    coeff (polyProd ps) 2 =
      sumList (ps.map fun p => coeff p 2) + e2 (ps.map fun p => coeff p 1)
  | [], _ => rfl
  | p :: ps, h => by
    have h' : ∀ q ∈ ps, coeff q 0 = 1 := fun q hq => h q (List.Mem.tail _ hq)
    rw [polyProd, coeff_polyMul_two, h p (List.Mem.head _), coeff_polyProd_zero ps h',
      coeff_polyProd_one ps h', coeff_polyProd_two ps h', List.map_cons, List.map_cons, sumList,
      e2]
    omega

theorem size_pos (S : Tree) : 1 ≤ S.size := by
  cases S with
  | node cs => simp only [size]; omega

theorem size_nil : (node []).size = 1 := size_chain 0

theorem mem_map_rankPoly_coeff_zero {α : Type} (l : List α) (f : α → List Nat)
    (h : ∀ x, coeff (f x) 0 = 1) : ∀ p ∈ l.map f, coeff p 0 = 1 := by
  intro p hp
  rw [List.mem_map] at hp
  match hp with
  | ⟨x, _, e⟩ => exact e ▸ h x

/-- The constant coefficient is `1`: the empty ideal. -/
theorem coeff_rankPoly_zero : ∀ S T : Tree, coeff (rankPoly S T) 0 = 1
  | node ss, node ts => by
    have hA : ∀ p ∈ ss.map (fun s => rankPoly s (node ts)), coeff p 0 = 1 := by
      intro p hp
      rw [List.mem_map] at hp
      match hp with
      | ⟨s, hs, e⟩ =>
        have := size_lt_of_mem hs
        exact e ▸ coeff_rankPoly_zero s (node ts)
    rw [rankPoly.eq_1, coeff_polyAdd, coeff_polyProd_zero _ hA,
      coeff_shiftBy_lt _ _ _ (size_pos _)]
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (simp [size] at *; omega)

/-- Number of leaves (maximal vertices) of a tree: the width `w_S`. -/
def leaves : Tree → Nat
  | node cs => max 1 (sumList (cs.map leaves))

theorem leaves_pos (S : Tree) : 1 ≤ leaves S := by
  cases S with
  | node cs => rw [leaves]; exact Nat.le_max_left _ _

theorem leaves_nil : leaves (node []) = 1 := by rw [leaves]; rfl

theorem leaves_cons (c : Tree) (cs : List Tree) :
    leaves (node (c :: cs)) = sumList ((c :: cs).map leaves) := by
  rw [leaves]
  have : 1 ≤ sumList ((c :: cs).map leaves) := by
    have := leaves_pos c
    simp only [List.map, sumList]; omega
  omega

/-- **`c₁ = w_S`**: the ideals of size one are the pairs `(v, root T)` with `v` a leaf of `S`. -/
theorem coeff_rankPoly_one : ∀ S T : Tree, coeff (rankPoly S T) 1 = leaves S
  | node [], node ts => by
    rw [rankPoly.eq_1, coeff_polyAdd, size_nil, coeff_shiftBy_add 1 _ 0,
      coeff_polyProd_zero _ (mem_map_rankPoly_coeff_zero ts _ (fun t => coeff_rankPoly_zero _ t)),
      leaves_nil]
    rfl
  | node (s :: ss), node ts => by
    have hsz : 1 < (node (s :: ss)).size := by
      have := size_pos s; simp only [size, List.map, sumList]; omega
    have hmap : (s :: ss).map (fun x => coeff (rankPoly x (node ts)) 1) = (s :: ss).map leaves :=
      List.map_congr_left fun x hx => by
        have := size_lt_of_mem hx
        exact coeff_rankPoly_one x (node ts)
    rw [rankPoly.eq_1, coeff_polyAdd, coeff_shiftBy_lt _ _ _ hsz, Nat.add_zero,
      coeff_polyProd_one _ (mem_map_rankPoly_coeff_zero _ _ (fun x => coeff_rankPoly_zero x _)),
      List.map_map, leaves_cons]
    exact congrArg sumList hmap
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (simp [size] at *; omega)

/-- **Necessary condition**: if `F_{S,T}` is palindromic then `w_S = w_T`. -/
theorem palindromic_leaves {S T : Tree} (h : Palindromic (rankPoly S T)) : leaves S = leaves T := by
  rw [palindromic_iff_comm] at h
  rw [← coeff_rankPoly_one S T, ← coeff_rankPoly_one T S, h]

/-! ## The coefficient `c₂` -/

/-- `1` if the list of children is exactly one leaf, `0` otherwise. -/
def single : List Tree → Nat
  | [node []] => 1
  | _ => 0

/-- Number of root children (the root degree `r_T`). -/
def rootDeg : Tree → Nat
  | node cs => cs.length

/-- Number of vertices whose only child is a leaf. -/
def ones : Tree → Nat
  | node cs => single cs + sumList (cs.map ones)

/-- `d2 S = c₂(S, C)`: the number of two-element descendant-closed vertex sets. -/
def d2 : Tree → Nat
  | node cs => single cs + sumList (cs.map d2) + e2 (cs.map leaves)

theorem sumList_map_add {α : Type} (f g : α → Nat) : ∀ l : List α,
    sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map, sumList, sumList_map_add f g l]; omega

theorem sumList_map_one {α : Type} : ∀ l : List α, sumList (l.map fun _ => 1) = l.length
  | [] => rfl
  | _ :: l => by simp only [List.map, sumList, sumList_map_one l, List.length_cons]; omega

/-- **`c₂(S,T) = d₂(S) + w_S · r_T`.** -/
theorem coeff_rankPoly_two : ∀ S T : Tree,
    coeff (rankPoly S T) 2 = d2 S + leaves S * rootDeg T
  | node ss, node ts => by
    have h0 := mem_map_rankPoly_coeff_zero ss (fun s => rankPoly s (node ts))
      (fun s => coeff_rankPoly_zero s _)
    have h0' := mem_map_rankPoly_coeff_zero ts (fun t => rankPoly (node ss) t)
      (fun t => coeff_rankPoly_zero _ t)
    have m2 : ss.map (fun x => coeff (rankPoly x (node ts)) 2) =
        ss.map (fun x => d2 x + leaves x * ts.length) :=
      List.map_congr_left fun x hx => by
        have := size_lt_of_mem hx
        exact coeff_rankPoly_two x (node ts)
    have m1 : ss.map (fun x => coeff (rankPoly x (node ts)) 1) = ss.map leaves :=
      List.map_congr_left fun x _ => coeff_rankPoly_one x (node ts)
    have hprod : coeff (polyProd (ss.map fun s => rankPoly s (node ts))) 2 =
        sumList (ss.map d2) + sumList (ss.map leaves) * ts.length + e2 (ss.map leaves) := by
      rw [coeff_polyProd_two _ h0, List.map_map, List.map_map]
      show sumList (ss.map (fun x => coeff (rankPoly x (node ts)) 2)) +
        e2 (ss.map (fun x => coeff (rankPoly x (node ts)) 1)) = _
      rw [m2, m1, sumList_map_add, sumList_map_mul_right]
    rw [rankPoly.eq_1, coeff_polyAdd, hprod]
    show _ = d2 (node ss) + leaves (node ss) * ts.length
    match ss with
    | [] =>
      rw [size_nil, coeff_shiftBy_add 1 _ 1, coeff_polyProd_one _ h0', List.map_map]
      have : ts.map (fun x => coeff (rankPoly (node []) x) 1) = ts.map (fun _ => 1) :=
        List.map_congr_left fun x _ => by rw [coeff_rankPoly_one, leaves_nil]
      show _ + sumList (ts.map (fun x => coeff (rankPoly (node []) x) 1)) = _
      rw [this, sumList_map_one, leaves_nil, d2]
      simp [sumList, e2, single]
    | [node []] =>
      have e : (node [node []]).size = 2 := size_chain 1
      rw [e, coeff_shiftBy_add 2 _ 0, coeff_polyProd_zero _ h0', d2, leaves_cons]
      simp [sumList, e2, single, leaves_nil, d2]
      omega
    | [node (c :: cs)] =>
      have hsz : 2 < (node [node (c :: cs)]).size := by
        have := size_pos c
        simp only [size, List.map, sumList]; omega
      rw [coeff_shiftBy_lt _ _ _ hsz, d2, leaves_cons]
      simp only [single]
      omega
    | s1 :: s2 :: rest =>
      have hsz : 2 < (node (s1 :: s2 :: rest)).size := by
        have := size_pos s1; have := size_pos s2
        simp only [size, List.map, sumList]; omega
      rw [coeff_shiftBy_lt _ _ _ hsz, d2, leaves_cons]
      simp only [single]
      omega
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  all_goals (simp [size] at *; omega)


/-! ## Consequences of `c₁` and `c₂` -/

theorem sq_sumList : ∀ l : List Nat,
    sumList l * sumList l = sumList (l.map fun x => x * x) + 2 * e2 l
  | [] => rfl
  | x :: l => by
    have ih := sq_sumList l
    simp only [sumList, List.map, e2]
    generalize sumList l = s at ih ⊢
    generalize sumList (l.map fun x => x * x) = t at ih ⊢
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ih, Nat.mul_comm s x]
    omega

theorem sumList_map_le {α : Type} (f g : α → Nat) : ∀ l : List α,
    (∀ x ∈ l, f x ≤ g x) → sumList (l.map f) ≤ sumList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have := h x (List.Mem.head _)
    have := sumList_map_le f g l fun y hy => h y (List.Mem.tail _ hy)
    simp only [List.map, sumList]; omega

theorem d2_eq : ∀ S : Tree, 2 * d2 S + leaves S = leaves S * leaves S + 2 * ones S
  | node [] => by simp [d2, ones, single, sumList, e2, leaves_nil]
  | node (c :: cs) => by
    have ih := congrArg sumList (List.map_congr_left (l := c :: cs)
      (f := fun x => 2 * d2 x + leaves x) (g := fun x => leaves x * leaves x + 2 * ones x)
      fun x hx => by have := size_lt_of_mem hx; exact d2_eq x)
    rw [sumList_map_add, sumList_map_add, sumList_map_mul_left, sumList_map_mul_left] at ih
    have sq := sq_sumList ((c :: cs).map leaves)
    rw [List.map_map] at sq
    have e : sumList ((c :: cs).map ((fun x => x * x) ∘ leaves)) =
        sumList ((c :: cs).map fun x => leaves x * leaves x) := rfl
    rw [e] at sq
    rw [leaves_cons, d2, ones]
    generalize sumList ((c :: cs).map leaves) = L at sq ih ⊢
    omega
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (simp [size] at *; omega)

/-- At most one "only child is a leaf" vertex per leaf. -/
theorem ones_le_leaves : ∀ S : Tree, ones S ≤ leaves S
  | node [] => by simp [ones, single, sumList, leaves_nil]
  | node [node []] => by simp [ones, single, sumList, leaves_cons, leaves_nil]
  | node [node (d :: ds)] => by
    have : (node (d :: ds)).size < (node [node (d :: ds)]).size := size_lt_of_mem (List.Mem.head _)
    have := ones_le_leaves (node (d :: ds))
    simp only [ones, single, leaves_cons, List.map, sumList] at this ⊢
    omega
  | node (c1 :: c2 :: rest) => by
    have h := sumList_map_le ones leaves (c1 :: c2 :: rest) fun x hx => by
      have := size_lt_of_mem hx; exact ones_le_leaves x
    rw [ones, leaves_cons]
    simp only [single, Nat.zero_add]
    exact h
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (simp [size] at *; omega)

theorem rootDeg_le_leaves : ∀ S : Tree, rootDeg S ≤ leaves S
  | node [] => by simp [rootDeg, leaves_nil]
  | node (c :: cs) => by
    have h := sumList_map_le (fun _ => 1) leaves (c :: cs) fun x _ => leaves_pos x
    rw [sumList_map_one] at h
    rw [leaves_cons]; exact h

/-- **Necessary condition from `c₂`**: `d₂(S) + w_S r_T = d₂(T) + w_T r_S`. -/
theorem palindromic_coeff_two {S T : Tree} (h : Palindromic (rankPoly S T)) :
    d2 S + leaves S * rootDeg T = d2 T + leaves T * rootDeg S := by
  rw [palindromic_iff_comm] at h
  rw [← coeff_rankPoly_two S T, ← coeff_rankPoly_two T S, h]

/-- The same condition in terms of `a_S = ones S`: `a_S + w r_T = a_T + w r_S`. -/
theorem palindromic_ones {S T : Tree} (h : Palindromic (rankPoly S T)) :
    ones S + leaves S * rootDeg T = ones T + leaves S * rootDeg S := by
  have h2 := palindromic_coeff_two h
  have hw := palindromic_leaves h
  have dS := d2_eq S
  have dT := d2_eq T
  rw [← hw] at h2 dT
  generalize leaves S * leaves S = W at dS dT
  generalize leaves S * rootDeg T = A at h2 ⊢
  generalize leaves S * rootDeg S = B at h2 ⊢
  omega

/-- **Root degrees differ by at most one.** -/
theorem palindromic_rootDeg {S T : Tree} (h : Palindromic (rankPoly S T)) :
    rootDeg S ≤ rootDeg T + 1 := by
  have e := palindromic_ones h
  have hw := palindromic_leaves h
  have h1 := ones_le_leaves S
  have hp := leaves_pos S
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **Equal root degrees force `a_S = a_T`.** -/
theorem palindromic_ones_eq {S T : Tree} (h : Palindromic (rankPoly S T))
    (hr : rootDeg S = rootDeg T) : ones S = ones T := by
  have e := palindromic_ones h
  rw [hr] at e
  omega

/-! ## Linear trees -/

theorem leaves_chain : ∀ k : Nat, leaves (chain k) = 1
  | 0 => leaves_nil
  | k + 1 => by
    show leaves (node [chain k]) = 1
    rw [leaves_cons]; simp only [List.map, sumList, leaves_chain k]

theorem leaves_eq_one : ∀ S : Tree, leaves S = 1 → ∃ k, S = chain k
  | node [], _ => ⟨0, rfl⟩
  | node [c], h => by
    rw [leaves_cons] at h
    simp only [List.map, sumList, Nat.add_zero] at h
    have := size_lt_of_mem (List.Mem.head [] : c ∈ [c])
    match leaves_eq_one c h with
    | ⟨k, hk⟩ => exact ⟨k + 1, by rw [hk]; rfl⟩
  | node (c1 :: c2 :: rest), h => by
    have := leaves_pos c1
    have := leaves_pos c2
    rw [leaves_cons] at h
    simp only [List.map, sumList] at h
    omega
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (simp [size] at *; omega)

/-- **The linear case of the conjecture**: if `S` is linear, `F_{S,T}` is
palindromic iff `T` is linear too. -/
theorem palindromic_chain_iff (a : Nat) (T : Tree) :
    Palindromic (rankPoly (chain a) T) ↔ ∃ b, T = chain b := by
  constructor
  · intro h
    have := palindromic_leaves h
    rw [leaves_chain] at this
    exact leaves_eq_one T this.symm
  · intro ⟨b, hb⟩
    rw [hb]; exact palindromic_chain_chain a b

/-! ## Stars -/

/-- The star (corolla) with `m` leaves above the root. -/
def star (m : Nat) : Tree := node (List.replicate m (node []))

theorem ones_chain_succ : ∀ k : Nat, 1 ≤ ones (chain (k + 1))
  | 0 => by simp [chain, ones, single, sumList]
  | k + 1 => by
    have := ones_chain_succ k
    show 1 ≤ ones (node [chain (k + 1)])
    simp only [ones, List.map, sumList] at this ⊢
    omega

theorem sumList_eq_length {α : Type} (f : α → Nat) : ∀ l : List α,
    (∀ x ∈ l, 1 ≤ f x) → sumList (l.map f) = l.length → ∀ x ∈ l, f x = 1
  | [], _, _, _, hx => nomatch hx
  | y :: l, h1, h, x, hx => by
    have hy := h1 y (List.Mem.head _)
    have hle := sumList_map_le (fun _ => 1) f l fun z hz => h1 z (List.Mem.tail _ hz)
    rw [sumList_map_one] at hle
    simp only [List.map, sumList, List.length_cons] at h
    cases hx with
    | head => omega
    | tail _ hx' =>
      exact sumList_eq_length f l (fun z hz => h1 z (List.Mem.tail _ hz)) (by omega) x hx'

theorem sumList_eq_zero {α : Type} (f : α → Nat) : ∀ l : List α,
    sumList (l.map f) = 0 → ∀ x ∈ l, f x = 0
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    simp only [List.map, sumList] at h
    cases hx with
    | head => omega
    | tail _ hx' => exact sumList_eq_zero f l (by omega) x hx'

/-- **The star case of the conjecture**: for `m ≥ 2`, `F_{St_m, T}` is
palindromic only if `T = St_m`. -/
theorem palindromic_star {m : Nat} (hm : 2 ≤ m) {T : Tree}
    (h : Palindromic (rankPoly (star m) T)) : T = star m := by
  have hw := palindromic_leaves h
  have hon := palindromic_ones h
  have hS1 : leaves (star m) = m := by
    match m, hm with
    | k + 1, _ =>
      show leaves (node (node [] :: List.replicate k (node []))) = k + 1
      rw [leaves_cons, ← List.replicate_succ]
      have : ∀ n, sumList ((List.replicate n (node [])).map leaves) = n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp only [List.replicate_succ, List.map, sumList, ih, leaves_nil]; omega
      exact this _
  have hS2 : rootDeg (star m) = m := by simp [star, rootDeg]
  have hS3 : ones (star m) = 0 := by
    have hz : ∀ n, sumList ((List.replicate n (node [])).map ones) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        simp only [List.replicate_succ, List.map, sumList, ih]
        simp [ones, single, sumList]
    match m, hm with
    | k + 2, _ =>
      unfold star
      rw [ones, hz, List.replicate_succ, List.replicate_succ]
      rfl
  rw [hS1] at hw
  rw [hS1, hS2, hS3] at hon
  have hr := rootDeg_le_leaves T
  rw [← hw] at hr
  have hmr := Nat.mul_le_mul_left m hr
  have hT0 : ones T = 0 := by omega
  have hpos : 0 < m := by omega
  have hmm : m * rootDeg T = m * m := by omega
  have hrT : rootDeg T = m := Nat.eq_of_mul_eq_mul_left hpos hmm
  match T, hw, hT0, hrT with
  | node ts, hw, hT0, hrT =>
    simp only [rootDeg] at hrT
    match ts, hrT with
    | [], hrT => simp at hrT; omega
    | t :: ts', hrT =>
      rw [leaves_cons] at hw
      rw [ones] at hT0
      have h1 := sumList_eq_length leaves (t :: ts') (fun x _ => leaves_pos x) (by omega)
      have h0 := sumList_eq_zero ones (t :: ts') (by omega)
      have hall : ∀ x ∈ t :: ts', x = node [] := by
        intro x hx
        match leaves_eq_one x (h1 x hx) with
        | ⟨0, hk⟩ => exact hk
        | ⟨k + 1, hk⟩ =>
          have := ones_chain_succ k
          rw [← hk, h0 x hx] at this
          exact absurd this (by omega)
      show node (t :: ts') = node (List.replicate m (node []))
      rw [List.eq_replicate_iff.mpr ⟨hrT, hall⟩]

theorem palindromic_star_iff {m : Nat} (hm : 2 ≤ m) (T : Tree) :
    Palindromic (rankPoly (star m) T) ↔ T = star m :=
  ⟨palindromic_star hm, fun h => h ▸ palindromic_self _⟩


/-! ## Sanity checks (evaluated, not used by any theorem) -/

example : rankPoly (chain 1) (chain 2) = [1, 1, 2, 2, 2, 1, 1] := by native_decide
example : ¬ Palindromic (rankPoly (chain 1) (star 2)) := by
  unfold Palindromic; native_decide
-- `T` and `T'` of the paper's non-unimodality example: `w_T = 3 ≠ 1`, `c₂ = d₂ + w r`.
example : coeff (rankPoly (star 2) (node [node [node [], node [node [], node []]]])) 2 =
    d2 (star 2) + 2 * 1 := by native_decide
example : d2 (node [node [node [], node [node [], node []]]]) = 3 := by native_decide

end Tree
