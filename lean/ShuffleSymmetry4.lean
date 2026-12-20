/-!
# Palindromic rank polynomials IV: brooms with a long stem (Lean 4 core, no Mathlib)

Self-contained. Everything up to `coeff_rankPolyT` (plus `leaves_chain`, `eqBelow_symm`,
`trunc_chain_ge` and `not_pal_of_coeff`) is copied verbatim from `ShuffleSymmetry3.lean`
(trees as vertex posets, `rankPoly S T` the coefficient list of `F_{S,T}(q)` given by the
`q`-recursion, the reversal law, `palindromic_iff_comm`, congruences modulo `q^n`
(`EqBelow`), the truncation lemmas `eqBelow_trunc` and `coeff_trunc_next`, `eqBelow_single`,
`eqBelow_root`, `eqBelow_stem`, and the evaluators `rankPolyF`, `rankPolyT`).

New here (draft `latex/extensiones/borradores/brooms.tex`), for the brooms
`broom k m = C₁^k[St_m]` and, more generally, for `stem k X` with `X` a tree whose root has
at least two children:

* **stabilisation of the stem** (`coeff_stem_left_stable`, `coeff_stem_right_stable`,
  `not_palindromic_stem_of_coeff`): the coefficients `c_j`, `j ≤ k + 1`, of
  `F_{stem k X, U}` and of `F_{U, stem k X}` do not change when the stem is lengthened, so a
  first asymmetric coefficient `c_j` with `j ≤ k + 1` stays asymmetric for every longer stem;
* **the low coefficients of a palindromic pair** (`palindromic_stem_low`,
  `palindromic_stem_next`): if `F_{stem k X, U}` is palindromic, then
  `c_j(stem k X, U) = c_j(U, L_{j})` for `j ≤ k + 1` (these are the coefficients `h_j(U)` of the
  hook series of `U`) and `c_{k+2}(stem k X, U) = c_{k+2}(U, L_{k+2}) + w_U (r - 1)`, where
  `r` is the number of children of the root of `X`;
* **uniqueness of the stem** (`palindromic_stem_unique`): for a fixed `U`, `F_{stem k X, U}`
  is palindromic for at most one `k`;
* the arithmetic of the "large regime" of the draft: the ideal counts of the six bottom
  parts (`ideals_B1`, …, `ideals_B6`, kernel computations of `F_{C,B} = I_B`) and the three
  quadratic identities that have no solutions (`trunk2_impossible`, `trunk5_impossible`,
  `trunk6_impossible`);
* two near misses, closed for every stem (`not_palindromic_E1`, `not_palindromic_E2`):
  `E1 = C₂[L₆, C₁[C₂[L₄, C₂[L₄, L₄]]]]` (`m = 4`) against `C₁^k[St₄]`, whose asymmetric (numerically the first such)
  coefficient is `c₇ = c_{k+4}` for `k = 3`, and
  `E2 = C₂[C₁⁴[C₃[L₃, L₃, L₃]], C₁³[C₂[L₃, C₂[L₃, L₃]]]]` (`m = 6`) against `C₁^k[St₆]`, with
  asymmetric (numerically the first such) coefficient `c₈ = c_{k+3}` for `k = 5`.

The general theorem of the draft (brooms with `k ≥ 3` against every tree) is proved on paper;
its small-`m` part is a finite search done by `scripts/shuffle_symmetry4.py`, not in Lean.

No `sorry`, only Lean's standard axioms; `native_decide` appears only in the `example`s
at the end.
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


/-! ## Congruences modulo `q^n` -/

/-- `p ≡ q (mod q^n)`: the coefficients of `q^j`, `j < n`, agree. -/
def EqBelow (n : Nat) (p q : List Nat) : Prop := ∀ j, j < n → coeff p j = coeff q j

theorem eqBelow_refl (n : Nat) (p : List Nat) : EqBelow n p p := fun _ _ => rfl

theorem eqBelow_trans {n : Nat} {p q r : List Nat} (h₁ : EqBelow n p q) (h₂ : EqBelow n q r) :
    EqBelow n p r := fun j hj => (h₁ j hj).trans (h₂ j hj)

theorem eqBelow_mono {m n : Nat} {p q : List Nat} (h : EqBelow n p q) (hmn : m ≤ n) :
    EqBelow m p q := fun j hj => h j (Nat.lt_of_lt_of_le hj hmn)

theorem eqBelow_polyAdd {n : Nat} {p p' q q' : List Nat} (hp : EqBelow n p p')
    (hq : EqBelow n q q') : EqBelow n (polyAdd p q) (polyAdd p' q') := fun j hj => by
  rw [coeff_polyAdd, coeff_polyAdd, hp j hj, hq j hj]

theorem coeff_tail (p : List Nat) (j : Nat) : coeff p.tail j = coeff p (j + 1) := by
  cases p with
  | nil => rfl
  | cons a p => rfl

theorem eqBelow_tail {n : Nat} {p q : List Nat} (h : EqBelow (n + 1) p q) :
    EqBelow n p.tail q.tail := fun j hj => by
  rw [coeff_tail, coeff_tail]; exact h (j + 1) (by omega)

theorem coeff_polyMul_succ (p q : List Nat) (j : Nat) :
    coeff (polyMul p q) (j + 1) = coeff p 0 * coeff q (j + 1) + coeff (polyMul p.tail q) j := by
  cases p with
  | nil =>
    show coeff [] (j + 1) = coeff [] 0 * coeff q (j + 1) + coeff [] j
    rw [coeff_nil, coeff_nil, coeff_nil, Nat.zero_mul]
  | cons a p =>
    show coeff (polyAdd (q.map fun x => a * x) (0 :: polyMul p q)) (j + 1) =
      a * coeff q (j + 1) + coeff (polyMul p q) j
    rw [coeff_polyAdd, coeff_map_mul, coeff_cons_succ]

/-- Products respect congruences modulo `q^n`. -/
theorem eqBelow_polyMul : ∀ (n : Nat) (p p' q q' : List Nat), EqBelow n p p' → EqBelow n q q' →
    EqBelow n (polyMul p q) (polyMul p' q')
  | 0, _, _, _, _, _, _ => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, p, p', q, q', hp, hq => fun j hj => by
    cases j with
    | zero => rw [coeff_polyMul_zero, coeff_polyMul_zero, hp 0 (by omega), hq 0 (by omega)]
    | succ j =>
      rw [coeff_polyMul_succ, coeff_polyMul_succ, hp 0 (by omega), hq (j + 1) hj,
        eqBelow_polyMul n _ _ _ _ (eqBelow_tail hp) (eqBelow_mono hq (Nat.le_succ n)) j
          (by omega)]

theorem eqBelow_polyProd_map {α : Type} (n : Nat) (f g : α → List Nat) :
    ∀ l : List α, (∀ x ∈ l, EqBelow n (f x) (g x)) →
      EqBelow n (polyProd (l.map f)) (polyProd (l.map g))
  | [], _ => eqBelow_refl _ _
  | x :: l, h => eqBelow_polyMul n _ _ _ _ (h x (List.Mem.head _))
      (eqBelow_polyProd_map n f g l fun y hy => h y (List.Mem.tail _ hy))

theorem eqBelow_shiftBy (k n : Nat) (p q : List Nat) (h : EqBelow n p q) :
    EqBelow (k + n) (shiftBy k p) (shiftBy k q) := fun j hj => by
  by_cases hjk : j < k
  · rw [coeff_shiftBy_lt _ _ _ hjk, coeff_shiftBy_lt _ _ _ hjk]
  · obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
    rw [coeff_shiftBy_add, coeff_shiftBy_add]; exact h i (by omega)

/-- First difference of a product, left factor. -/
theorem coeff_polyMul_diff_left : ∀ (j : Nat) (a a' b b' : List Nat) (d : Nat),
    EqBelow j a a' → coeff a j = coeff a' j + d → EqBelow (j + 1) b b' →
    coeff (polyMul a b) j = coeff (polyMul a' b') j + d * coeff b 0
  | 0, a, a', b, b', d, _, hd, hb => by
    rw [coeff_polyMul_zero, coeff_polyMul_zero, hd, hb 0 (by omega), Nat.add_mul]
  | j + 1, a, a', b, b', d, ha, hd, hb => by
    rw [coeff_polyMul_succ, coeff_polyMul_succ, ha 0 (by omega), hb (j + 1) (by omega),
      coeff_polyMul_diff_left j a.tail a'.tail b b' d (eqBelow_tail ha)
        (by rw [coeff_tail, coeff_tail]; exact hd) (eqBelow_mono hb (Nat.le_succ _)),
      Nat.add_assoc]

/-- First difference of a product, right factor. -/
theorem coeff_polyMul_diff_right (j : Nat) (a a' b b' : List Nat) (e : Nat)
    (ha : EqBelow (j + 1) a a') (hb : EqBelow j b b') (he : coeff b j = coeff b' j + e) :
    coeff (polyMul a b) j = coeff (polyMul a' b') j + coeff a 0 * e := by
  cases j with
  | zero => rw [coeff_polyMul_zero, coeff_polyMul_zero, he, ha 0 (by omega), Nat.mul_add]
  | succ j =>
    rw [coeff_polyMul_succ, coeff_polyMul_succ, he, ha 0 (by omega),
      eqBelow_polyMul (j + 1) _ _ _ _ (eqBelow_tail ha) hb j (by omega), Nat.mul_add]
    omega

/-- If `a ≡ a'`, `b ≡ b' (mod q^n)` have constant term `1`, the coefficient of `q^n`
of the product differs by the sum of the differences. -/
theorem coeff_polyMul_diff (n : Nat) (a a' b b' : List Nat) (d e : Nat)
    (ha : EqBelow n a a') (hb : EqBelow n b b') (hd : coeff a n = coeff a' n + d)
    (he : coeff b n = coeff b' n + e) (ha0 : coeff a' 0 = 1) (hb0 : coeff b 0 = 1) :
    coeff (polyMul a b) n = coeff (polyMul a' b') n + d + e := by
  rw [coeff_polyMul_diff_left n a a' b b d ha hd (eqBelow_refl _ _),
    coeff_polyMul_diff_right n a' a' b b' e (eqBelow_refl _ _) hb he, ha0, hb0]
  omega

theorem mem_map_rankPoly_coeff_zero' {α : Type} (l : List α) (f : α → List Nat)
    (h : ∀ x ∈ l, coeff (f x) 0 = 1) : ∀ p ∈ l.map f, coeff p 0 = 1 := by
  intro p hp
  rw [List.mem_map] at hp
  match hp with
  | ⟨x, hx, e⟩ => exact e ▸ h x hx

theorem coeff_polyProd_diff {α : Type} (n : Nat) (f g : α → List Nat) (d : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, EqBelow n (f x) (g x)) →
      (∀ x ∈ l, coeff (f x) n = coeff (g x) n + d x) →
      (∀ x ∈ l, coeff (f x) 0 = 1) → (∀ x ∈ l, coeff (g x) 0 = 1) →
      coeff (polyProd (l.map f)) n = coeff (polyProd (l.map g)) n + sumList (l.map d)
  | [], _, _, _, _ => rfl
  | x :: l, h1, h2, h3, h4 => by
    have t1 : ∀ y ∈ l, EqBelow n (f y) (g y) := fun y hy => h1 y (List.Mem.tail _ hy)
    have t2 : ∀ y ∈ l, coeff (f y) n = coeff (g y) n + d y := fun y hy => h2 y (List.Mem.tail _ hy)
    have t3 : ∀ y ∈ l, coeff (f y) 0 = 1 := fun y hy => h3 y (List.Mem.tail _ hy)
    have t4 : ∀ y ∈ l, coeff (g y) 0 = 1 := fun y hy => h4 y (List.Mem.tail _ hy)
    have hP0 : coeff (polyProd (l.map f)) 0 = 1 :=
      coeff_polyProd_zero _ (mem_map_rankPoly_coeff_zero' l f t3)
    show coeff (polyMul (f x) (polyProd (l.map f))) n =
      coeff (polyMul (g x) (polyProd (l.map g))) n + (d x + sumList (l.map d))
    rw [coeff_polyMul_diff n _ _ _ _ (d x) (sumList (l.map d)) (h1 x (List.Mem.head _))
      (eqBelow_polyProd_map n f g l t1) (h2 x (List.Mem.head _))
      (coeff_polyProd_diff n f g d l t1 t2 t3 t4) (h4 x (List.Mem.head _)) hP0]
    omega

/-! ## The truncation lemma -/

/-- `trunc m T`: the subtree of the vertices of `T` at depth `≤ m` (the root has depth `0`).
In the paper's notation (root at depth `1`) it is `T_{(m+1)}`. -/
def trunc : Nat → Tree → Tree
  | 0, _ => node []
  | m + 1, node ts => node (ts.map (trunc m))

/-- Number of vertices of `T` at depth `k` (the root has depth `0`). -/
def level : Nat → Tree → Nat
  | 0, _ => 1
  | k + 1, node ts => sumList (ts.map (level k))

theorem eqBelow_one_rankPoly (S T U V : Tree) : EqBelow 1 (rankPoly S T) (rankPoly U V) :=
  fun j hj => by
    rw [show j = 0 by omega, coeff_rankPoly_zero, coeff_rankPoly_zero]

theorem coeff_zero_of_mem_map' (l : List Tree) (S : Tree) :
    ∀ p ∈ l.map (fun t => rankPoly S t), coeff p 0 = 1 :=
  mem_map_rankPoly_coeff_zero _ _ (fun t => coeff_rankPoly_zero S t)

/-- **Truncation lemma.** The coefficients `c_j(S,T)`, `j ≤ m + 1`, only depend on the
vertices of `T` at depth `≤ m`: the ideals of `V(S)^op × V(T)` with at most `m + 1`
elements live in `V(S)^op × trunc m T`. -/
theorem eqBelow_trunc : ∀ (m : Nat) (S T : Tree),
    EqBelow (m + 2) (rankPoly S T) (rankPoly S (trunc m T))
  | 0, node ss, node ts => by
    show EqBelow 2 (rankPoly (node ss) (node ts)) (rankPoly (node ss) (node []))
    rw [rankPoly.eq_1 ss ts, rankPoly.eq_1 ss []]
    have hA : EqBelow 2 (polyProd (ss.map fun s => rankPoly s (node ts)))
        (polyProd (ss.map fun s => rankPoly s (node []))) :=
      eqBelow_polyProd_map 2 _ _ ss fun s hs => by
        have := size_lt_of_mem hs
        exact eqBelow_trunc 0 s (node ts)
    have hB : EqBelow 1 (polyProd (ts.map fun t => rankPoly (node ss) t))
        (polyProd (([] : List Tree).map fun t => rankPoly (node ss) t)) := fun j hj => by
      rw [show j = 0 by omega, coeff_polyProd_zero _ (coeff_zero_of_mem_map' ts _)]
      rfl
    have hn := size_pos (node ss)
    exact eqBelow_polyAdd hA (eqBelow_mono (eqBelow_shiftBy _ 1 _ _ hB) (by omega))
  | m + 1, node ss, node ts => by
    show EqBelow (m + 1 + 2) (rankPoly (node ss) (node ts))
      (rankPoly (node ss) (node (ts.map (trunc m))))
    rw [rankPoly.eq_1 ss ts, rankPoly.eq_1 ss (ts.map (trunc m)), List.map_map]
    have hA : EqBelow (m + 1 + 2) (polyProd (ss.map fun s => rankPoly s (node ts)))
        (polyProd (ss.map fun s => rankPoly s (node (ts.map (trunc m))))) :=
      eqBelow_polyProd_map _ _ _ ss fun s hs => by
        have := size_lt_of_mem hs
        exact eqBelow_trunc (m + 1) s (node ts)
    have hB : EqBelow (m + 2) (polyProd (ts.map fun t => rankPoly (node ss) t))
        (polyProd (ts.map ((fun t => rankPoly (node ss) t) ∘ trunc m))) :=
      eqBelow_polyProd_map _ _ _ ts fun t _ => eqBelow_trunc m (node ss) t
    have hn := size_pos (node ss)
    exact eqBelow_polyAdd hA (eqBelow_mono (eqBelow_shiftBy _ _ _ _ hB) (by omega))
termination_by m S _ => m + S.size
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp [size] at *; omega)
    | omega

theorem sumList_map_level_zero : ∀ l : List Tree, sumList (l.map (level 0)) = l.length
  | [] => rfl
  | _ :: l => by
    show 1 + sumList (l.map (level 0)) = l.length + 1
    rw [sumList_map_level_zero l]; omega

theorem coeff_rankPoly_nil_nil_two : coeff (rankPoly (node []) (node [])) 2 = 0 := by
  rw [rankPoly.eq_1, size_nil]; rfl

/-- **The first coefficient that sees depth `m + 1`.** An ideal of size `m + 2` of
`V(S)^op × V(T)` that is not contained in `V(S)^op × trunc m T` is the principal ideal
`{v} × [root, u]` of a leaf `v` of `S` and a vertex `u` of `T` at depth `m + 1`. -/
theorem coeff_trunc_next : ∀ (m : Nat) (S T : Tree),
    coeff (rankPoly S T) (m + 2) =
      coeff (rankPoly S (trunc m T)) (m + 2) + leaves S * level (m + 1) T
  | 0, node [], node ts => by
    show coeff (rankPoly (node []) (node ts)) 2 =
      coeff (rankPoly (node []) (node [])) 2 + leaves (node []) * sumList (ts.map (level 0))
    rw [coeff_rankPoly_nil_nil_two, sumList_map_level_zero, leaves_nil, rankPoly.eq_1 [] ts,
      coeff_polyAdd, size_nil, show (2 : Nat) = 1 + 1 from rfl, coeff_shiftBy_add,
      coeff_polyProd_one _ (coeff_zero_of_mem_map' ts _), List.map_map]
    have : ts.map ((fun p => coeff p 1) ∘ fun t => rankPoly (node []) t) = ts.map fun _ => 1 :=
      List.map_congr_left fun t _ => by
        show coeff (rankPoly (node []) t) 1 = 1
        rw [coeff_rankPoly_one, leaves_nil]
    rw [this, sumList_map_one]
    show 0 + ts.length = 0 + 1 * ts.length
    omega
  | m + 1, node [], node ts => by
    show coeff (rankPoly (node []) (node ts)) (m + 1 + 2) =
      coeff (rankPoly (node []) (node (ts.map (trunc m)))) (m + 1 + 2) +
        leaves (node []) * sumList (ts.map (level (m + 1)))
    rw [rankPoly.eq_1 [] ts, rankPoly.eq_1 [] (ts.map (trunc m)), coeff_polyAdd, coeff_polyAdd,
      size_nil, show m + 1 + 2 = 1 + (m + 2) by omega, coeff_shiftBy_add, coeff_shiftBy_add,
      List.map_map, leaves_nil]
    have hd := coeff_polyProd_diff (m + 2) (fun t => rankPoly (node []) t)
      ((fun t => rankPoly (node []) t) ∘ trunc m) (fun t => leaves (node []) * level (m + 1) t) ts
      (fun t _ => eqBelow_trunc m (node []) t)
      (fun t _ => coeff_trunc_next m (node []) t)
      (fun t _ => coeff_rankPoly_zero _ _) (fun t _ => coeff_rankPoly_zero _ _)
    rw [hd, sumList_map_mul_left, leaves_nil]
    show 0 + _ = 0 + _ + _
    omega
  | 0, node (s :: ss), node ts => by
    show coeff (rankPoly (node (s :: ss)) (node ts)) 2 =
      coeff (rankPoly (node (s :: ss)) (node [])) 2 + leaves (node (s :: ss)) * level 1 (node ts)
    rw [rankPoly.eq_1 (s :: ss) ts, rankPoly.eq_1 (s :: ss) [], coeff_polyAdd, coeff_polyAdd]
    have hd := coeff_polyProd_diff 2 (fun x => rankPoly x (node ts))
      (fun x => rankPoly x (node [])) (fun x => leaves x * level 1 (node ts)) (s :: ss)
      (fun x hx => by have := size_lt_of_mem hx; exact eqBelow_trunc 0 x (node ts))
      (fun x hx => by have := size_lt_of_mem hx; exact coeff_trunc_next 0 x (node ts))
      (fun x _ => coeff_rankPoly_zero _ _) (fun x _ => coeff_rankPoly_zero _ _)
    have hB : EqBelow 1 (polyProd (ts.map fun t => rankPoly (node (s :: ss)) t))
        (polyProd (([] : List Tree).map fun t => rankPoly (node (s :: ss)) t)) := fun j hj => by
      rw [show j = 0 by omega, coeff_polyProd_zero _ (coeff_zero_of_mem_map' ts _)]
      rfl
    have hn : 2 ≤ (node (s :: ss)).size := by
      have := size_pos s; simp only [size, List.map, sumList]; omega
    have hS := eqBelow_shiftBy (node (s :: ss)).size 1 _ _ hB 2 (by omega)
    rw [hd, hS, sumList_map_mul_right, leaves_cons]
    omega
  | m + 1, node (s :: ss), node ts => by
    show coeff (rankPoly (node (s :: ss)) (node ts)) (m + 1 + 2) =
      coeff (rankPoly (node (s :: ss)) (node (ts.map (trunc m)))) (m + 1 + 2) +
        leaves (node (s :: ss)) * level (m + 1 + 1) (node ts)
    rw [rankPoly.eq_1 (s :: ss) ts, rankPoly.eq_1 (s :: ss) (ts.map (trunc m)), coeff_polyAdd,
      coeff_polyAdd, List.map_map]
    have hd := coeff_polyProd_diff (m + 1 + 2) (fun x => rankPoly x (node ts))
      (fun x => rankPoly x (node (ts.map (trunc m))))
      (fun x => leaves x * level (m + 1 + 1) (node ts)) (s :: ss)
      (fun x hx => by have := size_lt_of_mem hx; exact eqBelow_trunc (m + 1) x (node ts))
      (fun x hx => by have := size_lt_of_mem hx; exact coeff_trunc_next (m + 1) x (node ts))
      (fun x _ => coeff_rankPoly_zero _ _) (fun x _ => coeff_rankPoly_zero _ _)
    have hB : EqBelow (m + 2) (polyProd (ts.map fun t => rankPoly (node (s :: ss)) t))
        (polyProd (ts.map ((fun t => rankPoly (node (s :: ss)) t) ∘ trunc m))) :=
      eqBelow_polyProd_map _ _ _ ts fun t _ => eqBelow_trunc m (node (s :: ss)) t
    have hn : 2 ≤ (node (s :: ss)).size := by
      have := size_pos s; simp only [size, List.map, sumList]; omega
    have hS := eqBelow_shiftBy (node (s :: ss)).size _ _ _ hB (m + 1 + 2) (by omega)
    rw [hd, hS, sumList_map_mul_right, leaves_cons]
    omega
termination_by m S _ => m + S.size
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp [size] at *; omega)
    | omega

/-! ## The first argument: a root with one child -/

/-- If the root of `S = C₁[S']` has a single child, `F_{S,T} ≡ F_{S',T} (mod q^{|V(S)|})`:
the ideals not containing `(root S, root T)` are those of `V(S')^op × V(T)`. -/
theorem eqBelow_single (S' : Tree) : ∀ T : Tree,
    EqBelow (node [S']).size (rankPoly (node [S']) T) (rankPoly S' T)
  | node ts => fun j hj => by
    rw [rankPoly.eq_1 [S'] ts, coeff_polyAdd, coeff_shiftBy_lt _ _ _ hj, Nat.add_zero]
    show coeff (polyMul (rankPoly S' (node ts)) [1]) j = _
    rw [polyMul_one]

/-! ## Stems -/

/-- `stem a X`: a chain of `a` vertices below the root of `X`. -/
def stem : Nat → Tree → Tree
  | 0, X => X
  | a + 1, X => node [stem a X]

theorem size_stem (X : Tree) : ∀ a : Nat, (stem a X).size = a + X.size
  | 0 => by show X.size = 0 + X.size; omega
  | a + 1 => by
    have := size_stem X a
    show (node [stem a X]).size = a + 1 + X.size
    simp only [size, List.map, sumList]; omega

theorem leaves_stem (X : Tree) : ∀ a : Nat, leaves (stem a X) = leaves X
  | 0 => rfl
  | a + 1 => by
    show leaves (node [stem a X]) = leaves X
    rw [leaves_cons, List.map_cons, List.map_nil, sumList, sumList, leaves_stem X a,
      Nat.add_zero]

theorem trunc_stem (X : Tree) : ∀ a b : Nat, a ≤ b → trunc a (stem b X) = chain a
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (by omega)
  | a + 1, b + 1, h => by
    show node ([stem b X].map (trunc a)) = node [chain a]
    rw [List.map_cons, List.map_nil, trunc_stem X a b (by omega)]

theorem level_stem_le (X : Tree) : ∀ k b : Nat, k ≤ b → level k (stem b X) = 1
  | 0, _, _ => rfl
  | k + 1, 0, h => absurd h (by omega)
  | k + 1, b + 1, h => by
    show sumList ([stem b X].map (level k)) = 1
    rw [List.map_cons, List.map_nil, sumList, sumList, level_stem_le X k b (by omega)]

theorem level_stem_succ (X : Tree) : ∀ a : Nat, level (a + 1) (stem a X) = level 1 X
  | 0 => rfl
  | a + 1 => by
    show sumList ([stem a X].map (level (a + 1))) = level 1 X
    rw [List.map_cons, List.map_nil, sumList, sumList, level_stem_succ X a, Nat.add_zero]

theorem level_one (xs : List Tree) : level 1 (node xs) = xs.length :=
  sumList_map_level_zero xs

/-- Lengthening the stem does not change the coefficients below `|V(X)| + a + 1`. -/
theorem eqBelow_stem (X U : Tree) (a : Nat) : ∀ b : Nat, a ≤ b →
    EqBelow (X.size + a + 1) (rankPoly (stem b X) U) (rankPoly (stem a X) U)
  | 0, h => by
    rw [show a = 0 by omega]; exact eqBelow_refl _ _
  | b + 1, h => by
    by_cases hab : a = b + 1
    · rw [hab]; exact eqBelow_refl _ _
    · have h1 : EqBelow (X.size + a + 1) (rankPoly (stem (b + 1) X) U) (rankPoly (stem b X) U) :=
        eqBelow_mono (eqBelow_single (stem b X) U) (by
          show X.size + a + 1 ≤ (stem (b + 1) X).size
          rw [size_stem]; omega)
      exact eqBelow_trans h1 (eqBelow_stem X U a b (by omega))

/-! ## Same top, different stems -/

/-- **Stem comparison.** If `F_{S,T}` is palindromic and both `S` and `T` start with a
chain of `a + 1` vertices (`trunc a S = trunc a T = chain a`), then
`c_{a+2}(S, L) + w_S · δ(T) = c_{a+2}(T, L) + w_T · δ(S)`, with `L = chain a` and
`δ = level (a + 1)` the number of vertices at depth `a + 1`. -/
theorem palindromic_stem_coeff {S T : Tree} (a : Nat) (h : Palindromic (rankPoly S T))
    (hS : trunc a S = chain a) (hT : trunc a T = chain a) :
    coeff (rankPoly S (chain a)) (a + 2) + leaves S * level (a + 1) T =
      coeff (rankPoly T (chain a)) (a + 2) + leaves T * level (a + 1) S := by
  rw [palindromic_iff_comm] at h
  have h1 := coeff_trunc_next a S T
  have h2 := coeff_trunc_next a T S
  rw [hT] at h1
  rw [hS] at h2
  rw [← h1, ← h2, h]

/-- **The conjecture for two trees with the same top and different stems**: if the root
of `X` has at least two children and `a ≠ b`, then `F_{stem a X, stem b X}` is not
palindromic. (For `X = St_2`, `a = 4`, `b = 5` the first asymmetric coefficient is `c₆`.) -/
theorem not_palindromic_stem_lt (xs : List Tree) (hxs : 2 ≤ xs.length) {a b : Nat}
    (hab : a < b) : ¬ Palindromic (rankPoly (stem a (node xs)) (stem b (node xs))) := by
  intro h
  have key := palindromic_stem_coeff a h (trunc_stem _ a a (Nat.le_refl a))
    (trunc_stem _ a b (Nat.le_of_lt hab))
  rw [level_stem_le _ (a + 1) b hab, level_stem_succ, level_one, leaves_stem, leaves_stem] at key
  have hX : 2 ≤ (node xs).size := by
    have : 1 ≤ sumList (xs.map size) := by
      cases xs with
      | nil => simp at hxs
      | cons x xs' => have := size_pos x; simp only [List.map, sumList]; omega
    simp only [size]; omega
  have h3 := eqBelow_stem (node xs) (chain a) a b (Nat.le_of_lt hab) (a + 2) (by omega)
  have hw := leaves_pos (node xs)
  have hm : leaves (node xs) * 2 ≤ leaves (node xs) * xs.length := Nat.mul_le_mul_left _ hxs
  omega

theorem not_palindromic_stem (xs : List Tree) (hxs : 2 ≤ xs.length) {a b : Nat}
    (hab : a ≠ b) : ¬ Palindromic (rankPoly (stem a (node xs)) (stem b (node xs))) := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact not_palindromic_stem_lt xs hxs h
  · exact fun hp => not_palindromic_stem_lt xs hxs h (palindromic_symm hp)

/-! ## A structurally recursive evaluator

`rankPoly` is defined by well-founded recursion, so the kernel does not evaluate it.
`rankPolyF k` is the same recursion with fuel `k`; it agrees with `rankPoly` as soon as
`k ≥ |V(S)| + |V(T)|` (`rankPolyF_eq`), and `decide +kernel` evaluates it (without
`native_decide`, so no extra axiom). -/

def sizeF : Nat → Tree → Nat
  | 0, _ => 0
  | k + 1, node cs => 1 + sumList (cs.map (sizeF k))

theorem sizeF_eq : ∀ (k : Nat) (T : Tree), T.size ≤ k → sizeF k T = T.size
  | 0, T, h => absurd h (by have := size_pos T; omega)
  | k + 1, node cs, h => by
    show 1 + sumList (cs.map (sizeF k)) = (node cs).size
    have hm : cs.map (sizeF k) = cs.map size := List.map_congr_left fun c hc => by
      have := size_lt_of_mem hc
      exact sizeF_eq k c (by omega)
    rw [hm]; simp only [size]

def rankPolyF : Nat → Tree → Tree → List Nat
  | 0, _, _ => []
  | k + 1, node ss, node ts =>
    polyAdd (polyProd (ss.map fun s => rankPolyF k s (node ts)))
      (shiftBy (sizeF k (node ss)) (polyProd (ts.map fun t => rankPolyF k (node ss) t)))

theorem rankPolyF_eq : ∀ (k : Nat) (S T : Tree), S.size + T.size ≤ k →
    rankPolyF k S T = rankPoly S T
  | 0, S, T, h => absurd h (by have := size_pos S; omega)
  | k + 1, node ss, node ts, h => by
    show polyAdd (polyProd (ss.map fun s => rankPolyF k s (node ts)))
      (shiftBy (sizeF k (node ss)) (polyProd (ts.map fun t => rankPolyF k (node ss) t))) = _
    rw [rankPoly.eq_1 ss ts, sizeF_eq k (node ss) (by have := size_pos (node ts); omega)]
    have h1 : (ss.map fun s => rankPolyF k s (node ts)) = ss.map fun s => rankPoly s (node ts) :=
      List.map_congr_left fun s hs => by
        have := size_lt_of_mem hs
        exact rankPolyF_eq k s (node ts) (by omega)
    have h2 : (ts.map fun t => rankPolyF k (node ss) t) = ts.map fun t => rankPoly (node ss) t :=
      List.map_congr_left fun t ht => by
        have := size_lt_of_mem ht
        exact rankPolyF_eq k (node ss) t (by omega)
    rw [h1, h2]

/-! ## `Y = C₁[St₂]` against the spiders `C₂[L₂, L_{b+1}]`

Here `c₁ = 2`, `c₂ = 5`, `c₃ = 11` on both sides and, for `b ≥ 3`, also `c₄ = 21`: the
first asymmetric coefficient is `c₅`. The truncation lemma shows that `c₅` no longer
depends on `b` once `b ≥ 4`, which reduces the whole family to five computations. -/

/-- `Y = C₁[St₂]`, four vertices. -/
def Yt : Tree := node [node [node [], node []]]

/-- The spider `C₂[L₂, L_{b+1}]` (`chain b` has `b + 1` vertices). -/
def spi (b : Nat) : Tree := node [chain 1, chain b]

theorem chain_eq_stem : ∀ b : Nat, chain b = stem b (node [])
  | 0 => rfl
  | b + 1 => by
    show node [chain b] = node [stem b (node [])]
    rw [chain_eq_stem b]

theorem size_Yt : Yt.size = 4 := by simp [Yt, size, sumList]

theorem size_spi (b : Nat) : (spi b).size = b + 4 := by
  simp only [spi, size, List.map, sumList, size_chain]; omega

/-- If the root of `S` has children `ss`, `F_{S,T} ≡ ∏ F_{s,T} (mod q^{|V(S)|})`. -/
theorem eqBelow_root (ss : List Tree) : ∀ T : Tree,
    EqBelow (node ss).size (rankPoly (node ss) T) (polyProd (ss.map fun s => rankPoly s T))
  | node ts => fun j hj => by
    rw [rankPoly.eq_1 ss ts, coeff_polyAdd, coeff_shiftBy_lt _ _ _ hj, Nat.add_zero]

theorem trunc_spi (b : Nat) (hb : 3 ≤ b) : trunc 4 (spi b) = spi 3 := by
  show node ([chain 1, chain b].map (trunc 3)) = node [chain 1, chain 3]
  rw [List.map_cons, List.map_cons, List.map_nil, chain_eq_stem b, trunc_stem _ 3 b hb]
  rfl

theorem coeff_Y_spi_stable (b : Nat) (hb : 3 ≤ b) :
    coeff (rankPoly Yt (spi b)) 5 = coeff (rankPoly Yt (spi 3)) 5 := by
  have h := eqBelow_trunc 4 Yt (spi b) 5 (by omega)
  rw [trunc_spi b hb] at h
  exact h

theorem coeff_spi_Y_stable (b : Nat) (hb : 4 ≤ b) :
    coeff (rankPoly (spi b) Yt) 5 = coeff (rankPoly (spi 4) Yt) 5 := by
  have hq : EqBelow 6 (rankPoly (chain b) Yt) (rankPoly (chain 4) Yt) := by
    have h := eqBelow_stem (node []) Yt 4 b hb
    rw [size_nil, ← chain_eq_stem, ← chain_eq_stem] at h
    exact h
  have hP : EqBelow 6 (polyProd ([chain 1, chain b].map fun s => rankPoly s Yt))
      (polyProd ([chain 1, chain 4].map fun s => rankPoly s Yt)) :=
    eqBelow_polyMul 6 _ _ _ _ (eqBelow_refl _ _) (eqBelow_polyMul 6 _ _ _ _ hq (eqBelow_refl _ _))
  have r1 := eqBelow_root [chain 1, chain b] Yt 5 (by
    show 5 < (spi b).size
    rw [size_spi]; omega)
  have r2 := eqBelow_root [chain 1, chain 4] Yt 5 (by
    show 5 < (spi 4).size
    rw [size_spi]; omega)
  exact r1.trans ((hP 5 (by omega)).trans r2.symm)

theorem rankPoly_Y_spi_F (b : Nat) (hb : b ≤ 4) : rankPoly Yt (spi b) = rankPolyF 20 Yt (spi b) :=
  (rankPolyF_eq 20 _ _ (by rw [size_Yt, size_spi]; omega)).symm

theorem rankPoly_spi_Y_F (b : Nat) (hb : b ≤ 4) : rankPoly (spi b) Yt = rankPolyF 20 (spi b) Yt :=
  (rankPolyF_eq 20 _ _ (by rw [size_Yt, size_spi]; omega)).symm

theorem coeff_Y_spi3 : coeff (rankPolyF 20 Yt (spi 3)) 5 = 38 := by decide +kernel

theorem coeff_spi4_Y : coeff (rankPolyF 20 (spi 4) Yt) 5 = 35 := by decide +kernel

theorem not_pal_Y_spi_small : ∀ b : Nat, b ≤ 3 → ¬ (rankPolyF 20 Yt (spi b)).reverse =
    rankPolyF 20 Yt (spi b)
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | b + 4, h => absurd h (by omega)

/-- **`F_{Y, C₂[L₂, L_c]}` is not palindromic for any `c ≥ 1`** (`c = b + 1`). For `c ≥ 4`
the first asymmetric coefficient is `c₅` (`38` against `34` or `35`), beyond what the
general necessary conditions see. -/
theorem not_palindromic_Y_spi (b : Nat) : ¬ Palindromic (rankPoly Yt (spi b)) := by
  intro h0
  have h := (palindromic_iff_comm _ _).mp h0
  by_cases hb : b ≤ 3
  · apply not_pal_Y_spi_small b hb
    rw [← rankPoly_Y_spi_F b (by omega)]
    exact h0
  · have h1 := coeff_Y_spi_stable b (by omega)
    have h2 := coeff_spi_Y_stable b (by omega)
    rw [rankPoly_Y_spi_F 3 (by omega), coeff_Y_spi3, h] at h1
    rw [rankPoly_spi_Y_F 4 (by omega), coeff_spi4_Y, h1] at h2
    exact absurd h2 (by decide)

/-! ## A truncated evaluator

`rankPolyT K k S T` runs the `q`-recursion keeping only the coefficients of `q^j`,
`j < K`. The kernel evaluates it much faster than `rankPolyF` when only low coefficients
are needed. -/

theorem coeff_take : ∀ (K j : Nat) (p : List Nat), j < K → coeff (p.take K) j = coeff p j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, [], _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | K + 1, j + 1, _ :: p, h => coeff_take K j p (by omega)

theorem eqBelow_take (K : Nat) (p : List Nat) : EqBelow K (p.take K) p :=
  fun j hj => coeff_take K j p hj

/-- Product of a list of polynomials, truncated modulo `q^K` after each multiplication. -/
def polyProdT (K : Nat) : List (List Nat) → List Nat
  | [] => [1]
  | p :: ps => (polyMul p (polyProdT K ps)).take K

theorem eqBelow_polyProdT {α : Type} (K : Nat) (f g : α → List Nat) :
    ∀ l : List α, (∀ x ∈ l, EqBelow K (f x) (g x)) →
      EqBelow K (polyProdT K (l.map f)) (polyProd (l.map g))
  | [], _ => eqBelow_refl _ _
  | x :: l, h => eqBelow_trans (eqBelow_take K _)
      (eqBelow_polyMul K _ _ _ _ (h x (List.Mem.head _))
        (eqBelow_polyProdT K f g l fun y hy => h y (List.Mem.tail _ hy)))

def rankPolyT (K : Nat) : Nat → Tree → Tree → List Nat
  | 0, _, _ => []
  | k + 1, node ss, node ts =>
    (polyAdd (polyProdT K (ss.map fun s => rankPolyT K k s (node ts)))
      (shiftBy (sizeF k (node ss)) (polyProdT K (ts.map fun t => rankPolyT K k (node ss) t)))).take K

theorem eqBelow_rankPolyT (K : Nat) : ∀ (k : Nat) (S T : Tree), S.size + T.size ≤ k →
    EqBelow K (rankPolyT K k S T) (rankPoly S T)
  | 0, S, T, h => absurd h (by have := size_pos S; omega)
  | k + 1, node ss, node ts, h => by
    show EqBelow K ((polyAdd (polyProdT K (ss.map fun s => rankPolyT K k s (node ts)))
      (shiftBy (sizeF k (node ss))
        (polyProdT K (ts.map fun t => rankPolyT K k (node ss) t)))).take K) _
    rw [rankPoly.eq_1 ss ts, sizeF_eq k (node ss) (by have := size_pos (node ts); omega)]
    refine eqBelow_trans (eqBelow_take K _) (eqBelow_polyAdd ?_ ?_)
    · exact eqBelow_polyProdT K _ _ ss fun s hs => by
        have := size_lt_of_mem hs
        exact eqBelow_rankPolyT K k s (node ts) (by omega)
    · exact eqBelow_mono (eqBelow_shiftBy _ K _ _ (eqBelow_polyProdT K _ _ ts fun t ht => by
        have := size_lt_of_mem ht
        exact eqBelow_rankPolyT K k (node ss) t (by omega))) (by omega)

/-- The coefficient `c_j(S,T)`, `j < K`, computed by the truncated recursion. -/
theorem coeff_rankPolyT {K k j : Nat} {S T : Tree} (hj : j < K) (hk : S.size + T.size ≤ k) :
    coeff (rankPoly S T) j = coeff (rankPolyT K k S T) j :=
  (eqBelow_rankPolyT K k S T hk j hj).symm

theorem leaves_chain : ∀ n : Nat, leaves (chain n) = 1
  | 0 => leaves_nil
  | n + 1 => by
    show leaves (node [chain n]) = 1
    rw [leaves_cons, List.map_cons, List.map_nil, sumList, sumList, leaves_chain n]

theorem eqBelow_symm {n : Nat} {p q : List Nat} (h : EqBelow n p q) : EqBelow n q p :=
  fun j hj => (h j hj).symm

theorem trunc_chain_ge (m b : Nat) (h : m ≤ b) : trunc m (chain b) = chain m := by
  rw [chain_eq_stem b]; exact trunc_stem _ m b h


theorem not_pal_of_coeff {S T : Tree} (j : Nat)
    (h : coeff (rankPoly S T) j ≠ coeff (rankPoly T S) j) : ¬ Palindromic (rankPoly S T) :=
  fun hp => h (by rw [(palindromic_iff_comm S T).mp hp])


/-! ## Stabilisation of the stem -/

/-- Lengthening the stem of the first tree does not change `c_j`, `j ≤ k + 1`. -/
theorem coeff_stem_left_stable (X U : Tree) {k k' j : Nat} (hk : k ≤ k') (hj : j ≤ k + 1) :
    coeff (rankPoly (stem k' X) U) j = coeff (rankPoly (stem k X) U) j :=
  eqBelow_stem X U k k' hk j (by have := size_pos X; omega)

/-- Lengthening the stem of the second tree does not change `c_j`, `j ≤ k + 1`: these
coefficients only see `trunc k (stem k' X) = chain k`. -/
theorem coeff_stem_right_stable (X U : Tree) {k k' j : Nat} (hk : k ≤ k') (hj : j ≤ k + 1) :
    coeff (rankPoly U (stem k' X)) j = coeff (rankPoly U (stem k X)) j := by
  have h1 := eqBelow_trunc k U (stem k' X) j (by omega)
  have h2 := eqBelow_trunc k U (stem k X) j (by omega)
  rw [trunc_stem X k k' hk] at h1
  rw [trunc_stem X k k (Nat.le_refl k)] at h2
  rw [h1, h2]

/-- **Stabilisation.** If the first tree is `stem k X` and `c_j` is asymmetric for some
`j ≤ k + 1`, then `F_{stem k' X, U}` is not palindromic for any `k' ≥ k`. -/
theorem not_palindromic_stem_of_coeff (X U : Tree) {k j : Nat} (hj : j ≤ k + 1)
    (h : coeff (rankPoly (stem k X) U) j ≠ coeff (rankPoly U (stem k X)) j) :
    ∀ k', k ≤ k' → ¬ Palindromic (rankPoly (stem k' X) U) := fun k' hk =>
  not_pal_of_coeff j (by
    rw [coeff_stem_left_stable X U hk hj, coeff_stem_right_stable X U hk hj]
    exact h)

/-! ## The low coefficients of a palindromic pair `(stem k X, U)`

`c_j(U, L_{j})` (the coefficient `h_j(U)` of the hook series of `U`) is written
`coeff (rankPoly U (chain j)) j`, since `chain j` has `j + 1` vertices. -/

theorem level_chain_succ (k : Nat) : level (k + 1) (chain (k + 1)) = 1 := by
  rw [chain_eq_stem]; exact level_stem_le _ (k + 1) (k + 1) (Nat.le_refl _)

/-- `c_j(U, L_{k+1}) = c_j(U, L_{j})` for `j ≤ k + 1`. -/
theorem coeff_chain_stable (U : Tree) {k j : Nat} (hj : j ≤ k + 1) :
    coeff (rankPoly U (chain k)) j = coeff (rankPoly U (chain j)) j := by
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · rw [show j = 0 by omega, coeff_rankPoly_zero, coeff_rankPoly_zero]
  · -- both equal `c_j(U, chain (j - 1))`
    have e1 := eqBelow_trunc (j - 1) U (chain k) j (by omega)
    have e2 := eqBelow_trunc (j - 1) U (chain j) j (by omega)
    rw [trunc_chain_ge (j - 1) k (by omega)] at e1
    rw [trunc_chain_ge (j - 1) j (by omega)] at e2
    rw [e1, e2]

/-- If `F_{stem k X, U}` is palindromic, `c_j(stem k X, U) = h_j(U)` for `j ≤ k + 1`. -/
theorem palindromic_stem_low (X U : Tree) {k : Nat}
    (h : Palindromic (rankPoly (stem k X) U)) :
    ∀ j, j ≤ k + 1 → coeff (rankPoly (stem k X) U) j = coeff (rankPoly U (chain j)) j := by
  intro j hj
  rw [(palindromic_iff_comm _ _).mp h]
  have e := eqBelow_trunc k U (stem k X) j (by omega)
  rw [trunc_stem X k k (Nat.le_refl k)] at e
  rw [e, coeff_chain_stable U hj]

/-- If `F_{stem k X, U}` is palindromic and the root of `X` has `r` children, then
`c_{k+2}(stem k X, U) = h_{k+2}(U) + w_U (r - 1)` (written without subtraction). -/
theorem palindromic_stem_next (xs : List Tree) (U : Tree) {k : Nat}
    (h : Palindromic (rankPoly (stem k (node xs)) U)) :
    coeff (rankPoly (stem k (node xs)) U) (k + 2) + leaves U =
      coeff (rankPoly U (chain (k + 2))) (k + 2) + leaves U * xs.length := by
  rw [(palindromic_iff_comm _ _).mp h, coeff_trunc_next k U (stem k (node xs)),
    trunc_stem _ k k (Nat.le_refl k), level_stem_succ, level_one]
  have e1 := coeff_trunc_next k U (chain (k + 1))
  rw [trunc_chain_ge k (k + 1) (by omega), level_chain_succ, Nat.mul_one] at e1
  have e2 := coeff_chain_stable U (k := k + 1) (j := k + 2) (by omega)
  omega

/-- **Uniqueness of the stem.** If the root of `X` has at least two children, then for a
fixed tree `U` the polynomial `F_{stem k X, U}` is palindromic for at most one `k`. -/
theorem palindromic_stem_unique (xs : List Tree) (hxs : 2 ≤ xs.length) (U : Tree)
    {k k' : Nat} (hk : k < k') (h : Palindromic (rankPoly (stem k (node xs)) U))
    (h' : Palindromic (rankPoly (stem k' (node xs)) U)) : False := by
  have a1 := palindromic_stem_next xs U h
  have a2 := palindromic_stem_low (node xs) U h' (k + 2) (by omega)
  have hX : 2 ≤ (node xs).size := by
    have : 1 ≤ sumList (xs.map size) := by
      cases xs with
      | nil => simp at hxs
      | cons x xs' => have := size_pos x; simp only [List.map, sumList]; omega
    simp only [size]; omega
  have a3 := eqBelow_stem (node xs) U k k' (Nat.le_of_lt hk) (k + 2) (by omega)
  rw [a3] at a2
  have hw := leaves_pos U
  have hm : leaves U * 2 ≤ leaves U * xs.length := Nat.mul_le_mul_left _ hxs
  omega

/-! ## Brooms -/

/-- The star `St_m`. -/
def star (m : Nat) : Tree := node (List.replicate m (node []))

/-- The broom `C₁^k[St_m]`. -/
def broom (k m : Nat) : Tree := stem k (star m)

theorem sumList_size_replicate : ∀ m : Nat,
    sumList ((List.replicate m (node [])).map size) = m
  | 0 => rfl
  | m + 1 => by
    show (node []).size + sumList ((List.replicate m (node [])).map size) = m + 1
    rw [sumList_size_replicate m, size_nil]; omega

theorem size_star (m : Nat) : (star m).size = m + 1 := by
  unfold star
  simp only [size]
  rw [sumList_size_replicate]; omega

theorem size_broom (k m : Nat) : (broom k m).size = k + m + 1 := by
  rw [broom, size_stem, size_star]; omega

/-- For brooms, `palindromic_stem_unique` reads: for a fixed `U` and `m ≥ 2`,
`F_{C₁^k[St_m], U}` is palindromic for at most one `k`. -/
theorem broom_palindromic_unique (m : Nat) (hm : 2 ≤ m) (U : Tree) {k k' : Nat}
    (hk : k < k') (h : Palindromic (rankPoly (broom k m) U))
    (h' : Palindromic (rankPoly (broom k' m) U)) : False :=
  palindromic_stem_unique (List.replicate m (node [])) (by rw [List.length_replicate]; exact hm)
    U hk h h'

/-! ## The arithmetic of the large regime

The six possible bottom parts `B = T_{(κ-1)}` of the draft (Lemma `lema:fondo`), as
trees: `I_B = F_{C,B}` is `rankPoly (node []) B`. The kernel computes its coefficients
through `rankPolyT`. -/

def B1 : Tree := node [chain 2, chain 2]
def B2 : Tree := node [chain 2, node [node [node [], node []]]]
def B3 : Tree := node [chain 2, stem 2 (node [node [], node []])]
def B4 : Tree := node [chain 3, chain 3]
def B5 : Tree := node [chain 2, stem 2 (node [chain 1, chain 1])]
def B6 : Tree := node [chain 4, stem 3 (node [node [], node []])]

/-- Ideal counts of `B1 = C₂[L₃, L₃]` (`κ = 5`, `ℓ = 3`): `I₅ = 3`, `I₆ = 2`. -/
theorem ideals_B1 : (List.range 7).map (fun j => coeff (rankPolyT 7 30 (node []) B1) j) =
    [1, 1, 2, 3, 4, 3, 2] := by decide +kernel

/-- `B2 = C₂[L₃, C₁[C₂[C, C]]]` (`κ = 5`, `ℓ ≥ 4`): `I₅ = 5`, `I₆ = 4`. -/
theorem ideals_B2 : (List.range 7).map (fun j => coeff (rankPolyT 7 30 (node []) B2) j) =
    [1, 1, 2, 3, 5, 5, 4] := by decide +kernel

/-- `B3 = C₂[L₃, C₁²[C₂[C, C]]]` (`κ = 6`, `ℓ = 3`): `I₆ = 5`, `I₇ = 4`. -/
theorem ideals_B3 : (List.range 8).map (fun j => coeff (rankPolyT 8 30 (node []) B3) j) =
    [1, 1, 2, 3, 4, 5, 5, 4] := by decide +kernel

/-- `B4 = C₂[L₄, L₄]` (`κ = 6`, `ℓ = 3`): `I₆ = 4`, `I₇ = 3`. -/
theorem ideals_B4 : (List.range 8).map (fun j => coeff (rankPolyT 8 30 (node []) B4) j) =
    [1, 1, 2, 3, 4, 5, 4, 3] := by decide +kernel

/-- `B5 = C₂[L₃, C₁²[C₂[L₂, L₂]]]` (`κ = 7`, `ℓ = 3`): `I₇ = 8`, `I₈ = 8`. -/
theorem ideals_B5 : (List.range 9).map (fun j => coeff (rankPolyT 9 30 (node []) B5) j) =
    [1, 1, 2, 3, 4, 5, 7, 8, 8] := by decide +kernel

/-- `B6 = C₂[L₅, C₁³[C₂[C, C]]]` (`κ = 7`, `ℓ = 3`): `I₇ = 7`, `I₈ = 6`. -/
theorem ideals_B6 : (List.range 9).map (fun j => coeff (rankPolyT 9 30 (node []) B6) j) =
    [1, 1, 2, 3, 4, 5, 7, 7, 6] := by decide +kernel

/-- The identity of the bottom part `B2` has no solution:
`a(b+c-1) + (b-2)(c-2) = 1 - z - e` with `a, b, c ≥ 1`, written without subtraction. -/
theorem trunk2_impossible (a b c z e : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a * b + a * c + b * c + 3 + z + e ≠ a + 2 * b + 2 * c := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = w + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The identity of `B5`: `(b-1)(c-1) + z + e = 0` together with
`b = 1 ∨ c = 1 → z ≥ 1` has no solution (`b, c ≥ 1`). -/
theorem trunk5_impossible (b c z e : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hz : b = 1 ∨ c = 1 → 1 ≤ z) : b * c + z + e ≠ b + c - 1 := by
  have h6 : (b - 1) * (c - 1) + b + c = b * c + 1 := by
    have e1 : b = (b - 1) + 1 := by omega
    have e2 : c = (c - 1) + 1 := by omega
    generalize b - 1 = x at e1 ⊢
    generalize c - 1 = y at e2 ⊢
    subst e1; subst e2; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  intro h
  have hp : (b - 1) * (c - 1) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hp with h1 | h1
  · have := hz (Or.inl (by omega)); omega
  · have := hz (Or.inr (by omega)); omega

/-- The identity of `B6`: `a(b+c-1) + (b-2)(c-2) = 2 - e` with `a ≥ 2`, `b, c ≥ 1`. -/
theorem trunk6_impossible (a b c e : Nat) (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a * b + a * c + b * c + 2 + e ≠ a + 2 * b + 2 * c := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 2 := ⟨a - 2, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = w + 1 := ⟨c - 1, by omega⟩
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega


/-! ## Two near misses, closed for every stem -/

/-- `E1 = C₂[L₆, C₁[C₂[L₄, C₂[L₄, L₄]]]]`: 22 vertices, 4 maximal vertices, an exceptional
tree of `prop:escobas` that is not a spider. -/
def E1 : Tree := node [chain 5, node [node [chain 3, node [chain 3, chain 3]]]]

/-- `E2 = C₂[C₁⁴[C₃[L₃, L₃, L₃]], C₁³[C₂[L₃, C₂[L₃, L₃]]]]`: 29 vertices, 6 maximal
vertices. -/
def E2 : Tree :=
  node [stem 4 (node [chain 2, chain 2, chain 2]), stem 3 (node [chain 2, node [chain 2, chain 2]])]

theorem size_E1 : E1.size = 22 := by simp [E1, size, sumList, size_chain]
theorem size_E2 : E2.size = 29 := by simp [E2, size, sumList, size_chain, size_stem]

/-- For `k = 3` the asymmetric (numerically the first such) coefficient of `(C₁³[St₄], E1)` is `c₇ = c_{k+4}`
(`1465` against `1442`); `c₀, …, c₆` coincide. -/
theorem cert_E1_k3 : coeff (rankPolyT 8 40 (broom 3 4) E1) 7 = 1465 ∧
    coeff (rankPolyT 8 40 E1 (broom 3 4)) 7 = 1442 := by decide +kernel

/-- For `k = 4`, `c₅` already differs (`261` against `249`). -/
theorem cert_E1_k4 : coeff (rankPolyT 6 40 (broom 4 4) E1) 5 = 261 ∧
    coeff (rankPolyT 6 40 E1 (broom 4 4)) 5 = 249 := by decide +kernel

theorem not_palindromic_E1 : ∀ k : Nat, 3 ≤ k → ¬ Palindromic (rankPoly (broom k 4) E1) := by
  intro k hk
  rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | h4
  · have s : (broom 3 4).size + E1.size ≤ 40 := by rw [size_broom, size_E1]; omega
    apply not_pal_of_coeff 7
    rw [coeff_rankPolyT (K := 8) (by omega) s,
      coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s),
      cert_E1_k3.1, cert_E1_k3.2]
    decide
  · have s : (broom 4 4).size + E1.size ≤ 40 := by rw [size_broom, size_E1]; omega
    refine not_palindromic_stem_of_coeff (star 4) E1 (k := 4) (j := 5) (by omega) ?_ k h4
    show coeff (rankPoly (broom 4 4) E1) 5 ≠ coeff (rankPoly E1 (broom 4 4)) 5
    rw [coeff_rankPolyT (K := 6) (by omega) s,
      coeff_rankPolyT (K := 6) (by omega) (by rw [Nat.add_comm]; exact s),
      cert_E1_k4.1, cert_E1_k4.2]
    decide

/-- `(C₁^k[St₆], E2)`: the asymmetric (numerically the first such) coefficient is `c₅` (`k = 3`), `c₆` (`k = 4`),
`c₈ = c_{k+3}` (`k = 5`, `13111` against `13128`) and `c₇` (`k ≥ 6`). -/
theorem cert_E2 :
    (coeff (rankPolyT 6 50 (broom 3 6) E2) 5, coeff (rankPolyT 6 50 E2 (broom 3 6)) 5) =
      (876, 906) ∧
    (coeff (rankPolyT 7 50 (broom 4 6) E2) 6, coeff (rankPolyT 7 50 E2 (broom 4 6)) 6) =
      (2288, 2318) ∧
    (coeff (rankPolyT 9 50 (broom 5 6) E2) 8, coeff (rankPolyT 9 50 E2 (broom 5 6)) 8) =
      (13111, 13128) ∧
    (coeff (rankPolyT 8 50 (broom 6 6) E2) 7, coeff (rankPolyT 8 50 E2 (broom 6 6)) 7) =
      (5611, 5581) := by decide +kernel

theorem not_palindromic_E2 : ∀ k : Nat, 3 ≤ k → ¬ Palindromic (rankPoly (broom k 6) E2) := by
  intro k hk
  have s : ∀ k, k ≤ 6 → (broom k 6).size + E2.size ≤ 50 := fun k hk => by
    rw [size_broom, size_E2]; omega
  have s' : ∀ k, k ≤ 6 → E2.size + (broom k 6).size ≤ 50 := fun k hk => by
    rw [Nat.add_comm]; exact s k hk
  obtain ⟨c3, c4, c5, c6⟩ := cert_E2
  simp only [Prod.mk.injEq] at c3 c4 c5 c6
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | h6
  · apply not_pal_of_coeff 5
    rw [coeff_rankPolyT (K := 6) (by omega) (s 3 (by omega)),
      coeff_rankPolyT (K := 6) (by omega) (s' 3 (by omega)), c3.1, c3.2]
    decide
  · apply not_pal_of_coeff 6
    rw [coeff_rankPolyT (K := 7) (by omega) (s 4 (by omega)),
      coeff_rankPolyT (K := 7) (by omega) (s' 4 (by omega)), c4.1, c4.2]
    decide
  · apply not_pal_of_coeff 8
    rw [coeff_rankPolyT (K := 9) (by omega) (s 5 (by omega)),
      coeff_rankPolyT (K := 9) (by omega) (s' 5 (by omega)), c5.1, c5.2]
    decide
  · refine not_palindromic_stem_of_coeff (star 6) E2 (k := 6) (j := 7) (by omega) ?_ k h6
    show coeff (rankPoly (broom 6 6) E2) 7 ≠ coeff (rankPoly E2 (broom 6 6)) 7
    rw [coeff_rankPolyT (K := 8) (by omega) (s 6 (by omega)),
      coeff_rankPolyT (K := 8) (by omega) (s' 6 (by omega)), c6.1, c6.2]
    decide

/-! ## Examples -/

/-- For `k = 3` the coefficients `c₀, …, c₆` of `(C₁³[St₄], E1)` coincide. -/
example : (List.range 7).map (coeff (rankPoly (broom 3 4) E1)) =
    (List.range 7).map (coeff (rankPoly E1 (broom 3 4))) := by native_decide

example : ¬ Palindromic (rankPoly (broom 5 6) E2) := not_palindromic_E2 5 (by decide)

end Tree
