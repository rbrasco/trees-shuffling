import ShuffleSemantics

/-!
# `Shuffle.Symmetry`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleSymmetry.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleSymmetry.lean`
* `ShuffleSymmetry2.lean`
* `ShuffleSymmetry3.lean`
* `ShuffleSymmetry4.lean`
-/

namespace Tree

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

theorem sumList_map_one {α : Type} : ∀ l : List α, sumList (l.map fun _ => 1) = l.length
  | [] => rfl
  | _ :: l => by simp only [List.map, sumList, sumList_map_one l, List.length_cons]; omega

/-! ## Stars -/

/-- The star (corolla) with `m` leaves above the root. -/
def star (m : Nat) : Tree := node (List.replicate m (node []))

end Tree
