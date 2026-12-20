import ShuffleTheorems

/-!
# `Shuffle.Assoc`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleAssoc.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleAssoc.lean`
* `ShuffleAssoc2.lean`
* `ShuffleAssoc3.lean`
-/

namespace Tree

namespace PTree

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

end PTree
end Tree
