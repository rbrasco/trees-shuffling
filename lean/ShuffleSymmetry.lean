import Shuffle.Symmetry

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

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

namespace Tree

/-! ## The coefficient `c₂` -/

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
