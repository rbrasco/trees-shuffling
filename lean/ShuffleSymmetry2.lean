import Shuffle.Symmetry

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Palindromic rank polynomials II: truncation, stems (Lean 4 core, no Mathlib)

Self-contained. Everything up to `sumList_map_one` is copied verbatim from
`ShuffleSymmetry.lean` (trees as vertex posets, `rankPoly S T` the coefficient
list of `F_{S,T}(q)` defined by the `q`-recursion, the reversal law,
`palindromic_iff_comm`, `c₀ = 1`, `c₁ = w_S`).

New here (draft `latex/extensiones/borradores/symmetry2.tex`):

* `EqBelow n p q`: `p ≡ q (mod q^n)`; it is preserved by sums, products and
  shifts (`eqBelow_polyMul`, `eqBelow_polyProd_map`, `eqBelow_shiftBy`), and
  `coeff_polyProd_diff` computes the first coefficient where two products of
  polynomials with constant term `1` differ;
* `trunc m T` keeps the vertices of `T` at depth `≤ m` (root at depth `0`),
  `level k T` counts the vertices at depth `k`;
* `eqBelow_trunc`    `c_j(S,T) = c_j(S, trunc m T)` for `j ≤ m + 1`
                     (truncation lemma: the small ideals of `V(S)^op × V(T)`
                     only see the bottom of `T`);
* `coeff_trunc_next` `c_{m+2}(S,T) = c_{m+2}(S, trunc m T) + w_S · level (m+1) T`;
* `eqBelow_single`   `c_j(C₁[S'],T) = c_j(S',T)` for `j < |V(C₁[S'])|`;
* `stem a X` puts a chain of `a` vertices under the root of `X`;
  `not_palindromic_stem`: if the root of `X` has at least two children and
  `a ≠ b`, then `F_{stem a X, stem b X}` is **not** palindromic
  (the conjecture for two trees with the same top and different stems; these
  are the pairs where the first asymmetric coefficient is largest);
* `rankPolyF`, `rankPolyF_eq`: a fuel-based, structurally recursive copy of the
  recursion, which the kernel can evaluate (`decide +kernel`, no extra axiom);
* `not_palindromic_Y_spi`: `F_{Y, C₂[L₂, L_c]}` is not palindromic for every
  `c ≥ 1`, `Y = C₁[St₂]` (the first asymmetric coefficient is `c₅` for `c ≥ 4`;
  `coeff_Y_spi_stable`, `coeff_spi_Y_stable` reduce the family to finitely many
  kernel computations).

The poset-level results of the draft (the first-difference theorem and the
cases of caterpillars and spiders) are proved on paper only.

No `sorry`, only Lean's standard axioms; `native_decide` appears only in the
`example`s at the end.
-/

namespace Tree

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

/-! ## Examples -/

/-- `St_2` with a stem: `stem 4 St₂` and `stem 5 St₂` (7 and 8 vertices) first differ at `c₆`. -/
example : (List.range 6).map (coeff (rankPoly (stem 4 (node [node [], node []]))
      (stem 5 (node [node [], node []])))) =
    (List.range 6).map (coeff (rankPoly (stem 5 (node [node [], node []]))
      (stem 4 (node [node [], node []])))) := by native_decide

example : ¬ Palindromic (rankPoly (stem 4 (node [node [], node []]))
    (stem 5 (node [node [], node []]))) :=
  not_palindromic_stem _ (by decide) (by decide)

/-- The truncation lemma on an example: `T = C₂[L₂, St₂]` and `trunc 1 T = St₂`. -/
example : (List.range 3).map (coeff (rankPoly (node [node [], node [node []]])
      (node [node [node []], node [node [], node []]]))) =
    (List.range 3).map (coeff (rankPoly (node [node [], node [node []]])
      (node [node [], node []]))) := by native_decide

end Tree
