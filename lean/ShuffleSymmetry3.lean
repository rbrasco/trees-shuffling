import ShuffleSymmetry2

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Palindromic rank polynomials III: stemmed spiders with two legs (Lean 4 core, no Mathlib)

Self-contained. Everything up to `not_palindromic_Y_spi` is copied verbatim from
`ShuffleSymmetry2.lean` (trees as vertex posets, `rankPoly S T` the coefficient list of
`F_{S,T}(q)` given by the `q`-recursion, the reversal law, `palindromic_iff_comm`,
congruences modulo `q^n` (`EqBelow`), the truncation lemma `eqBelow_trunc`,
`coeff_trunc_next`, `eqBelow_single`, `eqBelow_root`, `eqBelow_stem`, the fuel-based
evaluator `rankPolyF`).

New here (draft `latex/extensiones/borradores/symmetry3.tex`):

* `rankPolyT K k S T`: the `q`-recursion truncated modulo `q^K` after every product and
  sum; `eqBelow_rankPolyT` shows `rankPolyT K k S T ≡ F_{S,T} (mod q^K)` as soon as the
  fuel `k` is at least `|V(S)| + |V(T)|`. It is structurally recursive, so the kernel
  evaluates it (`decide +kernel`), and the truncation keeps the computations small;
* the stabilisation lemmas for two-legged spiders on a stem (`chain_stable`,
  `famS_congr`, `trunc_famS`, `trunc_chain_le`);
* `not_palindromic_famB2`: for `k = 2`, the open family of the draft is closed: if
  `S = C₁[C₂[L_A, L_B]]` with `A, B ≥ 3` and `T = C₁^{c}[C₂[L₂, L₂]]` with `c ≥ 2`, then
  `F_{S,T}` is **not** palindromic. Depending on `(A, B, c)` the first asymmetric
  coefficient is `c₄`, `c₅`, …, `c₉`; locality reduces the infinite family to
  finitely many kernel computations. The general argument on paper needs `k ≥ 4` in
  one regime; `k = 2` is done here in full;
* `not_palindromic_famB3`: the finite remainder for `k = 3`: `S = C₁²[C₂[L₆, L_B]]` (or
  `C₁²[C₂[L_B, L₆]]`), `B ≥ 7`, against `T = C₁³[C₂[L₃, L₃]]` (first asymmetric
  coefficient `c₈`, `c₉` or `c₁₀`).

No `sorry`, only Lean's standard axioms; `native_decide` appears only in the `example`s
at the end.
-/

namespace Tree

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

/-! ## Two-legged spiders on a stem

`legs a b` is `C₂[L_{a+1}, L_{b+1}]`, `famS a b = C₁[C₂[L_{a+1}, L_{b+1}]]` and
`famT c = C₁^{c}[C₂[L₂, L₂]]`. For `k = 2` the open family of the draft consists of the
pairs `(famS a b, famT c)` with `a, b, c ≥ 2`. -/

def legs (a b : Nat) : Tree := node [chain a, chain b]

def famS (a b : Nat) : Tree := node [legs a b]

def famT (c : Nat) : Tree := stem c (legs 1 1)

theorem size_legs (a b : Nat) : (legs a b).size = a + b + 3 := by
  simp only [legs, size, List.map, sumList, size_chain]; omega

theorem size_famS (a b : Nat) : (famS a b).size = a + b + 4 := by
  have := size_legs a b
  simp only [famS, size, List.map, sumList] at *; omega

theorem size_famT (c : Nat) : (famT c).size = c + 5 := by
  rw [famT, size_stem, size_legs]

theorem leaves_chain : ∀ n : Nat, leaves (chain n) = 1
  | 0 => leaves_nil
  | n + 1 => by
    show leaves (node [chain n]) = 1
    rw [leaves_cons, List.map_cons, List.map_nil, sumList, sumList, leaves_chain n]

theorem eqBelow_symm {n : Nat} {p q : List Nat} (h : EqBelow n p q) : EqBelow n q p :=
  fun j hj => (h j hj).symm

/-- A long chain looks like a shorter one modulo `q^{a₀+2}`. -/
theorem chain_stable (U : Tree) {a a₀ J : Nat} (h : a₀ ≤ a) (hJ : J ≤ a₀ + 2) :
    EqBelow J (rankPoly (chain a) U) (rankPoly (chain a₀) U) := by
  rw [chain_eq_stem a, chain_eq_stem a₀]
  exact eqBelow_mono (eqBelow_stem (node []) U a₀ a h) (by rw [size_nil]; omega)

/-- Modulo `q^J` with `J ≤ a + b + 3`, `F_{famS a b, U} ≡ F_{L_{a+1},U} · F_{L_{b+1},U}`. -/
theorem famS_eqBelow (U : Tree) (a b J : Nat) (hJ : J ≤ a + b + 3) :
    EqBelow J (rankPoly (famS a b) U)
      (polyProd ([chain a, chain b].map fun s => rankPoly s U)) := by
  have h1 := eqBelow_single (legs a b) U
  have h2 := eqBelow_root [chain a, chain b] U
  have e1 : (node [legs a b]).size = a + b + 4 := size_famS a b
  have e2 : (node [chain a, chain b]).size = a + b + 3 := size_legs a b
  rw [e1] at h1
  rw [e2] at h2
  exact eqBelow_trans (eqBelow_mono h1 (by omega)) (eqBelow_mono h2 hJ)

theorem famS_congr (U : Tree) {a b a' b' J : Nat}
    (ha : EqBelow J (rankPoly (chain a) U) (rankPoly (chain a') U))
    (hb : EqBelow J (rankPoly (chain b) U) (rankPoly (chain b') U))
    (hJ : J ≤ a + b + 3) (hJ' : J ≤ a' + b' + 3) :
    EqBelow J (rankPoly (famS a b) U) (rankPoly (famS a' b') U) := by
  refine eqBelow_trans (famS_eqBelow U a b J hJ) (eqBelow_trans ?_ (eqBelow_symm (famS_eqBelow U a' b' J hJ')))
  exact eqBelow_polyMul J _ _ _ _ ha (eqBelow_polyMul J _ _ _ _ hb (eqBelow_refl _ _))

theorem chain_red (U : Tree) {a a₀ J : Nat} (h : a₀ = a ∨ (a₀ ≤ a ∧ J ≤ a₀ + 2)) :
    EqBelow J (rankPoly (chain a) U) (rankPoly (chain a₀) U) := by
  rcases h with h | ⟨h1, h2⟩
  · rw [h]; exact eqBelow_refl _ _
  · exact chain_stable U h1 h2

theorem trunc_chain_le : ∀ m b : Nat, b ≤ m → trunc m (chain b) = chain b
  | 0, 0, _ => rfl
  | m + 1, 0, _ => rfl
  | 0, b + 1, h => absurd h (by omega)
  | m + 1, b + 1, h => by
    show node ([chain b].map (trunc m)) = node [chain b]
    rw [List.map_cons, List.map_nil, trunc_chain_le m b (by omega)]

theorem trunc_chain_ge (m b : Nat) (h : m ≤ b) : trunc m (chain b) = chain m := by
  rw [chain_eq_stem b]; exact trunc_stem _ m b h

theorem trunc_famS (m a b : Nat) :
    trunc (m + 2) (famS a b) = node [node [trunc m (chain a), trunc m (chain b)]] := rfl

theorem trunc_famT (m c : Nat) (h : m ≤ c) : trunc m (famT c) = chain m :=
  trunc_stem _ m c h

/-- The first argument: `c_j(famS a b, U) = c_j(famS a₀ b₀, U)` when the legs are long. -/
theorem coeff_famS_left (U : Tree) {a b a₀ b₀ j : Nat}
    (ha : a₀ = a ∨ (a₀ ≤ a ∧ j + 1 ≤ a₀ + 2)) (hb : b₀ = b ∨ (b₀ ≤ b ∧ j + 1 ≤ b₀ + 2))
    (hj : j + 1 ≤ a + b + 3) (hj' : j + 1 ≤ a₀ + b₀ + 3) :
    coeff (rankPoly (famS a b) U) j = coeff (rankPoly (famS a₀ b₀) U) j :=
  famS_congr U (chain_red U ha) (chain_red U hb) hj hj' j (by omega)

/-- The second argument: `c_j(U, famS a b)` only sees the vertices at depth `≤ m + 2`. -/
theorem coeff_famS_right (U : Tree) {a b a₀ b₀ m j : Nat} (hj : j < m + 4)
    (ha : trunc m (chain a) = chain a₀) (hb : trunc m (chain b) = chain b₀) :
    coeff (rankPoly U (famS a b)) j = coeff (rankPoly U (famS a₀ b₀)) j := by
  have h := eqBelow_trunc (m + 2) U (famS a b) j (by omega)
  rw [trunc_famS, ha, hb] at h
  exact h

theorem not_pal_of_coeff {S T : Tree} (j : Nat)
    (h : coeff (rankPoly S T) j ≠ coeff (rankPoly T S) j) : ¬ Palindromic (rankPoly S T) :=
  fun hp => h (by rw [(palindromic_iff_comm S T).mp hp])

/-! ### Kernel computations (all through `rankPolyT`, no `native_decide`) -/

theorem cert_c3 : ∀ x ∈ [(2, 2), (2, 3), (3, 2), (3, 3)],
    coeff (rankPolyT 5 40 (famS x.1 x.2) (chain 3)) 4 ≠ 22 := by decide +kernel

theorem cert_T3 : coeff (rankPolyT 5 40 (famT 3) (famS 1 1)) 4 = 22 := by decide +kernel

theorem cert_T2_4 : coeff (rankPolyT 5 40 (famT 2) (famS 1 1)) 4 = 22 := by decide +kernel

theorem cert_S_4 : ∀ x ∈ [(2, 2), (2, 3), (3, 2)],
    coeff (rankPolyT 5 40 (famS x.1 x.2) (famT 2)) 4 ≠ 22 := by decide +kernel

theorem cert_5 : coeff (rankPolyT 6 40 (famS 4 4) (famT 2)) 5 = 44 ∧
    coeff (rankPolyT 6 40 (famT 2) (famS 2 2)) 5 = 43 := by decide +kernel

theorem cert_9 : coeff (rankPolyT 10 40 (famS 3 8) (famT 2)) 9 = 428 ∧
    coeff (rankPolyT 10 40 (famT 2) (famS 3 6)) 9 = 430 ∧
    coeff (rankPolyT 10 40 (famS 8 3) (famT 2)) 9 = 428 ∧
    coeff (rankPolyT 10 40 (famT 2) (famS 6 3)) 9 = 430 := by decide +kernel

theorem cert_small : ∀ x ∈ [(3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (4, 3), (5, 3), (6, 3), (7, 3)],
    coeff (rankPolyT 10 40 (famS x.1 x.2) (famT 2)) (max x.1 x.2 + 2) ≠
      coeff (rankPolyT 10 40 (famT 2) (famS x.1 x.2)) (max x.1 x.2 + 2) := by decide +kernel

/-! ### The family for `k = 2` -/

theorem small_case : ∀ x ∈ [(3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (4, 3), (5, 3), (6, 3), (7, 3)],
    ¬ Palindromic (rankPoly (famS x.1 x.2) (famT 2)) := by
  intro x hx
  have hb : max x.1 x.2 + 2 < 10 ∧ x.1 + x.2 + 4 + (2 + 5) ≤ 40 := by
    revert x; decide
  apply not_pal_of_coeff (max x.1 x.2 + 2)
  have hs : (famS x.1 x.2).size + (famT 2).size ≤ 40 := by
    rw [size_famS, size_famT]; exact hb.2
  have hs' : (famT 2).size + (famS x.1 x.2).size ≤ 40 := by omega
  rw [coeff_rankPolyT (K := 10) hb.1 hs, coeff_rankPolyT (K := 10) hb.1 hs']
  exact cert_small x hx

theorem size_le_40 {a b c : Nat} (h : a + b + c ≤ 29) :
    (famS a b).size + (famT c).size ≤ 40 ∧ (famT c).size + (famS a b).size ≤ 40 := by
  rw [size_famS, size_famT]; omega

/-- **The open family of the draft for `k = 2`.** For `A, B ≥ 3` and `c ≥ 2`, the rank
polynomial of `S = C₁[C₂[L_A, L_B]]` and `T = C₁^{c}[C₂[L₂, L₂]]` is not palindromic
(`A = a + 1`, `B = b + 1`). -/
theorem not_palindromic_famB2 (a b c : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ¬ Palindromic (rankPoly (famS a b) (famT c)) := by
  by_cases hc3 : 3 ≤ c
  · -- `k' ≥ 4`: the coefficient `c₄`
    apply not_pal_of_coeff 4
    have e1 : coeff (rankPoly (famS a b) (famT c)) 4 = coeff (rankPoly (famS a b) (chain 3)) 4 := by
      have h := eqBelow_trunc 3 (famS a b) (famT c) 4 (by omega)
      rwa [trunc_famT 3 c hc3] at h
    have e2 : coeff (rankPoly (famS a b) (chain 3)) 4 =
        coeff (rankPoly (famS (min a 3) (min b 3)) (chain 3)) 4 :=
      coeff_famS_left _ (by omega) (by omega) (by omega) (by omega)
    have e3 : coeff (rankPoly (famT c) (famS a b)) 4 = coeff (rankPoly (famT 3) (famS a b)) 4 :=
      eqBelow_stem (legs 1 1) (famS a b) 3 c hc3 4 (by rw [size_legs]; omega)
    have e4 : coeff (rankPoly (famT 3) (famS a b)) 4 = coeff (rankPoly (famT 3) (famS 1 1)) 4 :=
      coeff_famS_right _ (m := 1) (by omega) (trunc_chain_ge 1 a (by omega))
        (trunc_chain_ge 1 b (by omega))
    have s1 : (famS (min a 3) (min b 3)).size + (chain 3).size ≤ 40 := by
      rw [size_famS, size_chain]; omega
    have s2 : (famT 3).size + (famS 1 1).size ≤ 40 := (size_le_40 (by omega)).2
    rw [e1, e2, e3, e4, coeff_rankPolyT (K := 5) (by omega) s1,
      coeff_rankPolyT (K := 5) (by omega) s2, cert_T3]
    apply cert_c3 (min a 3, min b 3)
    rcases (show min a 3 = 2 ∨ min a 3 = 3 by omega) with h1 | h1 <;>
      rcases (show min b 3 = 2 ∨ min b 3 = 3 by omega) with h2 | h2 <;>
      rw [h1, h2] <;> decide
  · obtain rfl : c = 2 := by omega
    rcases (show (a = 2 ∨ b = 2) ∨ (4 ≤ a ∧ 4 ≤ b) ∨ (a = 3 ∧ 3 ≤ b) ∨ (4 ≤ a ∧ b = 3) by omega)
      with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- a leg of length `3`: the coefficient `c₄`
      apply not_pal_of_coeff 4
      have e2 : coeff (rankPoly (famS a b) (famT 2)) 4 =
          coeff (rankPoly (famS (min a 3) (min b 3)) (famT 2)) 4 :=
        coeff_famS_left _ (by omega) (by omega) (by omega) (by omega)
      have e4 : coeff (rankPoly (famT 2) (famS a b)) 4 = coeff (rankPoly (famT 2) (famS 1 1)) 4 :=
        coeff_famS_right _ (m := 1) (by omega) (trunc_chain_ge 1 a (by omega))
          (trunc_chain_ge 1 b (by omega))
      have s1 := (size_le_40 (a := min a 3) (b := min b 3) (c := 2) (by omega)).1
      have s2 := (size_le_40 (a := 1) (b := 1) (c := 2) (by omega)).2
      rw [e2, e4, coeff_rankPolyT (K := 5) (by omega) s1,
        coeff_rankPolyT (K := 5) (by omega) s2, cert_T2_4]
      apply cert_S_4 (min a 3, min b 3)
      have key : (min a 3 = 2 ∧ min b 3 = 2) ∨ (min a 3 = 2 ∧ min b 3 = 3) ∨
          (min a 3 = 3 ∧ min b 3 = 2) := by omega
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    · -- both legs of length `≥ 5`: the coefficient `c₅`
      apply not_pal_of_coeff 5
      have e2 : coeff (rankPoly (famS a b) (famT 2)) 5 = coeff (rankPoly (famS 4 4) (famT 2)) 5 :=
        coeff_famS_left _ (by omega) (by omega) (by omega) (by omega)
      have e4 : coeff (rankPoly (famT 2) (famS a b)) 5 = coeff (rankPoly (famT 2) (famS 2 2)) 5 :=
        coeff_famS_right _ (m := 2) (by omega) (trunc_chain_ge 2 a (by omega))
          (trunc_chain_ge 2 b (by omega))
      rw [e2, e4, coeff_rankPolyT (K := 6) (by omega) (size_le_40 (by omega)).1,
        coeff_rankPolyT (K := 6) (by omega) (size_le_40 (by omega)).2, cert_5.1, cert_5.2]
      decide
    · subst h1
      by_cases h8 : 8 ≤ b
      · apply not_pal_of_coeff 9
        have e2 : coeff (rankPoly (famS 3 b) (famT 2)) 9 = coeff (rankPoly (famS 3 8) (famT 2)) 9 :=
          coeff_famS_left _ (by omega) (by omega) (by omega) (by omega)
        have e4 : coeff (rankPoly (famT 2) (famS 3 b)) 9 = coeff (rankPoly (famT 2) (famS 3 6)) 9 :=
          coeff_famS_right _ (m := 6) (by omega) (trunc_chain_le 6 3 (by omega))
            (trunc_chain_ge 6 b (by omega))
        rw [e2, e4, coeff_rankPolyT (K := 10) (by omega) (size_le_40 (by omega)).1,
          coeff_rankPolyT (K := 10) (by omega) (size_le_40 (by omega)).2, cert_9.1, cert_9.2.1]
        decide
      · rcases (show b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 by omega) with h | h | h | h | h <;>
          subst h <;> first | exact small_case (3, 3) (by decide) | exact small_case (3, 4) (by decide) | exact small_case (3, 5) (by decide) | exact small_case (3, 6) (by decide) | exact small_case (3, 7) (by decide) | exact small_case (4, 3) (by decide) | exact small_case (5, 3) (by decide) | exact small_case (6, 3) (by decide) | exact small_case (7, 3) (by decide)
    · subst h2
      by_cases h8 : 8 ≤ a
      · apply not_pal_of_coeff 9
        have e2 : coeff (rankPoly (famS a 3) (famT 2)) 9 = coeff (rankPoly (famS 8 3) (famT 2)) 9 :=
          coeff_famS_left _ (by omega) (by omega) (by omega) (by omega)
        have e4 : coeff (rankPoly (famT 2) (famS a 3)) 9 = coeff (rankPoly (famT 2) (famS 6 3)) 9 :=
          coeff_famS_right _ (m := 6) (by omega) (trunc_chain_ge 6 a (by omega))
            (trunc_chain_le 6 3 (by omega))
        rw [e2, e4, coeff_rankPolyT (K := 10) (by omega) (size_le_40 (by omega)).1,
          coeff_rankPolyT (K := 10) (by omega) (size_le_40 (by omega)).2, cert_9.2.2.1,
          cert_9.2.2.2]
        decide
      · rcases (show a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 by omega) with h | h | h | h <;>
          subst h <;> first | exact small_case (3, 3) (by decide) | exact small_case (3, 4) (by decide) | exact small_case (3, 5) (by decide) | exact small_case (3, 6) (by decide) | exact small_case (3, 7) (by decide) | exact small_case (4, 3) (by decide) | exact small_case (5, 3) (by decide) | exact small_case (6, 3) (by decide) | exact small_case (7, 3) (by decide)

/-! ### The remaining finite part of the family for `k = 3`

For `k = 3` the paper argument covers every case except `S = C₁²[C₂[L₆, L_B]]` (or
`C₁²[C₂[L_B, L₆]]`) with `B ≥ 7` against `T = C₁³[C₂[L₃, L₃]]`, where the first asymmetric
coefficient is `c₈`, `c₉` or `c₁₀`; here `famS3 a b = C₁²[C₂[L_{a+1}, L_{b+1}]]`. -/

def famS3 (a b : Nat) : Tree := node [famS a b]

def famT3 : Tree := stem 3 (legs 2 2)

theorem size_famS3 (a b : Nat) : (famS3 a b).size = a + b + 5 := by
  have := size_famS a b
  simp only [famS3, size, List.map, sumList] at *; omega

theorem size_famT3 : famT3.size = 10 := by rw [famT3, size_stem, size_legs]

theorem coeff_famS3_left (U : Tree) {a b a₀ b₀ j : Nat}
    (ha : a₀ = a ∨ (a₀ ≤ a ∧ j + 1 ≤ a₀ + 2)) (hb : b₀ = b ∨ (b₀ ≤ b ∧ j + 1 ≤ b₀ + 2))
    (hj : j + 1 ≤ a + b + 3) (hj' : j + 1 ≤ a₀ + b₀ + 3) :
    coeff (rankPoly (famS3 a b) U) j = coeff (rankPoly (famS3 a₀ b₀) U) j := by
  have h1 := eqBelow_single (famS a b) U j (by
    show j < (famS3 a b).size
    rw [size_famS3]; omega)
  have h2 := eqBelow_single (famS a₀ b₀) U j (by
    show j < (famS3 a₀ b₀).size
    rw [size_famS3]; omega)
  exact h1.trans ((coeff_famS_left U ha hb hj hj').trans h2.symm)

theorem coeff_famS3_right (U : Tree) {a b a₀ b₀ m j : Nat} (hj : j < m + 5)
    (ha : trunc m (chain a) = chain a₀) (hb : trunc m (chain b) = chain b₀) :
    coeff (rankPoly U (famS3 a b)) j = coeff (rankPoly U (famS3 a₀ b₀)) j := by
  have h := eqBelow_trunc (m + 3) U (famS3 a b) j (by omega)
  have e : trunc (m + 3) (famS3 a b) = node [node [node [trunc m (chain a), trunc m (chain b)]]] :=
    rfl
  rw [e, ha, hb] at h
  exact h

theorem cert3 : coeff (rankPolyT 11 60 (famS3 5 9) famT3) 10 = 700 ∧
    coeff (rankPolyT 11 60 famT3 (famS3 5 6)) 10 = 698 ∧
    coeff (rankPolyT 11 60 (famS3 9 5) famT3) 10 = 700 ∧
    coeff (rankPolyT 11 60 famT3 (famS3 6 5)) 10 = 698 := by decide +kernel

theorem cert3_small : ∀ x ∈ [(5, 6), (5, 7), (5, 8), (6, 5), (7, 5), (8, 5)],
    coeff (rankPolyT 11 60 (famS3 x.1 x.2) famT3) (max x.1 x.2 + 2) ≠
      coeff (rankPolyT 11 60 famT3 (famS3 x.1 x.2)) (max x.1 x.2 + 2) := by decide +kernel

theorem small_case3 : ∀ x ∈ [(5, 6), (5, 7), (5, 8), (6, 5), (7, 5), (8, 5)],
    ¬ Palindromic (rankPoly (famS3 x.1 x.2) famT3) := by
  intro x hx
  have hb : max x.1 x.2 + 2 < 11 ∧ x.1 + x.2 + 5 + 10 ≤ 60 := by
    revert x; decide
  apply not_pal_of_coeff (max x.1 x.2 + 2)
  have hs : (famS3 x.1 x.2).size + famT3.size ≤ 60 := by
    rw [size_famS3, size_famT3]; exact hb.2
  have hs' : famT3.size + (famS3 x.1 x.2).size ≤ 60 := by omega
  rw [coeff_rankPolyT (K := 11) hb.1 hs, coeff_rankPolyT (K := 11) hb.1 hs']
  exact cert3_small x hx

theorem size_le_60 {a b : Nat} (h : a + b ≤ 45) :
    (famS3 a b).size + famT3.size ≤ 60 ∧ famT3.size + (famS3 a b).size ≤ 60 := by
  rw [size_famS3, size_famT3]; omega

/-- **The finite remainder for `k = 3`.** `F_{S,T}` is not palindromic for
`S = C₁²[C₂[L₆, L_B]]` and for `S = C₁²[C₂[L_B, L₆]]`, `B ≥ 7`, and `T = C₁³[C₂[L₃, L₃]]`. -/
theorem not_palindromic_famB3 (b : Nat) (hb : 6 ≤ b) :
    ¬ Palindromic (rankPoly (famS3 5 b) famT3) ∧ ¬ Palindromic (rankPoly (famS3 b 5) famT3) := by
  by_cases h9 : 9 ≤ b
  · constructor
    · apply not_pal_of_coeff 10
      have e2 : coeff (rankPoly (famS3 5 b) famT3) 10 = coeff (rankPoly (famS3 5 9) famT3) 10 :=
        coeff_famS3_left _ (by omega) (by omega) (by omega) (by omega)
      have e4 : coeff (rankPoly famT3 (famS3 5 b)) 10 = coeff (rankPoly famT3 (famS3 5 6)) 10 :=
        coeff_famS3_right _ (m := 6) (by omega) (trunc_chain_le 6 5 (by omega))
          (trunc_chain_ge 6 b (by omega))
      rw [e2, e4, coeff_rankPolyT (K := 11) (by omega) (size_le_60 (by omega)).1,
        coeff_rankPolyT (K := 11) (by omega) (size_le_60 (by omega)).2, cert3.1, cert3.2.1]
      decide
    · apply not_pal_of_coeff 10
      have e2 : coeff (rankPoly (famS3 b 5) famT3) 10 = coeff (rankPoly (famS3 9 5) famT3) 10 :=
        coeff_famS3_left _ (by omega) (by omega) (by omega) (by omega)
      have e4 : coeff (rankPoly famT3 (famS3 b 5)) 10 = coeff (rankPoly famT3 (famS3 6 5)) 10 :=
        coeff_famS3_right _ (m := 6) (by omega) (trunc_chain_ge 6 b (by omega))
          (trunc_chain_le 6 5 (by omega))
      rw [e2, e4, coeff_rankPolyT (K := 11) (by omega) (size_le_60 (by omega)).1,
        coeff_rankPolyT (K := 11) (by omega) (size_le_60 (by omega)).2, cert3.2.2.1,
        cert3.2.2.2]
      decide
  · rcases (show b = 6 ∨ b = 7 ∨ b = 8 by omega) with h | h | h <;> subst h
    · exact ⟨small_case3 (5, 6) (by decide), small_case3 (6, 5) (by decide)⟩
    · exact ⟨small_case3 (5, 7) (by decide), small_case3 (7, 5) (by decide)⟩
    · exact ⟨small_case3 (5, 8) (by decide), small_case3 (8, 5) (by decide)⟩

/-! ## Examples -/

/-- `C₁[C₂[L₄, L₉]]` against `C₁²[C₂[L₂, L₂]]`: the first asymmetric coefficient is `c₉`. -/
example : (List.range 9).map (coeff (rankPoly (famS 3 8) (famT 2))) =
    (List.range 9).map (coeff (rankPoly (famT 2) (famS 3 8))) := by native_decide

example : ¬ Palindromic (rankPoly (famS 3 8) (famT 2)) :=
  not_palindromic_famB2 3 8 2 (by decide) (by decide) (by decide)

end Tree
