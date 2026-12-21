import ShuffleSymmetry4

/-!
# Palindromic rank polynomials V: the crown of the first tree; spiders with a stem
(Lean 4 core, no Mathlib)

Imports `ShuffleSymmetry4.lean` (`rankPoly`, the reversal law, `palindromic_iff_comm`,
`EqBelow`, the truncation lemmas, `eqBelow_root`, `stem`, the evaluator `rankPolyT` with
`coeff_rankPolyT`, `not_pal_of_coeff`, `not_palindromic_stem_of_coeff`).

Companion of `wip/round14/simetria/simetria.tex` (spiders with a stem against every tree;
long stems with any top). Proved here:

* **the crown of the first tree** (`crownPoly`, `eqBelow_crownPoly`; paper:
  Cor. `cor:truncacion`(iii), of which only the root step and its iteration along a stem were
  formalized before): for every `m`, `F_{S,T} ≡ ∏_K F_{K,T} (mod q^{m+1})`, the product over
  the components `K` of the crown `S^{(m)} = {v : |S_v| ≤ m}`.  `crownPoly m T S` is that
  product, computed recursively: `F_{S,T}` if `|S| ≤ m`, else the product over the children;
* `crownPoly_stem`: the crown of `C₁^k[X]` is that of `X` as soon as `m < |X|`;
* **multichains for spiders with a stem** (`eqBelow_stem_eqLegs`; paper: the last claim of
  `lema:multicadenas`): if the top of `S = C₁^k[C_r[L_{a+1}, …, L_{a+1}]]` is `r` legs with
  `a + 1` vertices, then `F_{S,T} ≡ F_{L_{a+1},T}^r (mod q^{r(a+1)+1})` for every `T` and `k`;
* the arithmetic that closes the new cases of the draft (`caseC_ineq`, `caseB_far_pos`,
  `caseB_eq_first`, `caseB_eq_second`, `caseB_split`): general statements, all `∀`;
* kernel certificates (no `native_decide`) for one representative of each new case:
  `not_palindromic_Bfar` (case B, the paper's case (e), with `k ≥ c + 1`, all `k ≥ 3` at once by the stabilisation
  of the stem), `not_palindromic_caseC`, `not_palindromic_F2`, `not_palindromic_T23`
  (the family `T_{c,r}` with `(c,r) = (2,3)`, first asymmetric coefficient `c₇`);
* **an infinite family of case (C)** (the paper's case (b)) (`not_palindromic_caseC_family`): for `k = 1`, `r = 3`,
  every leg length `≥ 3` and every `j`, reduced by the crown lemma (`crownPoly_chain`,
  `crownPoly_SCa`, `crownPoly_TCj`) and the truncation lemma to 16 + 1 kernel computations (the +1 is `c₄(T₀, S) = 72`).

The general theorems of the draft (`teo:aranastallo2`, `teo:largos`) are proved on paper;
their coefficient formulas (the stem decomposition) are checked by
`scripts/shuffle_symmetry5.py`, not in Lean.

No `sorry`, only Lean's standard axioms; `native_decide` appears only in the `example`s
at the end.
-/

namespace Tree

/-! ## The crown of the first tree -/

/-- `crownPoly m T S = ∏_K F_{K,T}` over the components `K` of the crown
`S^{(m)} = {v : |S_v| ≤ m}` (an up-set of `V(S)`, a forest of subtrees `S_v`). -/
def crownPoly (m : Nat) (T : Tree) : Tree → List Nat
  | node ss =>
    if (node ss).size ≤ m then rankPoly (node ss) T
    else polyProd (ss.map fun s => crownPoly m T s)
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- **The crown lemma** (Cor. `cor:truncacion`(iii)): the coefficients `c_j(S,T)`,
`j ≤ m`, only depend on the crown `S^{(m)}`, and `F_{S,T} ≡ ∏_K F_{K,T} (mod q^{m+1})`. -/
theorem eqBelow_crownPoly (m : Nat) (T : Tree) :
    ∀ S : Tree, EqBelow (m + 1) (rankPoly S T) (crownPoly m T S)
  | node ss => by
    rw [crownPoly]
    split
    · exact eqBelow_refl _ _
    · rename_i h
      have h1 := eqBelow_root ss T
      have h2 : EqBelow (m + 1) (polyProd (ss.map fun s => rankPoly s T))
          (polyProd (ss.map fun s => crownPoly m T s)) :=
        eqBelow_polyProd_map _ _ _ ss fun s hs => by
          have := size_lt_of_mem hs
          exact eqBelow_crownPoly m T s
      exact eqBelow_trans (eqBelow_mono h1 (by omega)) h2
termination_by S => S.size

/-- Two trees with the same crown polynomial have the same `c_j(·,T)`, `j ≤ m`. -/
theorem coeff_eq_of_crownPoly {m j : Nat} {S S' T : Tree} (hj : j ≤ m)
    (h : crownPoly m T S = crownPoly m T S') :
    coeff (rankPoly S T) j = coeff (rankPoly S' T) j := by
  rw [eqBelow_crownPoly m T S j (by omega), h, eqBelow_crownPoly m T S' j (by omega)]

theorem polyProd_single (p : List Nat) : polyProd [p] = p := polyMul_one p

/-- Lengthening the stem does not change the crown of level `m < |X|`. -/
theorem crownPoly_stem (m : Nat) (T X : Tree) (hX : m < X.size) :
    ∀ k : Nat, crownPoly m T (stem k X) = crownPoly m T X
  | 0 => rfl
  | k + 1 => by
    show crownPoly m T (node [stem k X]) = _
    rw [crownPoly]
    have hs : ¬ (node [stem k X]).size ≤ m := by
      have := size_stem X (k + 1)
      simp only [stem] at this
      omega
    rw [ite_eq_right hs, List.map, List.map, polyProd_single]
    exact crownPoly_stem m T X hX k

/-- `C_r[L_{a+1}, …, L_{a+1}]`: `r` legs with `a + 1` vertices each. -/
def eqLegs (r a : Nat) : Tree := node (List.replicate r (chain a))

theorem sumList_replicate (n c : Nat) : sumList (List.replicate n c) = n * c := by
  induction n with
  | zero => simp [sumList]
  | succ n ih => simp only [List.replicate_succ, sumList, ih, Nat.succ_mul]; omega

theorem size_eqLegs (r a : Nat) : (eqLegs r a).size = r * (a + 1) + 1 := by
  simp only [eqLegs, size, List.map_replicate, size_chain, sumList_replicate]; omega

theorem crownPoly_eqLegs (r a : Nat) (T : Tree) (hr : 1 ≤ r) :
    crownPoly (r * (a + 1)) T (eqLegs r a) = polyProd (List.replicate r (rankPoly (chain a) T)) := by
  have hs : ¬ (eqLegs r a).size ≤ r * (a + 1) := by rw [size_eqLegs]; omega
  unfold eqLegs at hs ⊢
  rw [crownPoly, ite_eq_right hs, List.map_replicate]
  congr 2
  have hc : (chain a).size ≤ r * (a + 1) := by
    rw [size_chain]
    have : 1 * (a + 1) ≤ r * (a + 1) := Nat.mul_le_mul_right _ hr
    omega
  match h : chain a with
  | node cs => rw [crownPoly, ite_eq_left (h ▸ hc)]

/-- **Multichains for spiders with a stem** (last claim of `lema:multicadenas`): for
`S = C₁^k[C_r[L_{a+1}, …, L_{a+1}]]` and every `T`,
`F_{S,T} ≡ F_{L_{a+1},T}^r (mod q^{r(a+1)+1})`. -/
theorem eqBelow_stem_eqLegs (k r a : Nat) (hr : 1 ≤ r) (T : Tree) :
    EqBelow (r * (a + 1) + 1) (rankPoly (stem k (eqLegs r a)) T)
      (polyProd (List.replicate r (rankPoly (chain a) T))) := by
  have h := eqBelow_crownPoly (r * (a + 1)) T (stem k (eqLegs r a))
  rw [crownPoly_stem _ T _ (by rw [size_eqLegs]; omega), crownPoly_eqLegs r a T hr] at h
  exact h

/-! ## The arithmetic of the new cases -/

/-- Case (C): `Δ_{k+3} = N - r² + r[j = 0] < 0`, since `N ≤ r` and `r ≥ 3`. -/
theorem caseC_ineq (N r : Nat) (hN : N ≤ r) (hr : 3 ≤ r) : N + r < r * r := by
  have : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  omega

/-- Case (B) with `k ≥ c + 1`: `Δ_{c+2} = w δ_{c+2}(T) - ν_{c+2}(T) > 0`, since
`δ_{c+2}(T) ≥ 2` and `ν_{c+2}(T) ≤ w`. -/
theorem caseB_far_pos (w δ ν : Nat) (hw : 1 ≤ w) (hδ : 2 ≤ δ) (hν : ν ≤ w) : ν < w * δ := by
  have : w * 2 ≤ w * δ := Nat.mul_le_mul_left w hδ
  omega

/-- Case (B) with `k = c`, first step (`lema:Bc1`): `Δ_{c+2} = r δ - ν - r(r-1) = 0` with
`2 ≤ δ ≤ r` and `ν ≤ r` forces `(δ, ν) = (r-1, 0)` or `(r, r)` (here `r = s + 3`). -/
theorem caseB_eq_first (s δ ν : Nat) (hδ : δ ≤ s + 3) (hν : ν ≤ s + 3)
    (h : (s + 3) * δ = ν + (s + 3) * (s + 2)) :
    (δ = s + 2 ∧ ν = 0) ∨ (δ = s + 3 ∧ ν = s + 3) := by
  rcases (show δ ≤ s + 1 ∨ δ = s + 2 ∨ δ = s + 3 by omega) with hd | rfl | rfl
  · have := Nat.mul_le_mul_left (s + 3) hd
    simp only [Nat.mul_add, Nat.add_mul] at this h
    omega
  · left; simp only [Nat.mul_add, Nat.add_mul] at h; omega
  · right; simp only [Nat.mul_add, Nat.add_mul] at h; omega

/-- Case (B) with `k = c`, second step (`lema:Bc2`): if `(δ_{c+2}, ν_{c+2}) = (r-1, 0)`, then
`ι₃ ≤ (r-1) + C(d₁,2) + C(d₂,2) + δ_{c+3} < C(r+1,2)`, with `d₁ + d₂ = r - 1`, `d_i ≥ 1`,
`δ_{c+3} ≤ r`; written with `d₁ = a + 1`, `d₂ = b + 1`, `r = a + b + 3` and doubled. -/
theorem caseB_eq_second (a b d : Nat) (hd : d ≤ a + b + 3) :
    2 * (a + b + 2) + (a + 1) * a + (b + 1) * b + 2 * d < (a + b + 3) * (a + b + 4) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Case (B) (the paper's case (e)) with `k = c`, structured trees (`lema:Bforma`): `Δ_{c+3} = (r - N) - r(d₁-1)(d₂-1)`
vanishes with `N ≤ r` and `d₁, d₂ ≥ 2` only if `(d₁-1)(d₂-1) = 1`, i.e. `d₁ = d₂ = 2`. -/
theorem caseB_split (x y : Nat) (h : x * y = 1) : x = 1 ∧ y = 1 := by
  rcases x with _ | _ | x
  · simp at h
  · simp at h; omega
  · rcases y with _ | y
    · simp at h
    · simp [Nat.succ_mul, Nat.mul_succ] at h; omega

/-! ## Kernel certificates for one representative of each new case -/

/-- `C_r[L_{a+1}^{r-1}, ·]`-style helpers: the trees of the certificates. -/
def S3c2 (k : Nat) : Tree := stem k (eqLegs 3 1)

/-- Case (B), `c = 2`, `r = 3`: `T = C₁[C₂[L₃, C₂[L₃, L₃]]]`. -/
def TBfar : Tree := stem 1 (node [chain 2, node [chain 2, chain 2]])

/-- Case (C), `k = 1`, `r = 3`: `S = C₁[C₃[L₃, L₃, L₃]]`, `T = C₁[C₂[L₂, C₂[L₂, L₂]]]`. -/
def SC : Tree := stem 1 (eqLegs 3 2)
def TC : Tree := stem 1 (node [chain 1, node [chain 1, chain 1]])

/-- Family `F2`, `c = 3`: `S = C₁³[C₄[L₃⁴]]`, `T = C₁²[C₂[C₂[L₅, L₅], C₂[L₅, L₅]]]`. -/
def SF2 : Tree := stem 3 (eqLegs 4 2)
def TF2 : Tree := stem 2 (node [node [chain 4, chain 4], node [chain 4, chain 4]])

/-- Family `T_{c,r}`, `(c, r) = (2, 3)`: `S = C₁²[C₃[L₂³]]`, `T = C₁[C₂[L₄, C₂[L₄, L₄]]]`. -/
def ST23 : Tree := stem 2 (eqLegs 3 1)
def TT23 : Tree := stem 1 (node [chain 3, node [chain 3, chain 3]])

theorem size_S3c2 (k : Nat) : (S3c2 k).size = k + 7 := by
  rw [S3c2, size_stem, size_eqLegs]
theorem size_TBfar : TBfar.size = 12 := by simp [TBfar, size, sumList, size_chain, size_stem]
theorem size_SC : SC.size = 11 := by rw [SC, size_stem, size_eqLegs]
theorem size_TC : TC.size = 9 := by simp [TC, size, sumList, size_chain, size_stem]
theorem size_SF2 : SF2.size = 16 := by rw [SF2, size_stem, size_eqLegs]
theorem size_TF2 : TF2.size = 25 := by simp [TF2, size, sumList, size_chain, size_stem]
theorem size_ST23 : ST23.size = 9 := by rw [ST23, size_stem, size_eqLegs]
theorem size_TT23 : TT23.size = 15 := by simp [TT23, size, sumList, size_chain, size_stem]

theorem cert_Bfar : coeff (rankPolyT 5 30 (S3c2 3) TBfar) 4 = 57 ∧
    coeff (rankPolyT 5 30 TBfar (S3c2 3)) 4 = 48 := by decide +kernel

theorem cert_C : coeff (rankPolyT 5 30 SC TC) 4 = 66 ∧
    coeff (rankPolyT 5 30 TC SC) 4 = 72 := by decide +kernel

theorem cert_F2 : coeff (rankPolyT 8 50 SF2 TF2) 7 = 1596 ∧
    coeff (rankPolyT 8 50 TF2 SF2) 7 = 1608 := by decide +kernel

theorem cert_T23 : coeff (rankPolyT 8 30 ST23 TT23) 7 = 727 ∧
    coeff (rankPolyT 8 30 TT23 ST23) 7 = 726 := by decide +kernel

/-- Case (B) with `k ≥ c + 1` (`c = 2`): `F_{C₁^k[C₃[L₂,L₂,L₂]], C₁[C₂[L₃, C₂[L₃,L₃]]]}` is not
palindromic for any `k ≥ 3`; `Δ₄ = 3·δ₄ - ν₄ = 9`, and the stem stabilises it. -/
theorem not_palindromic_Bfar : ∀ k : Nat, 3 ≤ k → ¬ Palindromic (rankPoly (S3c2 k) TBfar) := by
  have s : (S3c2 3).size + TBfar.size ≤ 30 := by rw [size_S3c2, size_TBfar]; omega
  refine not_palindromic_stem_of_coeff (eqLegs 3 1) TBfar (k := 3) (j := 4) (by omega) ?_
  show coeff (rankPoly (S3c2 3) TBfar) 4 ≠ coeff (rankPoly TBfar (S3c2 3)) 4
  rw [coeff_rankPolyT (K := 5) (by omega) s,
    coeff_rankPolyT (K := 5) (by omega) (by rw [Nat.add_comm]; exact s),
    cert_Bfar.1, cert_Bfar.2]
  decide

theorem not_palindromic_caseC : ¬ Palindromic (rankPoly SC TC) := by
  have s : SC.size + TC.size ≤ 30 := by rw [size_SC, size_TC]; omega
  apply not_pal_of_coeff 4
  rw [coeff_rankPolyT (K := 5) (by omega) s,
    coeff_rankPolyT (K := 5) (by omega) (by rw [Nat.add_comm]; exact s), cert_C.1, cert_C.2]
  decide

theorem not_palindromic_F2 : ¬ Palindromic (rankPoly SF2 TF2) := by
  have s : SF2.size + TF2.size ≤ 50 := by rw [size_SF2, size_TF2]; omega
  apply not_pal_of_coeff 7
  rw [coeff_rankPolyT (K := 8) (by omega) s,
    coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s), cert_F2.1, cert_F2.2]
  decide

theorem not_palindromic_T23 : ¬ Palindromic (rankPoly ST23 TT23) := by
  have s : ST23.size + TT23.size ≤ 30 := by rw [size_ST23, size_TT23]; omega
  apply not_pal_of_coeff 7
  rw [coeff_rankPolyT (K := 8) (by omega) s,
    coeff_rankPolyT (K := 8) (by omega) (by rw [Nat.add_comm]; exact s), cert_T23.1, cert_T23.2]
  decide


/-! ## Case (C) for `k = 1`, `r = 3`: an infinite family, via the crown lemma

`S = C₁[C₃[L_{a₁+1}, L_{a₂+1}, L_{a₃+1}]]` with `a_i ≥ 2` (legs of at least `k + 2 = 3`
vertices) against `T_j = C₁[C₂[L₂, C₁^j[C₂[L₂, L₂]]]]`, `j ≥ 0` (paper: `prop:casoC`, where
`Δ₄ = N - 9 + 3[j = 0] < 0`, `N = #{i : a_i ≥ 3}`).  By the crown lemma `c₄(S, T)` only
sees `min(a_i, 3)`, by the truncation lemma only `min(j, 1)`, and `c₄(T, S)` sees neither;
this leaves 16 + 1 kernel computations (the +1 is `c₄(T₀, S) = 72`). -/

/-- The crown of a chain: `crownPoly m T L_{a+1} = F_{L_{min(a,m-1)+1}, T}`. -/
theorem crownPoly_chain (m : Nat) (T : Tree) (hm : 1 ≤ m) :
    ∀ a : Nat, crownPoly m T (chain a) = rankPoly (chain (min a (m - 1))) T
  | 0 => by
    show crownPoly m T (node []) = _
    rw [crownPoly, ite_eq_left (by rw [size_nil]; omega), Nat.zero_min]; rfl
  | a + 1 => by
    show crownPoly m T (node [chain a]) = _
    by_cases h : (node [chain a]).size ≤ m
    · rw [crownPoly, ite_eq_left h]
      have : (node [chain a]).size = a + 2 := by
        have := size_chain (a + 1); exact this
      rw [show min (a + 1) (m - 1) = a + 1 by omega]; rfl
    · rw [crownPoly, ite_eq_right h, List.map, List.map, polyProd_single,
        crownPoly_chain m T hm a]
      have : (node [chain a]).size = a + 2 := by
        have := size_chain (a + 1); exact this
      rw [show min (a + 1) (m - 1) = min a (m - 1) by omega]

def SCa (a₁ a₂ a₃ : Nat) : Tree := stem 1 (node [chain a₁, chain a₂, chain a₃])

def TCj (j : Nat) : Tree := stem 1 (node [chain 1, stem j (node [chain 1, chain 1])])

theorem size_SCa (a₁ a₂ a₃ : Nat) : (SCa a₁ a₂ a₃).size = a₁ + a₂ + a₃ + 5 := by
  simp only [SCa, size_stem, size, List.map, sumList, size_chain]; omega

theorem size_TCj (j : Nat) : (TCj j).size = j + 9 := by
  simp only [TCj, size_stem, size, List.map, sumList, size_chain]; omega

theorem crownPoly_SCa (T : Tree) (a₁ a₂ a₃ : Nat) (ha : 1 ≤ a₁) :
    crownPoly 4 T (SCa a₁ a₂ a₃) = crownPoly 4 T (SCa (min a₁ 3) (min a₂ 3) (min a₃ 3)) := by
  unfold SCa
  rw [crownPoly_stem 4 T _ (by simp only [size, List.map, sumList, size_chain]; omega),
    crownPoly_stem 4 T _ (by simp only [size, List.map, sumList, size_chain]; omega)]
  have h1 : ¬ (node [chain a₁, chain a₂, chain a₃]).size ≤ 4 := by
    simp only [size, List.map, sumList, size_chain]; omega
  have h2 : ¬ (node [chain (min a₁ 3), chain (min a₂ 3), chain (min a₃ 3)]).size ≤ 4 := by
    simp only [size, List.map, sumList, size_chain]; omega
  rw [crownPoly, ite_eq_right h1, crownPoly, ite_eq_right h2]
  simp only [List.map, crownPoly_chain 4 T (by omega), Nat.min_assoc, Nat.min_self]

theorem crownPoly_TCj (S : Tree) (j : Nat) : crownPoly 4 S (TCj j) = crownPoly 4 S (TCj 0) := by
  unfold TCj
  have hY : ∀ j, ¬ (node [chain 1, stem j (node [chain 1, chain 1])]).size ≤ 4 := fun j => by
    simp only [size, List.map, sumList, size_chain, size_stem]; omega
  rw [crownPoly_stem 4 S _ (by have := hY j; omega),
    crownPoly_stem 4 S _ (by have := hY 0; omega), crownPoly, ite_eq_right (hY j),
    crownPoly, ite_eq_right (hY 0)]
  simp only [List.map]
  rw [crownPoly_stem 4 S _ (by simp only [size, List.map, sumList, size_chain]; omega)]
  rfl

theorem trunc_SCa (a₁ a₂ a₃ : Nat) (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) :
    trunc 3 (SCa a₁ a₂ a₃) = SCa 1 1 1 := by
  show node [node [trunc 1 (chain a₁), trunc 1 (chain a₂), trunc 1 (chain a₃)]] = _
  rw [trunc_chain_ge 1 a₁ h₁, trunc_chain_ge 1 a₂ h₂, trunc_chain_ge 1 a₃ h₃]; rfl

theorem trunc_TCj (j : Nat) (hj : 1 ≤ j) : trunc 3 (TCj j) = trunc 3 (TCj 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rfl

/-- The 16 + 1 kernel computations: `c₄(S, T_j)` for `a_i ∈ {2, 3}`, `j ∈ {0, 1}`, and
`c₄(T₀, C₁[C₃[L₂,L₂,L₂]]) = 72`. -/
theorem cert_caseC_family :
    (∀ x ∈ [(2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)],
      ∀ j ∈ [0, 1], coeff (rankPolyT 5 30 (SCa x.1 x.2.1 x.2.2) (TCj j)) 4 + 9 =
        72 + (if x.1 = 3 then 1 else 0) + (if x.2.1 = 3 then 1 else 0) + (if x.2.2 = 3 then 1 else 0)
          + (if j = 0 then 3 else 0)) ∧
    coeff (rankPolyT 5 30 (TCj 0) (SCa 1 1 1)) 4 = 72 := by decide +kernel

/-- **Case (C), `k = 1`, `r = 3`, every leg length and every `j`**: with legs of at least
three vertices (`a_i ≥ 2`), `F_{S,T_j}` is not palindromic; `Δ₄ = N - 9 + 3[j=0]`. -/
theorem not_palindromic_caseC_family (a₁ a₂ a₃ j : Nat) (h₁ : 2 ≤ a₁) (h₂ : 2 ≤ a₂)
    (h₃ : 2 ≤ a₃) : ¬ Palindromic (rankPoly (SCa a₁ a₂ a₃) (TCj j)) := by
  apply not_pal_of_coeff 4
  -- left side: only `min(a_i, 3)` and `min(j, 1)` matter
  have eL : coeff (rankPoly (SCa a₁ a₂ a₃) (TCj j)) 4 =
      coeff (rankPoly (SCa (min a₁ 3) (min a₂ 3) (min a₃ 3)) (TCj (min j 1))) 4 := by
    rw [coeff_eq_of_crownPoly (m := 4) (S' := SCa (min a₁ 3) (min a₂ 3) (min a₃ 3)) (by omega)
      (crownPoly_SCa _ a₁ a₂ a₃ (by omega))]
    rw [eqBelow_trunc 3 _ (TCj j) 4 (by omega), eqBelow_trunc 3 _ (TCj (min j 1)) 4 (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · rw [trunc_TCj j hj, show min j 1 = 1 by omega]
  -- right side: neither matters
  have eR : coeff (rankPoly (TCj j) (SCa a₁ a₂ a₃)) 4 = 72 := by
    rw [eqBelow_trunc 3 (TCj j) _ 4 (by omega), trunc_SCa a₁ a₂ a₃ (by omega) (by omega) (by omega),
      coeff_eq_of_crownPoly (m := 4) (S' := TCj 0) (by omega) (crownPoly_TCj _ j)]
    have s : (TCj 0).size + (SCa 1 1 1).size ≤ 30 := by rw [size_TCj, size_SCa]; omega
    rw [coeff_rankPolyT (K := 5) (by omega) s]
    exact cert_caseC_family.2
  rw [eL, eR]
  have hb : ∀ a, 2 ≤ a → min a 3 = 2 ∨ min a 3 = 3 := fun a ha => by omega
  have hj : min j 1 = 0 ∨ min j 1 = 1 := by omega
  have s : (SCa (min a₁ 3) (min a₂ 3) (min a₃ 3)).size + (TCj (min j 1)).size ≤ 30 := by
    rw [size_SCa, size_TCj]; omega
  rw [coeff_rankPolyT (K := 5) (by omega) s]
  have mem : (min a₁ 3, min a₂ 3, min a₃ 3) ∈
      [(2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)] := by
    rcases hb a₁ h₁ with e₁ | e₁ <;> rcases hb a₂ h₂ with e₂ | e₂ <;>
      rcases hb a₃ h₃ with e₃ | e₃ <;> simp [e₁, e₂, e₃]
  have memj : min j 1 ∈ [0, 1] := by rcases hj with e | e <;> simp [e]
  have := cert_caseC_family.1 _ mem _ memj
  simp only at this
  revert this
  repeat' split
  all_goals omega

/-! ## Examples -/

/-- For `(c, r) = (2, 3)` the coefficients `c₀, …, c₆` of `(ST23, TT23)` coincide. -/
example : (List.range 7).map (coeff (rankPoly ST23 TT23)) =
    (List.range 7).map (coeff (rankPoly TT23 ST23)) := by native_decide

/-- The crown lemma on an example: `c_j(C₁²[C₃[L₂³]], T) = [q^j] F_{L₂,T}³` for `j ≤ 6`. -/
example : (List.range 7).map (coeff (rankPoly ST23 TT23)) =
    (List.range 7).map (coeff (polyProd (List.replicate 3 (rankPoly (chain 1) TT23)))) := by
  native_decide

end Tree
