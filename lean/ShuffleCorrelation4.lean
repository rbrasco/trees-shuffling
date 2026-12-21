import ShuffleCorrelation3

/-!
# Polynomial certificates for the symmetric row/column correlation (Lean 4 core, no Mathlib)

Companion of `wip/round17/cor4/cor4.tex` (conj:simetrica3 of
`latex/extensiones/extensiones_III_cadenas.tex`: `F_{X,Q}(K) = Ω_{X×Q}(K) K^{nm} - Ω_X(K)^m Ω_Q(K)^n ≥ 0`).
Imports `ShuffleCorrelation3.lean` (and through it `Om`, `prodRel` of
`ShuffleCorrelationFull.lean`).

**Formalised** (`sorry`-free; `native_decide` only in `example`s):
* §1 (general) integer polynomials as coefficient lists (`evalP`, `addP`), the Taylor
  shift `shift1 p = p(z+1)` with **`evalP_shift1`**, and the certificate principle
  **`cert_nonneg`**: if all coefficients of `p(1+z)` are `≥ 0` then `p(K) ≥ 0` for every
  integer `K ≥ 1` (lema:certC4); **`cert_nonneg_shift`**: the same with `p(k+z)` and the
  values `p(1), …, p(k-1)`.
* §2 (instances) for `(X,Q) = (N,N), (N,K_{2,2}), (K_{2,2},K_{2,2})`: the integer polynomials
  `D·F_{X,Q}` computed by `scripts/shuffle_correlation4.py --lean` are `≥ 0` at every integer
  `K ≥ 1` (the certificate is checked by `native_decide`), and they agree with the brute-force
  counts `D·(Om(X×Q,K) K^{nm} - Om(X,K)^m Om(Q,K)^n)` (FNN checked at `K = 1`, FNN, FNK and
  FKK at `K = 2`).

**Not formalised:** that `D·F_{X,Q}` is the polynomial `D·(Ω_{X×Q}(K)K^{nm} - …)` for all `K`
(it is obtained in the script by interpolating `Ω_{X×Q}` at `K = 0,…,nm`, computed by multichains
of order ideals; `polorden` in `ShuffleCorrelationFull.lean` shows that `Om` is a polynomial of
degree `≤ p`, but the `ē_s` of a `16`-element poset are out of reach of brute force), and the
`5`- and `6`-element cases of teo:pequenosC4.
-/

namespace Cor4

/-! ## 1. Taylor shift and the certificate principle -/

/-- `evalP [c₀, c₁, …] x = c₀ + c₁ x + …` (Horner). -/
def evalP : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalP cs x

/-- Coefficientwise sum. -/
def addP : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

theorem evalP_addP : ∀ (p q : List Int) (x : Int), evalP (addP p q) x = evalP p x + evalP q x
  | [], q, x => by simp [addP, evalP]
  | a :: p, [], x => by simp [addP, evalP]
  | a :: p, b :: q, x => by
    simp only [addP, evalP]
    rw [evalP_addP p q x, Int.mul_add]
    omega

/-- Coefficients of `p(z+1)`. -/
def shift1 : List Int → List Int
  | [] => []
  | c :: cs => addP [c] (addP (0 :: shift1 cs) (shift1 cs))

theorem evalP_shift1 : ∀ (p : List Int) (x : Int), evalP (shift1 p) x = evalP p (x + 1)
  | [], x => rfl
  | c :: cs, x => by
    have ih := evalP_shift1 cs x
    simp only [shift1, evalP, evalP_addP]
    rw [ih, Int.add_mul, Int.one_mul]
    omega

/-- Iterated shift: coefficients of `p(z+k)`. -/
def shiftN : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => shift1 (shiftN k p)

theorem evalP_shiftN : ∀ (k : Nat) (p : List Int) (x : Int), evalP (shiftN k p) x = evalP p (x + k)
  | 0, p, x => by simp [shiftN]
  | k + 1, p, x => by
    simp only [shiftN]
    rw [evalP_shift1, evalP_shiftN k p (x + 1)]
    congr 1
    omega

theorem evalP_nonneg : ∀ (p : List Int) (x : Int), 0 ≤ x → (∀ c, c ∈ p → 0 ≤ c) → 0 ≤ evalP p x
  | [], _, _, _ => by simp [evalP]
  | c :: cs, x, hx, h => by
    simp only [evalP]
    have h1 : 0 ≤ c := h c (List.Mem.head _)
    have h2 : 0 ≤ evalP cs x := evalP_nonneg cs x hx (fun d hd => h d (List.Mem.tail _ hd))
    have h3 : 0 ≤ x * evalP cs x := Int.mul_nonneg hx h2
    omega

/-- Boolean form of "all coefficients are `≥ 0`" (for `native_decide`). -/
def allNonneg : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNonneg cs

theorem allNonneg_mem : ∀ (p : List Int), allNonneg p = true → ∀ c, c ∈ p → 0 ≤ c
  | [], _, c, hc => by cases hc
  | d :: ds, h, c, hc => by
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hc with
    | head => exact h.1
    | tail _ hc' => exact allNonneg_mem ds h.2 c hc'

/-- **lema:certC4.** If `p(1+z)` has nonnegative coefficients, then `p(K) ≥ 0` for all `K ≥ 1`. -/
theorem cert_nonneg (p : List Int) (h : allNonneg (shift1 p) = true) (K : Int) (hK : 1 ≤ K) :
    0 ≤ evalP p K := by
  have e : K = (K - 1) + 1 := by omega
  rw [e, ← evalP_shift1]
  exact evalP_nonneg _ _ (by omega) (allNonneg_mem _ h)

/-- With a shift `k`: nonnegative coefficients of `p(k+z)` and `p(1), …, p(k-1) ≥ 0`. -/
theorem cert_nonneg_shift (p : List Int) (k : Nat) (h : allNonneg (shiftN k p) = true)
    (hsmall : ∀ K : Nat, 1 ≤ K → K < k → 0 ≤ evalP p K) (K : Int) (hK : 1 ≤ K) :
    0 ≤ evalP p K := by
  by_cases hk : K < k
  · have : K = ((K.toNat : Nat) : Int) := by omega
    rw [this]; exact hsmall K.toNat (by omega) (by omega)
  · have e : K = (K - k) + (k : Int) := by omega
    rw [e, ← evalP_shiftN]
    exact evalP_nonneg _ _ (by omega) (allNonneg_mem _ h)

/-! ## 2. The three smallest pairs outside the arborescent class -/

/-- `13773173686272000 * F` for FNN (coefficients of `K^0, K^1, ...`). -/
def FNN : List Int := [0, 0, 0, 0, 0, 0, 0, 0, -32032000, -896896000, -12268256000, -108940832000, -704203500000, -3522951432000, -14160432286000, -46870789966000, -129926196525125, -303856611023200, -590368137074360, -1020665028474784, -1495091249375084, -1551831762014560, -823410091298600, 384373330195712, 1367406982486402, 1661580079908320, 1331211877132280, 774213591853728, 332523254151348, 103704925841440, 22343930774680, 2985052839344, 186565802459]

def FNNden : Int := 13773173686272000

/-- `376610217984000 * F` for FNK (coefficients of `K^0, K^1, ...`). -/
def FNK : List Int := [0, 0, 0, 0, 0, 0, 0, 0, -14014000, -308308000, -3328325000, -23424401000, -120521275875, -482074593000, -1556839784500, -4162539881500, -9376029913250, -18099961108600, -29766704063390, -43085654758648, -50788341368603, -36850644468820, 237900639340, 37373903290724, 53611752783589, 47835594503840, 31391319077690, 15729938010696, 6019087571406, 1720007862580, 348895931860, 45163851728, 2822740733]

def FNKden : Int := 376610217984000

/-- `1471133664000 * F` for FKK (coefficients of `K^0, K^1, ...`). -/
def FKK : List Int := [0, 0, 0, 0, 0, 0, 0, 0, -875875, -14014000, -112112000, -595595000, -2354352000, -7357350000, -18859340500, -40626586000, -74778704000, -123103241800, -176441794880, -219021816784, -213002859794, -91704056080, 110444020960, 248633977592, 255835503352, 184120267760, 102719122220, 45395317968, 15743018928, 4172386120, 802079200, 100710224, 6294389]

def FKKden : Int := 1471133664000

/-- `N` on `{0,1,2,3}`: `0 < 2`, `0 < 3`, `1 < 3`. -/
def rN (i j : Nat) : Bool := (i == 0 && (j == 2 || j == 3)) || (i == 1 && j == 3)
/-- `K_{2,2}` on `{0,1,2,3}`: `0, 1 < 2, 3`. -/
def rK (i j : Nat) : Bool := (i == 0 || i == 1) && (j == 2 || j == 3)

-- teo:pequenosC4: the certified polynomials are `≥ 0` for all `K ≥ 1`.
example : ∀ K : Int, 1 ≤ K → 0 ≤ evalP FNN K := cert_nonneg FNN (by native_decide)
example : ∀ K : Int, 1 ≤ K → 0 ≤ evalP FNK K := cert_nonneg FNK (by native_decide)
example : ∀ K : Int, 1 ≤ K → 0 ≤ evalP FKK K := cert_nonneg FKK (by native_decide)

-- The polynomials agree with the brute-force counts at `K = 1, 2`.
example : evalP FNN 1 = FNNden * ((Om (prodRel 4 rN rN) 16 1 : Int) * 1 ^ 16 - (Om rN 4 1 : Int) ^ 8) := by
  native_decide
example : evalP FNN 2 = FNNden * ((Om (prodRel 4 rN rN) 16 2 : Int) * 2 ^ 16 - (Om rN 4 2 : Int) ^ 8) := by
  native_decide
example : evalP FNK 2 =
    FNKden * ((Om (prodRel 4 rN rK) 16 2 : Int) * 2 ^ 16 - (Om rN 4 2 : Int) ^ 4 * (Om rK 4 2 : Int) ^ 4) := by
  native_decide
example : evalP FKK 2 = FKKden * ((Om (prodRel 4 rK rK) 16 2 : Int) * 2 ^ 16 - (Om rK 4 2 : Int) ^ 8) := by
  native_decide
-- `Ω_N(K)` and `Ω_{K_{2,2}}(K)` for `K ≤ 5` (as in the script).
example : (List.range 6).map (Om rN 4) = [0, 1, 8, 31, 85, 190] := by native_decide
example : (List.range 6).map (Om rK 4) = [0, 1, 7, 26, 70, 155] := by native_decide

end Cor4
