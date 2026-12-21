import Shuffle.Symmetry

/-!
# The q-shuffle series (goal N1), Lean 4 core, no Mathlib

`rankPoly S T` is `F_{S,T}` (`ShuffleRank.lean`); `L k` has `k + 1` vertices, so the
paper's `F_{S,L_n}` is `Fs S n` below (`Fs S 0 = 1`, the unit tree `η`). In particular Lean's
`L (n + 1)` is the paper's `L_{n+2}`.

* `rankPoly_L_succ` (general): `rankPoly S (L (n+1)) = ∏ᵢ rankPoly Sᵢ (L (n+1)) + q^{n_S} rankPoly S (L n)`,
  i.e. `eq:qrec` of the paper with `T = L_m`, `m = n+2 ≥ 2` (`m = 1` is trivial):
  `F_{S,L_m} = ∏ᵢ F_{Sᵢ,L_m} + q^{n_S} F_{S,L_{m-1}}`, so `(1 - x q^{n_S}) Σₙ F_{S,L_n} xⁿ = ⊙ᵢ Σₙ F_{Sᵢ,L_n} xⁿ`
  (q-ordinal step).
* Examples (`native_decide`): the numerator `(x;q)_{p+1} Σₙ F_{S,L_n} xⁿ` has no
  `x^p`, `x^{p+1}` terms (rationality, `n1-teo:serie`); it is the Carlitz polynomial
  for `St_3`; `F_{L_n,St_a} = Σ_{i ≤ n+1} q^{i-1}[i]^a`; the two-stars closed form.
-/

namespace Tree

theorem rankPoly_L_succ (ss : List Tree) (n : Nat) :
    rankPoly (node ss) (L (n + 1)) =
      polyAdd (polyProd (ss.map fun s => rankPoly s (L (n + 1))))
              (shiftBy (node ss).size (rankPoly (node ss) (L n))) := by
  show rankPoly (node ss) (node [L n]) = _
  rw [rankPoly]; simp only [L, List.map, polyProd, polyMul_one]

/-- `F_{S,L_n}` in the paper's indexing. -/
def Fs (S : Tree) : Nat → List Nat
  | 0 => [1]
  | k + 1 => rankPoly S (L k)

def trimZ (l : List Nat) : List Nat := (l.reverse.dropWhile (· == 0)).reverse

/-- The part of `[xⁿ] (x;q)_{p+1} Σₖ F_{S,L_k} xᵏ` with sign `(-1)^par`:
`Σ_{j ≡ par} q^{C(j,2)} [p+1 choose j]_q F_{S,L_{n-j}}`. -/
def numPart (S : Tree) (n par : Nat) : List Nat :=
  ((List.range (min n (S.size + 1) + 1)).filter (fun j => j % 2 == par)).foldl
    (fun acc j => polyAdd acc (shiftBy (j * (j - 1) / 2)
      (polyMul (gauss j (S.size + 1 - j)) (Fs S (n - j))))) []

def polyPow (a : List Nat) : Nat → List Nat
  | 0 => [1]
  | k + 1 => polyMul a (polyPow a k)

def qint (i : Nat) : List Nat := List.replicate i 1

def sample : List Tree :=
  [St 3, node [St 2], node [node [], St 1], node [L 1, node []], St 4, node [St 1, St 1]]

/-- Rationality: no `x^p`, `x^{p+1}` terms in the numerator. -/
example : sample.all (fun S => [S.size, S.size + 1].all fun n =>
    trimZ (numPart S n 0) == trimZ (numPart S n 1)) := by native_decide

/-- `W_{St_3} = 1 + (2q + 2q²) x + q³ x²` (Carlitz). -/
example : [([1] : List Nat), [0, 2, 2], [0, 0, 0, 1]].zipIdx.all (fun (w, n) =>
    trimZ (numPart (St 3) n 0) == trimZ (polyAdd (numPart (St 3) n 1) w)) := by native_decide

/-- `F_{L_{n+1},St_a} = Σ_{i=1}^{n+2} q^{i-1} [i]^a`. -/
example : (List.range 4).all (fun n => (List.range 4).all fun a =>
    trimZ (rankPoly (L n) (St a)) == trimZ ((List.range (n + 2)).foldl
      (fun acc i => polyAdd acc (shiftBy i (polyPow (qint (i + 1)) a))) [])) := by native_decide

/-- `F_{St_a,St_b} = (1 + q(1+q)^b)^a + q^{a+1}((1+q)^a + q^{a+1})^b`. -/
example : (List.range 4).all (fun a => (List.range 4).all fun b =>
    trimZ (rankPoly (St a) (St b)) == trimZ (polyAdd
      (polyPow (polyAdd [1] (shiftBy 1 (polyPow [1, 1] b))) a)
      (shiftBy (a + 1) (polyPow (polyAdd (polyPow [1, 1] a) (shiftBy (a + 1) [1])) b)))) := by
  native_decide

end Tree
