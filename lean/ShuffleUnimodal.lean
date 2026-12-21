import ShuffleRank

/-!
# Unimodality of the rank polynomial (Lean 4 core, no Mathlib)

Companion to `wip/round20/n3/n3.tex` (goal N3) and `scripts/shuffle_unimodal.py`.

Proved here (general, no computation):
* `sumF_signs`        the sign argument behind `prop:n2ventana` and `prop:n3amplitud`: a sum of
                      difference sequences, each `≥ 0` up to its threshold and `≤ 0` after it, is
                      `≥ 0` up to the least threshold and `≤ 0` after the largest;
* `unimodal_of_signs` a sequence whose differences are `≥ 0` up to `a` and `≤ 0` from `a + 2`
                      on is unimodal (one free step in between);
* `unimodal_of_spread` the two together: thresholds in `[lo, lo + 1]` (amplitude `≤ 1`) give a
                      unimodal sequence.

`native_decide` is used only in `example`s: the non-unimodal pair `(L_2, T)` of
`prop:nounimodal`, unimodality of `F_{S,L_n}` for the trees with `≤ 4` vertices (`n ≤ 12`),
the top `1, 1, 1 + r` of `F_{S,L_n}` (never log-concave), and `ex:n3contra(i)`:
`(L_2, C_1^k[St_4])` is not unimodal for `3 ≤ k ≤ 12`.
-/

namespace Tree.Unimodal

/-- `d` changes sign at `a`: `d k ≥ 0` for `k ≤ a` and `d k ≤ 0` for `k > a`. -/
def SignAt (d : Int → Int) (a : Int) : Prop := (∀ k, k ≤ a → 0 ≤ d k) ∧ (∀ k, a < k → d k ≤ 0)

/-- Pointwise sum of a list of sequences (the thresholds are carried along). -/
def sumF : List ((Int → Int) × Int) → Int → Int
  | [], _ => 0
  | x :: l, k => x.1 k + sumF l k

theorem sumF_signs (lo hi : Int) : ∀ l : List ((Int → Int) × Int),
    (∀ x ∈ l, SignAt x.1 x.2 ∧ lo ≤ x.2 ∧ x.2 ≤ hi) →
    (∀ k, k ≤ lo → 0 ≤ sumF l k) ∧ (∀ k, hi < k → sumF l k ≤ 0)
  | [], _ => ⟨fun _ _ => by simp [sumF], fun _ _ => by simp [sumF]⟩
  | x :: l, h => by
    have ih := sumF_signs lo hi l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ⟨⟨h1, h2⟩, h3, h4⟩ := h x (List.mem_cons_self ..)
    exact ⟨fun k hk => by have := h1 k (by omega); have := ih.1 k hk; simp [sumF]; omega,
           fun k hk => by have := h2 k (by omega); have := ih.2 k hk; simp [sumF]; omega⟩

/-- `c` is unimodal with a peak at `m`. -/
def UnimodalAt (c : Int → Int) (m : Int) : Prop :=
  (∀ i j, i ≤ j → j ≤ m → c i ≤ c j) ∧ (∀ i j, m ≤ i → i ≤ j → c j ≤ c i)

theorem chain_up (c : Int → Int) (m : Int) (h : ∀ k, k ≤ m → c (k - 1) ≤ c k) :
    ∀ (n : Nat) (i : Int), i + n ≤ m → c i ≤ c (i + n)
  | 0, i, _ => by simp
  | n + 1, i, hi => by
    have h1 := chain_up c m h n i (by omega)
    have h2 := h (i + (n + 1 : Nat)) (by omega)
    rw [show i + ((n + 1 : Nat) : Int) - 1 = i + n by omega] at h2
    exact Int.le_trans h1 h2

theorem chain_down (c : Int → Int) (m : Int) (h : ∀ k, m < k → c k ≤ c (k - 1)) :
    ∀ (n : Nat) (i : Int), m ≤ i → c (i + n) ≤ c i
  | 0, i, _ => by simp
  | n + 1, i, hi => by
    have h1 := chain_down c m h n i hi
    have h2 := h (i + (n + 1 : Nat)) (by omega)
    rw [show i + ((n + 1 : Nat) : Int) - 1 = i + n by omega] at h2
    exact Int.le_trans h2 h1

theorem unimodalAt_of_steps (c : Int → Int) (m : Int) (hu : ∀ k, k ≤ m → c (k - 1) ≤ c k)
    (hd : ∀ k, m < k → c k ≤ c (k - 1)) : UnimodalAt c m := by
  refine ⟨fun i j hij hjm => ?_, fun i j hmi hij => ?_⟩
  · have := chain_up c m hu (j - i).toNat i (by omega)
    rwa [show i + ((j - i).toNat : Int) = j by omega] at this
  · have := chain_down c m hd (j - i).toNat i hmi
    rwa [show i + ((j - i).toNat : Int) = j by omega] at this

/-- Differences `≥ 0` up to `a`, `≤ 0` from `a + 2` on: unimodal (peak at `a` or `a + 1`). -/
theorem unimodal_of_signs (c : Int → Int) (a : Int)
    (hup : ∀ k, k ≤ a → c (k - 1) ≤ c k) (hdn : ∀ k, a + 2 ≤ k → c k ≤ c (k - 1)) :
    ∃ m, UnimodalAt c m := by
  by_cases h : c a ≤ c (a + 1)
  · refine ⟨a + 1, unimodalAt_of_steps c _ (fun k hk => ?_) (fun k hk => hdn k (by omega))⟩
    by_cases hk' : k ≤ a
    · exact hup k hk'
    · rw [show k = a + 1 by omega, show a + 1 - 1 = a by omega]; exact h
  · refine ⟨a, unimodalAt_of_steps c _ hup (fun k hk => ?_)⟩
    by_cases hk' : k = a + 1
    · rw [hk', show a + 1 - 1 = a by omega]; omega
    · exact hdn k (by omega)

/-- `prop:n3amplitud`: if `Δc` is a sum of sequences changing sign at thresholds in
`[lo, lo + 1]`, then `c` is unimodal. -/
theorem unimodal_of_spread (c : Int → Int) (l : List ((Int → Int) × Int)) (lo : Int)
    (hl : ∀ x ∈ l, SignAt x.1 x.2 ∧ lo ≤ x.2 ∧ x.2 ≤ lo + 1)
    (hc : ∀ k, c k - c (k - 1) = sumF l k) : ∃ m, UnimodalAt c m := by
  have ⟨h1, h2⟩ := sumF_signs lo (lo + 1) l hl
  exact unimodal_of_signs c lo (fun k hk => by have := h1 k hk; have := hc k; omega)
    (fun k hk => by have := h2 k (by omega); have := hc k; omega)

/-! ## Examples (computation) -/

/-- Weak unimodality of a coefficient list: no `i < j < k` with `l_j < l_i` and `l_j < l_k`. -/
def noValleyB (l : List Nat) : Bool :=
  (List.range l.length).all fun j =>
    !(((List.range j).any fun i => l[j]! < l[i]!) &&
      ((List.range l.length).any fun k => j < k && l[j]! < l[k]!))

/-- `L_{n+1}`: the linear tree with `n + 1` vertices. -/
def lin : Nat → Tree
  | 0 => node []
  | n + 1 => node [lin n]

def star (a : Nat) : Tree := node (List.replicate a (node []))
/-- `C_1^k[X]`. -/
def stem : Nat → Tree → Tree
  | 0, X => X
  | k + 1, X => node [stem k X]

/-- The tree `T` of `prop:nounimodal`. -/
def T6 : Tree := node [node [node [], node [node [], node []]]]

/-- `F_{S,L_n}` (`L_n` has `n` vertices). -/
def FL (S : Tree) (n : Nat) : List Nat := rankPoly S (lin (n - 1))

example : rankPoly (lin 1) T6 = [1, 1, 2, 3, 6, 8, 9, 8, 9, 8, 6, 3, 1] := by native_decide
example : noValleyB (rankPoly (lin 1) T6) = false := by native_decide

/-- The four non-linear trees with at most four vertices (amplitude `≤ 1`). -/
def small : List Tree :=
  [star 2, star 3, node [star 2], node [node [node []], node []]]

example : (small.all fun S => (List.range 12).all fun n => noValleyB (FL S (n + 1))) = true := by
  native_decide

/-- Top of `F_{S,L_n}`: `1, 1, 1 + r` (so never log-concave), for a few trees and `n ≤ 6`. -/
example : ([T6, star 3, node [star 2], lin 4].all fun S => (List.range 5).all fun n =>
    match (FL S (n + 2)).reverse with
    | a :: b :: c :: _ => a == 1 && b == 1 && c == 1 + (match S with | node cs => cs.length)
                          && decide (b * b < a * c)
    | _ => false) = true := by native_decide

/-- `ex:n3contra(i)`: `(L_2, C_1^k[St_4])` is not unimodal for `3 ≤ k ≤ 12`. -/
example : ((List.range 10).all fun k => !noValleyB (rankPoly (lin 1) (stem (k + 3) (star 4)))) = true := by
  native_decide

end Tree.Unimodal
