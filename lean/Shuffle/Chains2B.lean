import Shuffle.Families
import Shuffle.Theorems

/-!
# `Shuffle.Chains2B`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleChains2.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleChainBounds.lean`
* `ShuffleChains2.lean`
* `ShuffleCorrelation.lean`
* `ShuffleCorrelationTrees.lean`
-/

section

namespace Tree

/-! ## A. Linear extensions of a finite relation, abstractly

`ext r xs` counts the orderings of the list `xs` in which `y` comes before `x`
whenever `r y x` (for `y ≠ x`), by choosing a minimal first element. -/

section Abstract
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

/-- `x` is minimal in `xs` for the precedence relation `r` (`r y x`: `y` before `x`). -/
def isMinB (r : α → α → Bool) (xs : List α) (x : α) : Bool :=
  xs.all fun y => decide (y = x) || !(r y x)

/-- Remove `x` (all its copies) from `xs`. -/
def del (x : α) (xs : List α) : List α := xs.filter fun y => decide (y ≠ x)

theorem length_del_lt {x : α} {xs : List α} (h : x ∈ xs) : (del x xs).length < xs.length := by
  have := length_filter_lt (fun y => decide (y ≠ x)) (fun _ => true) (fun _ _ => rfl) xs
    ⟨x, h, rfl, by simp⟩
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at this

/-- The number of linear extensions of `xs` for the precedence `r`. -/
def ext (r : α → α → Bool) (xs : List α) : Nat :=
  if xs = [] then 1 else
  sumList ((xs.filter (isMinB r xs)).attach.map fun x => ext r (del x.1 xs))
termination_by xs.length
decreasing_by exact length_del_lt (List.mem_filter.mp x.2).1

end Abstract

/-! ## B. `linExtCount` as an abstract count

`Qr c d` says that cell `c` must be added before cell `d`: `c ≤ d` in
`V(S) × V(T)^op` (Lean's admissible sets are its down-sets). -/

def Qr (c d : Cell) : Bool := decide (c.1 <+: d.1) && decide (d.2 <+: c.2)

/-! ## D. `e(S,C)` and the row-by-row lower bound -/

/-- The prefix order on vertices (`v ≤ v'` in `V(S)`: `v` is an ancestor of `v'`). -/
def pre (a b : Vertex) : Bool := decide (a <+: b)

/-! ## G. Knuth's hook formula for `e(S, C)` -/

def prodList' : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList' xs

/-- `∏_{u ∈ U} |{v ∈ V : u ≤ v}|`: the hook lengths of `U` computed inside `V`. -/
def hooks (U V : List Vertex) : Nat := prodList' (U.map fun u => (V.filter (pre u)).length)

/-- `∏_{v ∈ V(S)} h_v` with `h_v = |{v' ∈ V(S) : v' ≥ v}|`. -/
def hookProd (S : Tree) : Nat := hooks (vertices S) (vertices S)

end Tree
end
