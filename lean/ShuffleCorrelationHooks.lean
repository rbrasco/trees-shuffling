import ShuffleChains2
import ShuffleCorrelationTrees

/-!
# `cor:correlacion`, first form (hook products) (Lean 4 core, no Mathlib)

Imports `ShuffleChains2.lean` (**`hook_formula : e(S,C) · ∏_{v ∈ V(S)} h_v = n_S!`**,
prop:cadenasgen(ii), with `hooks`, `hookProd`, `prodList'`, `pre` of `Shuffle/Chains2B.lean`)
and `ShuffleCorrelationTrees.lean` (**`correlacion_trees`**, the second form of
cor:correlacion; `correlacion2_op`, the form `X^op × Q` of teo:correlacion2; `relV`,
`linExtCount_C_eq_lin`, `fact_eq`).

Proved here (no `sorry`; `native_decide` only in `example`s):
* `hook S v = |{v' ∈ V(S) : v' ≥ v}|` (the paper's `h_v`, roots at the bottom) and
  `cellHookProd S T = ∏_{v ∈ V(S)} ∏_{w ∈ V(T)} h_v h_w`, the product taken literally over the
  cells `V(S) × V(T)`; `cellHookProd_eq : cellHookProd S T = (∏_v h_v)^{n_T} (∏_w h_w)^{n_S}`.
* **`correlacion_hooks`** (cor:correlacion, first form, multiplied out): for all trees `S`, `T`,
  `(n_S n_T)! ≤ e(S,T) · ∏_{v,w} h_v h_w`; **`correlacion_hooks_rat`**, the same as stated in
  the paper, in `Rat`: `(n_S n_T)! / ∏_{v,w} h_v h_w ≤ e(S,T)`.
  From `correlacion_trees` and `hook_formula` for `S` and `T`, as in the paper's proof.
* **`correlacion_hooks_poset`** (the last clause of cor:correlacion, i.e. teo:correlacion with
  `X = V(S)`, `S` a tree, `Q` any finite relation on `{0, …, m-1}`):
  `(n_S m)! e(Q)^{n_S} ≤ e(V(S)^op × Q) (∏_v h_v)^m (m!)^{n_S}`, i.e.
  `e(V(S)^op × Q)/(n_S m)! ≥ (∏_v h_v^{-1})^m (e(Q)/m!)^{n_S}`.
  From `correlacion2_op` and `hook_formula`.

**Not formalised**: teo:correlacion for an arbitrary poset `X` (the volume argument) and
lema:volumen; the clause for `S` a rooted *forest* (Lean's `Tree` has one root).
-/

namespace ShuffleCorrelationHooks

open Tree (vertices cells pairs linExtCount C hooks hookProd pre prodList' prodList'_append
  hook_formula)
open ShuffleCorrelationTrees (correlacion_trees correlacion2_op relV opRel linExtCount_C_eq_lin
  fact_eq)

/-! ## 1. Hook products over the cells -/

/-- The hook length `h_v = |{v' ∈ V(S) : v' ≥ v}|` (`pre v v'`: `v` is an ancestor of `v'`). -/
def hook (S : _root_.Tree) (v : Tree.Vertex) : Nat := ((vertices S).filter (pre v)).length

/-- `∏_{v ∈ V(S)} ∏_{w ∈ V(T)} h_v h_w`, as a product over the cells `V(S) × V(T)`. -/
def cellHookProd (S T : _root_.Tree) : Nat :=
  prodList' ((cells S T).map fun c => hook S c.1 * hook T c.2)

theorem hookProd_eq (S : _root_.Tree) : hookProd S = prodList' ((vertices S).map (hook S)) := rfl

theorem prodList'_map_mul {α : Type} (f g : α → Nat) : ∀ l : List α,
    prodList' (l.map fun x => f x * g x) = prodList' (l.map f) * prodList' (l.map g)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, prodList']; rw [prodList'_map_mul f g xs]; ac_rfl

theorem prodList'_map_const {α : Type} (c : Nat) : ∀ l : List α,
    prodList' (l.map fun _ => c) = c ^ l.length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, prodList', List.length_cons]
    rw [prodList'_map_const c xs, Nat.pow_succ, Nat.mul_comm]

theorem prodList'_map_pow {α : Type} (f : α → Nat) (k : Nat) : ∀ l : List α,
    prodList' (l.map fun x => f x ^ k) = prodList' (l.map f) ^ k
  | [] => by simp [prodList']
  | x :: xs => by
    simp only [List.map_cons, prodList']; rw [prodList'_map_pow f k xs, Nat.mul_pow]

theorem prodList'_pairs (f : Tree.Cell → Nat) (ts : List Tree.Vertex) : ∀ ss : List Tree.Vertex,
    prodList' ((pairs ss ts).map f) = prodList' (ss.map fun s => prodList' (ts.map fun t => f (s, t)))
  | [] => rfl
  | s :: ss => by
    simp only [pairs, List.map_append, List.map_map, List.map_cons, prodList'_append, prodList']
    rw [prodList'_pairs f ts ss]; rfl

/-- `∏_{v,w} h_v h_w = (∏_v h_v)^{n_T} (∏_w h_w)^{n_S}`. -/
theorem cellHookProd_eq (S T : _root_.Tree) :
    cellHookProd S T = hookProd S ^ (vertices T).length * hookProd T ^ (vertices S).length := by
  unfold cellHookProd cells
  rw [prodList'_pairs]
  simp only []
  have h1 : ∀ s, prodList' ((vertices T).map fun t => hook S s * hook T t) =
      hook S s ^ (vertices T).length * hookProd T := by
    intro s; rw [prodList'_map_mul (fun _ => hook S s) (hook T), prodList'_map_const, hookProd_eq]
  rw [List.map_congr_left (fun s _ => h1 s),
    prodList'_map_mul (fun s => hook S s ^ (vertices T).length) (fun _ => hookProd T),
    prodList'_map_pow, prodList'_map_const, ← hookProd_eq]

theorem hookProd_pos (S : _root_.Tree) : 0 < hookProd S := by
  apply Nat.pos_of_ne_zero; intro e
  have h := hook_formula S; rw [e, Nat.mul_zero] at h
  have := Tree.fact_pos (vertices S).length; omega

theorem linExtCount_C_pos (S : _root_.Tree) : 0 < linExtCount S C := by
  apply Nat.pos_of_ne_zero; intro e
  have h := hook_formula S; rw [e, Nat.zero_mul] at h
  have := Tree.fact_pos (vertices S).length; omega

/-! ## 2. The corollary -/

/-- **Corollary `cor:correlacion`, first form** (multiplied out): for all trees `S`, `T`,
`e(S,T) ≥ (n_S n_T)! / ∏_{v ∈ V(S)} ∏_{w ∈ V(T)} h_v h_w`, i.e.
`(n_S n_T)! ≤ e(S,T) · ∏_{v,w} h_v h_w`. -/
theorem correlacion_hooks (S T : _root_.Tree) :
    fact ((vertices S).length * (vertices T).length) ≤ linExtCount S T * cellHookProd S T := by
  have hc := correlacion_trees S T
  have heS := linExtCount_C_pos S
  have heT := linExtCount_C_pos T
  have hS := hook_formula S
  have hT := hook_formula T
  rw [fact_eq] at hS hT
  rw [cellHookProd_eq]
  -- abbreviations
  generalize (vertices S).length = nS at *
  generalize (vertices T).length = nT at *
  generalize linExtCount S C = eS at *
  generalize linExtCount T C = eT at *
  have hHS := hookProd_pos S
  have hHT := hookProd_pos T
  generalize hookProd S = HS at *
  generalize hookProd T = HT at *
  generalize linExtCount S T = E at *
  generalize fact (nS * nT) = F at *
  rw [← hS, ← hT] at hc
  -- `hc : eS^nT eT^nS F ≤ E (eS HS)^nT (eT HT)^nS`; multiply by `HS^nT HT^nS`, cancel
  have hpos : 0 < eS ^ nT * eT ^ nS := by
    exact Nat.mul_pos (Nat.pow_pos heS) (Nat.pow_pos heT)
  have hpos' : 0 < HS ^ nT * HT ^ nS := Nat.mul_pos (Nat.pow_pos hHS)
    (Nat.pow_pos hHT)
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [Nat.mul_pow, Nat.mul_pow] at hc
  have := Nat.mul_le_mul_right (HS ^ nT * HT ^ nS) hc
  apply Nat.le_of_mul_le_mul_right _ hpos'
  calc eS ^ nT * eT ^ nS * F * (HS ^ nT * HT ^ nS)
      = eS ^ nT * eT ^ nS * F * (HS ^ nT * HT ^ nS) := rfl
    _ ≤ E * (eS ^ nT * HS ^ nT) * (eT ^ nS * HT ^ nS) * (HS ^ nT * HT ^ nS) := this
    _ = eS ^ nT * eT ^ nS * (E * (HS ^ nT * HT ^ nS)) * (HS ^ nT * HT ^ nS) := by ac_rfl

/-- **Corollary `cor:correlacion`, first form, as stated** (in `Rat`):
`e(S,T) ≥ (n_S n_T)! / ∏_{v ∈ V(S)} ∏_{w ∈ V(T)} h_v h_w`. -/
theorem correlacion_hooks_rat (S T : _root_.Tree) :
    (fact ((vertices S).length * (vertices T).length) : Rat) / (cellHookProd S T : Rat) ≤
      (linExtCount S T : Rat) := by
  have hP : (0 : Rat) < (cellHookProd S T : Rat) := by
    rw [cellHookProd_eq]
    exact Rat.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (hookProd_pos S))
      (Nat.pow_pos (hookProd_pos T)))
  have h := Rat.natCast_le_natCast.mpr (correlacion_hooks S T)
  rw [Rat.natCast_mul] at h
  apply Rat.le_of_mul_le_mul_right _ hP
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hP)]

/-- **The last clause of `cor:correlacion`** (teo:correlacion with `X = V(S)`, `S` a tree, and
`Q` any finite relation on `{0, …, m-1}`, `m ≥ 1`):
`e(V(S)^op × Q)/(n_S m)! ≥ (∏_{v ∈ V(S)} h_v^{-1})^m (e(Q)/m!)^{n_S}`, multiplied out. -/
theorem correlacion_hooks_poset (S : _root_.Tree) (rQ : Nat → Nat → Bool) (m : Nat) (hm : 1 ≤ m) :
    fact ((vertices S).length * m) * lin rQ m ^ (vertices S).length ≤
      lin (prodRel m (opRel (relV S)) rQ) ((vertices S).length * m) * hookProd S ^ m *
        fact m ^ (vertices S).length := by
  have hc := correlacion2_op (relV S) rQ _ m (ShuffleCorrelationTrees.vertices_pos S) hm
  have hS := hook_formula S
  have heS := linExtCount_C_pos S
  rw [fact_eq, linExtCount_C_eq_lin] at hS
  rw [linExtCount_C_eq_lin] at heS
  have hHS := hookProd_pos S
  generalize (vertices S).length = n at *
  generalize lin (relV S) n = eS at *
  generalize hookProd S = HS at *
  generalize lin (prodRel m (opRel (relV S)) rQ) (n * m) = E at *
  generalize fact (n * m) = F at *
  rw [← hS] at hc
  have hpos : 0 < eS ^ m := Nat.pow_pos heS
  have hpos' : 0 < HS ^ m := Nat.pow_pos hHS
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hpos hpos')
  rw [Nat.mul_pow] at hc
  calc eS ^ m * HS ^ m * (F * lin rQ m ^ n)
      = eS ^ m * lin rQ m ^ n * F * HS ^ m := by ac_rfl
    _ ≤ E * fact m ^ n * (eS ^ m * HS ^ m) * HS ^ m := Nat.mul_le_mul_right _ hc
    _ = eS ^ m * HS ^ m * (E * HS ^ m * fact m ^ n) := by ac_rfl

/-! ## 3. Examples -/

/-- `L_2 × L_2`: `e = 2 ≥ 4!/(1·2)^2(1·2)^2 = 24/16`; `St_2 × St_2`: `e(St_2,St_2) · 3^3·3^3 ≥ 9!`. -/
example : cellHookProd (.node [.node []]) (.node [.node []]) = 16 ∧
    cellHookProd (.node [.node [], .node []]) (.node [.node [], .node []]) = 729 := by native_decide

end ShuffleCorrelationHooks
