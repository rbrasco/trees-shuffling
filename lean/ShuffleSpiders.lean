/-!
# Spiders against `L_2`: the diagonal chains of `P_l` (Lean 4 core, no Mathlib)

Companion to `wip/round20/n5/n5.tex` (`n5:diag`, `n5:cajas`) and `scripts/shuffle_spiders.py`.
`P l = {(u,v) : v ≤ u ≤ l}` (the ideals of `[2] × L_l`, i.e. the layer `2` of a leg of length `l`),
with rank `u + v`; `(u,v)` is *marked* if `v ≥ 1`.  The diagonal chain of `(u,v)` has index
`t = (u-v)/2` and the element sits at position `p = u + v - 2t`.

* `rank_eq`, `pos_le`: rank `= 2t + p` and `p ≤ 2l - 4t`, so the chain `t` runs from rank `2t` to
  rank `2l - 2t` (symmetric about `l`);
* `nxt_t`, `nxt_p`, `nxt_cover`, `nxt_mem`: the successor stays in the chain, one position up,
  covers, and stays in `P l` below the end of the chain;
* `tp_inj`: `(t, p)` determines the element, so the chains partition `P l`;
* `unmarked_iff`, `start`: the unmarked elements of a chain are its positions `0` and `1`, and
  position `0` is `(2t, 0)`;
* `copy_tp`: the copy `h ↦ (h, 0)` of the layer `1` lands at `t = h/2`, `p = h % 2`;
* `box_centre`: all boxes are centred at `K = |λ| + 2` (`Σ_j (2 t_j + (l_j - 2 t_j)) = Σ_j l_j`).
-/

namespace Spiders

/-- `(u,v) ∈ P l`. -/
def inP (l : Nat) (x : Nat × Nat) : Prop := x.2 ≤ x.1 ∧ x.1 ≤ l

/-- index of the diagonal chain. -/
def dt (x : Nat × Nat) : Nat := (x.1 - x.2) / 2

/-- position in the chain. -/
def dp (x : Nat × Nat) : Nat := x.1 + x.2 - 2 * dt x

/-- successor along the diagonal chain. -/
def nxt (x : Nat × Nat) : Nat × Nat :=
  if (x.1 - x.2) % 2 = 0 then (x.1 + 1, x.2) else (x.1, x.2 + 1)

theorem rank_eq (x : Nat × Nat) (h : x.2 ≤ x.1) : x.1 + x.2 = 2 * dt x + dp x := by
  unfold dp dt; omega

theorem pos_le (l : Nat) (x : Nat × Nat) (h : inP l x) : dp x ≤ 2 * l - 4 * dt x := by
  unfold inP at h; unfold dp dt; omega

theorem nxt_t (x : Nat × Nat) (h : x.2 ≤ x.1) : dt (nxt x) = dt x := by
  unfold nxt dt; split <;> simp <;> omega

theorem nxt_p (x : Nat × Nat) (h : x.2 ≤ x.1) : dp (nxt x) = dp x + 1 := by
  unfold dp; rw [nxt_t x h]; unfold nxt dt; split <;> simp <;> omega

theorem nxt_cover (x : Nat × Nat) :
    (nxt x).1 + (nxt x).2 = x.1 + x.2 + 1 ∧ x.1 ≤ (nxt x).1 ∧ x.2 ≤ (nxt x).2 := by
  unfold nxt; split <;> simp <;> omega

theorem nxt_mem (l : Nat) (x : Nat × Nat) (h : inP l x) (hp : dp x < 2 * l - 4 * dt x) :
    inP l (nxt x) := by
  unfold inP at *; unfold dp dt at hp; unfold nxt; split <;> simp <;> omega

theorem tp_inj (x y : Nat × Nat) (hx : x.2 ≤ x.1) (hy : y.2 ≤ y.1)
    (h1 : dt x = dt y) (h2 : dp x = dp y) : x = y := by
  unfold dp dt at *
  have : x.1 = y.1 ∧ x.2 = y.2 := by omega
  exact Prod.ext this.1 this.2

theorem unmarked_iff (x : Nat × Nat) (h : x.2 ≤ x.1) : x.2 = 0 ↔ dp x ≤ 1 := by
  unfold dp dt; omega

theorem start (x : Nat × Nat) (h : x.2 ≤ x.1) (h0 : dp x = 0) : x = (2 * dt x, 0) := by
  unfold dp dt at *
  have : x.1 = 2 * ((x.1 - x.2) / 2) ∧ x.2 = 0 := by omega
  exact Prod.ext this.1 this.2

theorem copy_tp (h : Nat) : dt (h, 0) = h / 2 ∧ dp (h, 0) = h % 2 := by
  unfold dp dt; simp; omega

/-- the boxes are centred at `|λ| + 2`: `2 + Σ 2 t_j + Σ (l_j - 2 t_j) = 2 + Σ l_j` when
`2 t_j ≤ l_j` (a list of pairs `(l_j, t_j)`). -/
theorem box_centre : ∀ (L : List (Nat × Nat)), (∀ q ∈ L, 2 * q.2 ≤ q.1) →
    (L.map (fun q => 2 * q.2)).sum + (L.map (fun q => q.1 - 2 * q.2)).sum = (L.map Prod.fst).sum
  | [], _ => rfl
  | q :: L, h => by
    have hq := h q (List.mem_cons_self ..)
    have ih := box_centre L (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons, List.sum_cons]; omega

example : (List.range 41).all (fun l =>
    ((List.range (l + 1)).flatMap fun u => (List.range (u + 1)).map fun v => (u, v)).all fun x =>
      decide (dp x ≤ 2 * l - 4 * dt x) && (dp x == 2 * l - 4 * dt x || decide ((nxt x).1 ≤ l))) := by
  native_decide

end Spiders
