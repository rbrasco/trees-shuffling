import ShuffleSperner

/-!
# `(L₂, St_a)` is Sperner for every `a` (Lean 4 core, no Mathlib)

Companion to `latex/extensiones/extensiones_IV_sperner.tex`, §`sec:estrellas`: the general case of
`teo:L2estrella` (`ShuffleStars.lean` only certifies `a = 3, 4, 5` by `decide`).
Imports `ShuffleSperner.lean` (trees, vertices as root paths, `Admissible`, `Incomp`, `L2`,
`length_le_of_nodup_subset`, the chain checker `chainsOK`/`antichain_bound_of_chains`) and,
through it, `St` from `Shuffle/Count.lean`. Everything is in namespace `StarsGen`.

Orientation (as in `ShuffleSperner.lean`): an admissible `A ⊆ V(L₂) × V(St_a)` is down-closed
in `L₂` and up-closed in `St_a`, the complement of an ideal of `P_{L₂,St_a}`; antichains are
the same and levels are reversed, so the Sperner property and the width are unaffected.

Proved (all `a`, no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`decide` only on fixed finite data, no `native_decide`):
* `SCD`: a symmetric chain decomposition of a set of vectors, encoded by successor,
  predecessor and the rank `b` of the bottom of each chain. `SCD.prod` is `lema:scdproducto`
  (the hooks `Γ_t` of each rectangle `C × D`, `gstep`/`gback`/`gb`); `cubeSCD r a` is the
  resulting decomposition of `[0,r]^a` (de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk).
* `scd_singular`: `lema:scdsingular` (the paper's chains of `[0,2]^2`, `[0,2]^3`, checked by
  `decide`, and products), in the form `D.b (1,…,1) = a`.
* `trinomial`: `lema:trinomial` (induction on `a`, as in the paper).
* `antichain_le_of_matchings`: the criterion `[StaAC, Prop. 4.4]` used in the paper, for any
  ranked set: injective order-matchings toward a level `j` ⇒ every antichain has at most
  `|N_j|` elements (orbits as chains; no Dilworth/LYM needed).
* Coordinates, `m = 2` (`lema:coordestrellas` (i)): `MemM a` is `M_{2,a}`; `coord_L2_St`:
  `A ↦ F a A` maps the admissible sets of `(L₂, St_a)` onto `M_{2,a}` with
  `F A ≤ F B ↔ B ⊆ A` (the isomorphism `J(P_{L₂,St_a}) ≅ M_{2,a}` after complementing).
* Proof of `teo:L2estrella` in coordinates: `matchUp_M`, `matchDown_M` (the matchings `μ_k`
  of the paper, including the special case `a = 2`, `i = 1`), `sperner_M` (every antichain of
  `M_{2,a}` has `≤ T_a` elements), `unimodal_M` (rank-unimodal, level `a + 2` of size `T_a`).
* **`sperner_L2_St`** (`a ≥ 2`): `T_a` pairwise incomparable admissible sets of size `a`
  (one level), and no family of pairwise incomparable admissible sets has more than `T_a`;
  `sperner_St1_St` the same for `(St₁, St_a)` (`St₁ = L₂`); `sperner_L2_St1`: `a = 1`,
  `(L₂, L₂)`, width `2` (finite certificate, `decide +kernel`).
* `T a = trin a a`, `trin a d = [q^d](1+q+q²)^a` (recursion), `card_level_cube`:
  `|[0,2]^a_d| = trin a d`; the values `3, 7, 19, 51, 141, 393, 1107` (`a = 2..8`) by `decide`.

Paper-only: the dual pairs `(St_a, L₂)`, `(St_a, St₁)` (Corollary `cor:inversion`, not
formalised for admissible sets); the closed form `T_a = Σ_j C(a,2j) C(2j,j)` (only values
checked); rank-unimodality is stated for the levels of `M_{2,a}` (`unimodal_M`), which match
those of the lattice through `coord_L2_St`, but is not restated as a count of admissible sets
of each size; `lema:coordestrellas` for `m ≥ 3` and part (ii) (two stars).
-/

namespace StarsGen

/-! ## Vectors of naturals, componentwise order, covers -/

/-- Sum of the entries (the rank `|x|`). -/
def vsum : List Nat → Nat
  | [] => 0
  | v :: x => v + vsum x

/-- Componentwise `≤` of vectors of the same length (Boolean version). -/
def vleb : List Nat → List Nat → Bool
  | [], [] => true
  | u :: x, v :: y => decide (u ≤ v) && vleb x y
  | _, _ => false

/-- Componentwise `≤` of vectors of the same length. -/
def vle (x y : List Nat) : Prop := vleb x y = true

instance (x y : List Nat) : Decidable (vle x y) := inferInstanceAs (Decidable (vleb x y = true))

/-- `y` covers `x` in the componentwise order on `ℕ^a`. -/
def Cov (x y : List Nat) : Prop := vle x y ∧ vsum y = vsum x + 1

/-- The cube `[0,r]^a = {0,…,r}^a`. -/
def inCube (r a : Nat) (x : List Nat) : Prop := x.length = a ∧ ∀ v ∈ x, v ≤ r

theorem vsum_append : ∀ x y : List Nat, vsum (x ++ y) = vsum x + vsum y
  | [], _ => by simp [vsum]
  | v :: x, y => by simp only [List.cons_append, vsum, vsum_append x y]; omega

theorem vle_nil : vle [] [] := rfl

theorem vle_cons {u v : Nat} {x y : List Nat} : vle (u :: x) (v :: y) ↔ u ≤ v ∧ vle x y := by
  simp [vle, vleb]

theorem not_vle_nil_cons {v : Nat} {y : List Nat} : ¬ vle [] (v :: y) := by simp [vle, vleb]

theorem not_vle_cons_nil {v : Nat} {y : List Nat} : ¬ vle (v :: y) [] := by simp [vle, vleb]

theorem vle_refl : ∀ x : List Nat, vle x x
  | [] => rfl
  | u :: x => vle_cons.2 ⟨Nat.le_refl u, vle_refl x⟩

theorem vle_length : ∀ {x y : List Nat}, vle x y → x.length = y.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h not_vle_nil_cons
  | _ :: _, [], h => absurd h not_vle_cons_nil
  | _ :: _, _ :: _, h => by
    rw [List.length_cons, List.length_cons, vle_length (vle_cons.1 h).2]

theorem vle_trans : ∀ {x y z : List Nat}, vle x y → vle y z → vle x z
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => absurd h not_vle_nil_cons
  | _ :: _, [], _, h, _ => absurd h not_vle_cons_nil
  | _, [], _ :: _, _, h => absurd h not_vle_nil_cons
  | _, _ :: _, [], _, h => absurd h not_vle_cons_nil
  | _ :: _, _ :: _, _ :: _, h1, h2 => by
    rw [vle_cons] at *
    exact ⟨Nat.le_trans h1.1 h2.1, vle_trans h1.2 h2.2⟩

theorem vle_antisymm : ∀ {x y : List Nat}, vle x y → vle y x → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h not_vle_nil_cons
  | _ :: _, [], h, _ => absurd h not_vle_cons_nil
  | _ :: _, _ :: _, h1, h2 => by
    rw [vle_cons] at *
    rw [Nat.le_antisymm h1.1 h2.1, vle_antisymm h1.2 h2.2]

theorem vsum_le_of_vle : ∀ {x y : List Nat}, vle x y → vsum x ≤ vsum y
  | [], [], _ => Nat.le_refl _
  | [], _ :: _, h => absurd h not_vle_nil_cons
  | _ :: _, [], h => absurd h not_vle_cons_nil
  | _ :: _, _ :: _, h => by
    rw [vle_cons] at h
    have := vsum_le_of_vle h.2
    simp only [vsum]; omega

/-- Componentwise `≤` with equal sums is equality. -/
theorem eq_of_vle_of_vsum {x y : List Nat} (h : vle x y) (hs : vsum y ≤ vsum x) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons _ _ => exact absurd h not_vle_nil_cons
  | cons u x ih => cases y with
    | nil => exact absurd h not_vle_cons_nil
    | cons v y =>
      rw [vle_cons] at h
      have := vsum_le_of_vle h.2
      simp only [vsum] at hs
      have huv : u = v := by omega
      subst huv
      rw [ih h.2 (by omega)]

theorem vle_append : ∀ {x x' y y' : List Nat}, x.length = x'.length →
    (vle (x ++ y) (x' ++ y') ↔ vle x x' ∧ vle y y')
  | [], [], _, _, _ => by simp [vle_nil]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | u :: x, v :: x', y, y', h => by
    simp only [List.cons_append, vle_cons, List.length_cons] at *
    rw [vle_append (by omega)]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem cov_cons {c : Nat} {x y : List Nat} : Cov (c :: x) (c :: y) ↔ Cov x y := by
  simp only [Cov, vle_cons, vsum, Nat.le_refl, true_and]
  constructor <;> intro h <;> exact ⟨h.1, by omega⟩

theorem cov_append_left {x y y' : List Nat} (h : Cov y y') : Cov (x ++ y) (x ++ y') :=
  ⟨(vle_append rfl).2 ⟨vle_refl x, h.1⟩, by rw [vsum_append, vsum_append, h.2]; omega⟩

theorem cov_append_right {x x' y : List Nat} (h : Cov x x') : Cov (x ++ y) (x' ++ y) :=
  ⟨(vle_append (vle_length h.1)).2 ⟨h.1, vle_refl y⟩,
    by rw [vsum_append, vsum_append, h.2]; omega⟩

theorem inCube_append {r a a' : Nat} {x y : List Nat} (hx : inCube r a x) (hy : inCube r a' y) :
    inCube r (a + a') (x ++ y) := by
  refine ⟨by rw [List.length_append, hx.1, hy.1], ?_⟩
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · exact hx.2 v h
  · exact hy.2 v h

theorem inCube_take_drop {r a a' : Nat} {z : List Nat} (hz : inCube r (a + a') z) :
    inCube r a (z.take a) ∧ inCube r a' (z.drop a) := by
  refine ⟨⟨by rw [List.length_take, hz.1]; omega, fun v hv => hz.2 v (List.mem_of_mem_take hv)⟩,
    ⟨by rw [List.length_drop, hz.1]; omega, fun v hv => hz.2 v (List.mem_of_mem_drop hv)⟩⟩

theorem inCube_mono {r r' a : Nat} {x : List Nat} (h : r ≤ r') (hx : inCube r a x) :
    inCube r' a x := ⟨hx.1, fun v hv => Nat.le_trans (hx.2 v hv) h⟩

theorem inCube_cons {r a c : Nat} {x : List Nat} : inCube r (a + 1) (c :: x) ↔ c ≤ r ∧ inCube r a x := by
  simp only [inCube, List.length_cons, List.mem_cons, forall_eq_or_imp]
  constructor
  · intro h; exact ⟨h.2.1, by omega, h.2.2⟩
  · intro h; exact ⟨by omega, h.1, h.2.2⟩

theorem vsum_le_length_mul {r : Nat} : ∀ {x : List Nat}, (∀ v ∈ x, v ≤ r) → vsum x ≤ r * x.length
  | [], _ => by simp [vsum]
  | v :: x, h => by
    have h1 := h v (List.mem_cons_self ..)
    have h2 := vsum_le_length_mul (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [vsum, List.length_cons, Nat.mul_succ]; omega

/-! ## Symmetric chain decompositions, as successor/predecessor maps

A symmetric chain decomposition of a set `X` of vectors of total rank `n` (rank = `vsum`) is
encoded by the successor `s x` and the predecessor `p x` of `x` in its chain and by the rank
`b x` of the minimum of its chain (so the chain of `x` runs from rank `b x` to rank `n - b x`).
-/

structure SCD (X : List Nat → Prop) (n : Nat) where
  s : List Nat → Option (List Nat)
  p : List Nat → Option (List Nat)
  b : List Nat → Nat
  b_le : ∀ x, X x → b x ≤ vsum x
  le_n : ∀ x, X x → vsum x + b x ≤ n
  s_some : ∀ x y, X x → s x = some y → X y ∧ Cov x y ∧ p y = some x ∧ b y = b x
  p_some : ∀ x y, X y → p y = some x → X x ∧ Cov x y ∧ s x = some y
  s_def : ∀ x, X x → vsum x + b x < n → ∃ y, s x = some y
  p_def : ∀ x, X x → b x < vsum x → ∃ y, p x = some y
  p_none : ∀ x, X x → b x = vsum x → p x = none

/-- Transport along an equivalence of predicates and an equality of ranks. -/
def SCD.congr {X X' : List Nat → Prop} {n n' : Nat} (hX : ∀ x, X x ↔ X' x) (hn : n = n')
    (D : SCD X n) : SCD X' n' where
  s := D.s
  p := D.p
  b := D.b
  b_le x h := D.b_le x ((hX x).2 h)
  le_n x h := hn ▸ D.le_n x ((hX x).2 h)
  s_some x y h e := by
    have := D.s_some x y ((hX x).2 h) e
    exact ⟨(hX y).1 this.1, this.2⟩
  p_some x y h e := by
    have := D.p_some x y ((hX y).2 h) e
    exact ⟨(hX x).1 this.1, this.2⟩
  s_def x h e := D.s_def x ((hX x).2 h) (hn ▸ e)
  p_def x h e := D.p_def x ((hX x).2 h) e
  p_none x h e := D.p_none x ((hX x).2 h) e

/-- Successor in the chain gives an up-matching below the middle. -/
theorem SCD.up {X : List Nat → Prop} {n : Nat} (D : SCD X n) {x : List Nat} (hx : X x)
    (h : 2 * vsum x < n) : ∃ y, D.s x = some y ∧ X y ∧ Cov x y := by
  have := D.b_le x hx
  obtain ⟨y, hy⟩ := D.s_def x hx (by omega)
  exact ⟨y, hy, (D.s_some x y hx hy).1, (D.s_some x y hx hy).2.1⟩

/-- Predecessor in the chain gives a down-matching above the middle. -/
theorem SCD.down {X : List Nat → Prop} {n : Nat} (D : SCD X n) {y : List Nat} (hy : X y)
    (h : n < 2 * vsum y) : ∃ x, D.p y = some x ∧ X x ∧ Cov x y := by
  have := D.le_n y hy
  obtain ⟨x, hx⟩ := D.p_def y hy (by omega)
  exact ⟨x, hx, (D.p_some x y hy hx).1, (D.p_some x y hy hx).2.1⟩

theorem SCD.s_inj {X : List Nat → Prop} {n : Nat} (D : SCD X n) {x x' y : List Nat}
    (hx : X x) (hx' : X x') (h : D.s x = some y) (h' : D.s x' = some y) : x = x' := by
  have e1 := (D.s_some x y hx h).2.2.1
  have e2 := (D.s_some x' y hx' h').2.2.1
  rw [e1] at e2; exact Option.some.inj e2

theorem SCD.p_inj {X : List Nat → Prop} {n : Nat} (D : SCD X n) {x y y' : List Nat}
    (hy : X y) (hy' : X y') (h : D.p y = some x) (h' : D.p y' = some x) : y = y' := by
  have e1 := (D.p_some x y hy h).2.2
  have e2 := (D.p_some x y' hy' h').2.2
  rw [e1] at e2; exact Option.some.inj e2

/-! ## The rectangle `[0,l] × [0,m]` (proof of `lema:scdproducto`)

Positions `(i, j)` in the product of a chain `c_0 < … < c_l` and a chain `d_0 < … < d_m`.
For `l ≤ m` the chains are the hooks `Γ_t = {(t, j) : j ≤ m - t} ∪ {(i, m - t) : t < i ≤ l}`
(the paper's), and symmetrically for `l > m`.  `gstep` says which coordinate the successor
moves (`true`: the first), `gback` the same for the predecessor, `gb` is `t`.
-/

def gstep (l m i j : Nat) : Option Bool :=
  if l ≤ m then (if i + j < m then some false else if i < l then some true else none)
  else (if i + j < l then some true else if j < m then some false else none)

def gback (l m i j : Nat) : Option Bool :=
  if l ≤ m then (if i + j ≤ m then (if 0 < j then some false else none) else some true)
  else (if i + j ≤ l then (if 0 < i then some true else none) else some false)

def gb (l m i j : Nat) : Nat := if l ≤ m then min i (m - j) else min j (l - i)

section grid
variable {l m i j : Nat}

theorem g1 (hi : i ≤ l) (h : gstep l m i j = some true) :
    i < l ∧ gback l m (i + 1) j = some true ∧ gb l m (i + 1) j = gb l m i j := by
  unfold gstep at h; unfold gback gb
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat (first | split at h | split)
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

theorem g2 (hj : j ≤ m) (h : gstep l m i j = some false) :
    j < m ∧ gback l m i (j + 1) = some false ∧ gb l m i (j + 1) = gb l m i j := by
  unfold gstep at h; unfold gback gb
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat (first | split at h | split)
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

theorem g3 (hi : i ≤ l) (hj : j ≤ m) (h : gback l m i j = some true) :
    0 < i ∧ gstep l m (i - 1) j = some true ∧ gb l m (i - 1) j = gb l m i j := by
  unfold gback at h; unfold gstep gb
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat (first | split at h | split)
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

theorem g4 (hi : i ≤ l) (hj : j ≤ m) (h : gback l m i j = some false) :
    0 < j ∧ gstep l m i (j - 1) = some false ∧ gb l m i (j - 1) = gb l m i j := by
  unfold gback at h; unfold gstep gb
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat (first | split at h | split)
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

theorem g5 (hi : i ≤ l) (hj : j ≤ m) : gb l m i j ≤ i + j ∧ i + j + gb l m i j ≤ l + m := by
  unfold gb; by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] <;> omega

theorem g6 (hi : i ≤ l) (hj : j ≤ m) (h : i + j + gb l m i j < l + m) :
    gstep l m i j ≠ none := by
  unfold gb at h; unfold gstep
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat split
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

theorem g7 (h : gb l m i j < i + j) : gback l m i j ≠ none := by
  unfold gb at h; unfold gback
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat split
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

theorem g8 (hi : i ≤ l) (hj : j ≤ m) (h : gb l m i j = i + j) : gback l m i j = none := by
  unfold gb at h; unfold gback
  by_cases hlm : l ≤ m <;> simp only [hlm, ite_true, ite_false] at h ⊢ <;>
    repeat split
  all_goals (try simp_all)
  all_goals (repeat split)
  all_goals (try simp_all)
  all_goals (repeat (apply And.intro))
  all_goals omega

end grid

/-! ## Products (`lema:scdproducto`) -/

section prod
variable {X Y : List Nat → Prop} {nP nQ : Nat}

/-- Length `l = n - 2 b` of the chain of `x`. -/
def SCD.L {n : Nat} (D : SCD X n) (x : List Nat) : Nat := n - 2 * D.b x
/-- Position `i = |x| - b` of `x` in its chain. -/
def SCD.I {n : Nat} (D : SCD X n) (x : List Nat) : Nat := vsum x - D.b x

theorem SCD.I_le_L {n : Nat} (D : SCD X n) {x : List Nat} (hx : X x) : D.I x ≤ D.L x := by
  have := D.b_le x hx; have := D.le_n x hx; unfold SCD.I SCD.L; omega

theorem SCD.I_eq {n : Nat} (D : SCD X n) {x : List Nat} (hx : X x) : D.I x + D.b x = vsum x := by
  have := D.b_le x hx; unfold SCD.I; omega

theorem SCD.L_eq {n : Nat} (D : SCD X n) {x : List Nat} (hx : X x) : D.L x + 2 * D.b x = n := by
  have := D.b_le x hx; have := D.le_n x hx; unfold SCD.L; omega

variable (P : SCD X nP) (Q : SCD Y nQ)

def pS (x y : List Nat) : Option (List Nat) :=
  match gstep (P.L x) (Q.L y) (P.I x) (Q.I y) with
  | some true => (P.s x).map (· ++ y)
  | some false => (Q.s y).map (x ++ ·)
  | none => none

def pP (x y : List Nat) : Option (List Nat) :=
  match gback (P.L x) (Q.L y) (P.I x) (Q.I y) with
  | some true => (P.p x).map (· ++ y)
  | some false => (Q.p y).map (x ++ ·)
  | none => none

def pB (x y : List Nat) : Nat := P.b x + Q.b y + gb (P.L x) (Q.L y) (P.I x) (Q.I y)

variable {P Q}

theorem pS_some {x y z : List Nat} (hx : X x) (hy : Y y) (h : pS P Q x y = some z) :
    ∃ x' y', z = x' ++ y' ∧ X x' ∧ Y y' ∧ Cov (x ++ y) (x' ++ y') ∧
      pP P Q x' y' = some (x ++ y) ∧ pB P Q x' y' = pB P Q x y := by
  unfold pS at h
  cases hg : gstep (P.L x) (Q.L y) (P.I x) (Q.I y) with
  | none => simp [hg] at h
  | some c => cases c with
    | true =>
      simp only [hg, Option.map_eq_some_iff] at h
      obtain ⟨x', hx', rfl⟩ := h
      obtain ⟨hX', hcov, hp, hb⟩ := P.s_some x x' hx hx'
      obtain ⟨_, hback, hgb⟩ := g1 (P.I_le_L hx) hg
      have := P.b_le x hx
      have hL : P.L x' = P.L x := by simp [SCD.L, hb]
      have hI : P.I x' = P.I x + 1 := by simp only [SCD.I]; rw [hb, hcov.2]; omega
      refine ⟨x', y, rfl, hX', hy, cov_append_right hcov, ?_, ?_⟩
      · unfold pP; rw [hL, hI, hback]; simp [hp]
      · unfold pB; rw [hL, hI, hgb, hb]
    | false =>
      simp only [hg, Option.map_eq_some_iff] at h
      obtain ⟨y', hy', rfl⟩ := h
      obtain ⟨hY', hcov, hp, hb⟩ := Q.s_some y y' hy hy'
      obtain ⟨_, hback, hgb⟩ := g2 (Q.I_le_L hy) hg
      have := Q.b_le y hy
      have hL : Q.L y' = Q.L y := by simp [SCD.L, hb]
      have hI : Q.I y' = Q.I y + 1 := by simp only [SCD.I]; rw [hb, hcov.2]; omega
      refine ⟨x, y', rfl, hx, hY', cov_append_left hcov, ?_, ?_⟩
      · unfold pP; rw [hL, hI, hback]; simp [hp]
      · unfold pB; rw [hL, hI, hgb, hb]

theorem pP_some {x y z : List Nat} (hx : X x) (hy : Y y) (h : pP P Q x y = some z) :
    ∃ x' y', z = x' ++ y' ∧ X x' ∧ Y y' ∧ Cov (x' ++ y') (x ++ y) ∧
      pS P Q x' y' = some (x ++ y) := by
  unfold pP at h
  cases hg : gback (P.L x) (Q.L y) (P.I x) (Q.I y) with
  | none => simp [hg] at h
  | some c => cases c with
    | true =>
      simp only [hg, Option.map_eq_some_iff] at h
      obtain ⟨x', hx', rfl⟩ := h
      obtain ⟨hX', hcov, hs⟩ := P.p_some x' x hx hx'
      have hb := (P.s_some x' x hX' hs).2.2.2
      obtain ⟨_, hstep, _⟩ := g3 (P.I_le_L hx) (Q.I_le_L hy) hg
      have := P.b_le x hx
      have hL : P.L x' = P.L x := by simp [SCD.L, hb]
      have hI : P.I x' = P.I x - 1 := by simp only [SCD.I]; rw [← hb, hcov.2]; omega
      refine ⟨x', y, rfl, hX', hy, cov_append_right hcov, ?_⟩
      unfold pS; rw [hL, hI, hstep]; simp [hs]
    | false =>
      simp only [hg, Option.map_eq_some_iff] at h
      obtain ⟨y', hy', rfl⟩ := h
      obtain ⟨hY', hcov, hs⟩ := Q.p_some y' y hy hy'
      have hb := (Q.s_some y' y hY' hs).2.2.2
      obtain ⟨_, hstep, _⟩ := g4 (P.I_le_L hx) (Q.I_le_L hy) hg
      have := Q.b_le y hy
      have hL : Q.L y' = Q.L y := by simp [SCD.L, hb]
      have hI : Q.I y' = Q.I y - 1 := by simp only [SCD.I]; rw [← hb, hcov.2]; omega
      refine ⟨x, y', rfl, hx, hY', cov_append_left hcov, ?_⟩
      unfold pS; rw [hL, hI, hstep]; simp [hs]

theorem pB_bounds {x y : List Nat} (hx : X x) (hy : Y y) :
    pB P Q x y ≤ vsum (x ++ y) ∧ vsum (x ++ y) + pB P Q x y ≤ nP + nQ := by
  have h5 := g5 (P.I_le_L hx) (Q.I_le_L hy)
  have := P.I_eq hx; have := P.L_eq hx; have := Q.I_eq hy; have := Q.L_eq hy
  unfold pB; rw [vsum_append]; omega

theorem pS_def {x y : List Nat} (hx : X x) (hy : Y y) (h : vsum (x ++ y) + pB P Q x y < nP + nQ) :
    ∃ z, pS P Q x y = some z := by
  have := P.I_eq hx; have := P.L_eq hx; have := Q.I_eq hy; have := Q.L_eq hy
  have h6 := g6 (P.I_le_L hx) (Q.I_le_L hy) (by unfold pB at h; rw [vsum_append] at h; omega)
  unfold pS
  cases hg : gstep (P.L x) (Q.L y) (P.I x) (Q.I y) with
  | none => exact absurd hg h6
  | some c => cases c with
    | true =>
      have := (g1 (P.I_le_L hx) hg).1
      obtain ⟨x', hx'⟩ := P.s_def x hx (by omega)
      exact ⟨x' ++ y, by simp [hx']⟩
    | false =>
      have := (g2 (Q.I_le_L hy) hg).1
      obtain ⟨y', hy'⟩ := Q.s_def y hy (by omega)
      exact ⟨x ++ y', by simp [hy']⟩

theorem pP_def {x y : List Nat} (hx : X x) (hy : Y y) (h : pB P Q x y < vsum (x ++ y)) :
    ∃ z, pP P Q x y = some z := by
  have := P.I_eq hx; have := Q.I_eq hy
  have h7 : gback (P.L x) (Q.L y) (P.I x) (Q.I y) ≠ none := g7 (by unfold pB at h; rw [vsum_append] at h; omega)
  unfold pP
  cases hg : gback (P.L x) (Q.L y) (P.I x) (Q.I y) with
  | none => exact absurd hg h7
  | some c => cases c with
    | true =>
      have := (g3 (P.I_le_L hx) (Q.I_le_L hy) hg).1
      obtain ⟨x', hx'⟩ := P.p_def x hx (by omega)
      exact ⟨x' ++ y, by simp [hx']⟩
    | false =>
      have := (g4 (P.I_le_L hx) (Q.I_le_L hy) hg).1
      obtain ⟨y', hy'⟩ := Q.p_def y hy (by omega)
      exact ⟨x ++ y', by simp [hy']⟩

theorem pP_none {x y : List Nat} (hx : X x) (hy : Y y) (h : pB P Q x y = vsum (x ++ y)) :
    pP P Q x y = none := by
  have := P.I_eq hx; have := Q.I_eq hy
  have h8 := g8 (P.I_le_L hx) (Q.I_le_L hy) (by unfold pB at h; rw [vsum_append] at h; omega)
  unfold pP; rw [h8]

variable (P Q)

/-- **`lema:scdproducto`.** The product of two symmetric chain decompositions (vectors
`x ++ y`, `x` of length `a`), chain by chain through the rectangles `C × D`. -/
def SCD.prod (a : Nat) (ha : ∀ x, X x → x.length = a) :
    SCD (fun z => X (z.take a) ∧ Y (z.drop a)) (nP + nQ) where
  s z := pS P Q (z.take a) (z.drop a)
  p z := pP P Q (z.take a) (z.drop a)
  b z := pB P Q (z.take a) (z.drop a)
  b_le z hz := by
    have := (pB_bounds (P := P) (Q := Q) hz.1 hz.2).1; rwa [List.take_append_drop] at this
  le_n z hz := by
    have := (pB_bounds (P := P) (Q := Q) hz.1 hz.2).2; rwa [List.take_append_drop] at this
  s_some z w hz h := by
    obtain ⟨x', y', rfl, hx', hy', hc, hp, hb⟩ := pS_some hz.1 hz.2 h
    have hl := ha x' hx'
    rw [List.take_append_drop] at hc hp
    simp only [List.take_left' hl, List.drop_left' hl]
    exact ⟨⟨hx', hy'⟩, hc, hp, hb⟩
  p_some w z hz h := by
    obtain ⟨x', y', rfl, hx', hy', hc, hs⟩ := pP_some hz.1 hz.2 h
    have hl := ha x' hx'
    rw [List.take_append_drop] at hc hs
    simp only [List.take_left' hl, List.drop_left' hl]
    exact ⟨⟨hx', hy'⟩, hc, hs⟩
  s_def z hz h := pS_def hz.1 hz.2 (by rwa [List.take_append_drop])
  p_def z hz h := by
    exact pP_def hz.1 hz.2 (by rwa [List.take_append_drop])
  p_none z hz h := pP_none hz.1 hz.2 (by rwa [List.take_append_drop])

end prod

/-! ## Cubes `[0,r]^a` -/

theorem inCube_one {r : Nat} : ∀ {x : List Nat}, inCube r 1 x → ∃ c, x = [c] ∧ c ≤ r
  | [c], h => ⟨c, rfl, h.2 c (List.mem_cons_self ..)⟩
  | [], h => by simp [inCube] at h
  | _ :: _ :: _, h => by simp [inCube] at h

theorem inCube_zero {r : Nat} {x : List Nat} (h : inCube r 0 x) : x = [] :=
  List.eq_nil_of_length_eq_zero h.1

/-- The empty cube `[0,r]^0 = {()}`. -/
def nilSCD (r : Nat) : SCD (inCube r 0) 0 where
  s _ := none
  p _ := none
  b _ := 0
  b_le _ _ := Nat.zero_le _
  le_n x hx := by rw [inCube_zero hx]; exact Nat.le_refl _
  s_some _ _ _ h := by simp at h
  p_some _ _ _ h := by simp at h
  s_def _ _ h := by omega
  p_def x hx h := by rw [inCube_zero hx] at h; simp [vsum] at h
  p_none _ _ _ := rfl

/-- The chain `[0,r]` (vectors of length one). -/
def chainSCD (r : Nat) : SCD (inCube r 1) r where
  s x := match x with
    | [c] => if c < r then some [c + 1] else none
    | _ => none
  p x := match x with
    | [c] => if 0 < c then some [c - 1] else none
    | _ => none
  b _ := 0
  b_le _ _ := Nat.zero_le _
  le_n x hx := by obtain ⟨c, rfl, hc⟩ := inCube_one hx; simp [vsum]; omega
  s_some x y hx h := by
    obtain ⟨c, rfl, hc⟩ := inCube_one hx
    by_cases hcr : c < r <;> simp only [hcr, ite_true, ite_false, Option.some.injEq,
      reduceCtorEq] at h
    subst h
    refine ⟨⟨rfl, by simp; omega⟩, ⟨by simp [vle, vleb], by simp [vsum]⟩, by simp, rfl⟩
  p_some x y hy h := by
    obtain ⟨c, rfl, hc⟩ := inCube_one hy
    by_cases hc0 : 0 < c <;> simp only [hc0, ite_true, ite_false, Option.some.injEq,
      reduceCtorEq] at h
    subst h
    refine ⟨⟨rfl, by simp; omega⟩, ⟨by simp [vle, vleb], by simp [vsum]; omega⟩, ?_⟩
    simp only [show c - 1 < r by omega, ite_true]
    congr; omega
  s_def x hx h := by
    obtain ⟨c, rfl, hc⟩ := inCube_one hx
    simp only [vsum] at h
    exact ⟨[c + 1], by simp only [show c < r by omega, ite_true]⟩
  p_def x hx h := by
    obtain ⟨c, rfl, hc⟩ := inCube_one hx
    simp only [vsum] at h
    exact ⟨[c - 1], by simp only [show 0 < c by omega, ite_true]⟩
  p_none x hx h := by
    obtain ⟨c, rfl, hc⟩ := inCube_one hx
    simp only [vsum] at h
    simp only [show ¬ 0 < c by omega, ite_false]

theorem inCube_succ_iff {r a : Nat} (z : List Nat) :
    (inCube r a (z.take a) ∧ inCube r 1 (z.drop a)) ↔ inCube r (a + 1) z := by
  constructor
  · intro h; rw [← List.take_append_drop a z]; exact inCube_append h.1 h.2
  · intro h; exact inCube_take_drop h

/-- **`lema:scdproducto`, chains.** A symmetric chain decomposition of `[0,r]^a`
(de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk), as an iterated product of chains. -/
def cubeSCD (r : Nat) : (a : Nat) → SCD (inCube r a) (r * a)
  | 0 => nilSCD r
  | a + 1 => SCD.congr (inCube_succ_iff (r := r) (a := a)) (Nat.mul_succ r a).symm
      ((cubeSCD r a).prod (chainSCD r) a (fun _ h => h.1))

/-- All vectors of `[0,r]^a`. -/
def cubeList (r : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | a + 1 => (List.range (r + 1)).flatMap fun c => (cubeList r a).map (c :: ·)

theorem mem_cubeList {r : Nat} : ∀ {a : Nat} {x : List Nat}, x ∈ cubeList r a ↔ inCube r a x
  | 0, x => by
    simp only [cubeList, List.mem_singleton]
    exact ⟨fun h => by subst h; exact ⟨rfl, by simp⟩, inCube_zero⟩
  | a + 1, x => by
    simp only [cubeList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, y, hy, rfl⟩
      exact inCube_cons.2 ⟨by omega, mem_cubeList.1 hy⟩
    · intro h
      cases x with
      | nil => simp [inCube] at h
      | cons c y =>
        have := inCube_cons.1 h
        exact ⟨c, by omega, y, mem_cubeList.2 this.2, rfl⟩

/-! ### Explicit decompositions from a list of chains (`lema:scdsingular`, base cases) -/

/-- The element after `x` in a chain (listed from bottom to top). -/
def nextIn : List (List Nat) → List Nat → Option (List Nat)
  | u :: v :: rest, x => if u = x then some v else nextIn (v :: rest) x
  | _, _ => none

def chS (cs : List (List (List Nat))) (x : List Nat) : Option (List Nat) :=
  cs.findSome? fun c => nextIn c x

def chP (cs : List (List (List Nat))) (x : List Nat) : Option (List Nat) :=
  cs.findSome? fun c => nextIn c.reverse x

def chB (cs : List (List (List Nat))) (x : List Nat) : Nat :=
  match cs.find? fun c => c.contains x with
  | some c => vsum (c.headD [])
  | none => 0

/-- Boolean check of the axioms of `SCD` on the finite cube `[0,r]^a`. -/
def checkSCD (r a n : Nat) (s p : List Nat → Option (List Nat)) (b : List Nat → Nat) : Bool :=
  (cubeList r a).all fun x =>
    decide (b x ≤ vsum x) && decide (vsum x + b x ≤ n) &&
    (match s x with
     | some y => decide (y ∈ cubeList r a) && decide (vle x y) && decide (vsum y = vsum x + 1) &&
         decide (p y = some x) && decide (b y = b x)
     | none => decide (n ≤ vsum x + b x)) &&
    (match p x with
     | some w => decide (w ∈ cubeList r a) && decide (vle w x) && decide (vsum x = vsum w + 1) &&
         decide (s w = some x) && decide (b x < vsum x)
     | none => decide (vsum x ≤ b x))

theorem check_at {r a n : Nat} {s p : List Nat → Option (List Nat)} {b : List Nat → Nat}
    (h : checkSCD r a n s p b = true) {x : List Nat} (hx : inCube r a x) :
    b x ≤ vsum x ∧ vsum x + b x ≤ n ∧
    (∀ y, s x = some y → inCube r a y ∧ Cov x y ∧ p y = some x ∧ b y = b x) ∧
    (s x = none → n ≤ vsum x + b x) ∧
    (∀ w, p x = some w → inCube r a w ∧ Cov w x ∧ s w = some x ∧ b x < vsum x) ∧
    (p x = none → vsum x ≤ b x) := by
  have H := List.all_eq_true.1 h x (mem_cubeList.2 hx)
  cases hs : s x <;> cases hp : p x <;>
    simp only [hs, hp, Bool.and_eq_true, decide_eq_true_eq, mem_cubeList] at H <;>
    refine ⟨H.1.1.1, H.1.1.2, ?_, ?_, ?_, ?_⟩ <;> simp_all [Cov] <;> omega

def SCD.ofCheck (r a n : Nat) (s p : List Nat → Option (List Nat)) (b : List Nat → Nat)
    (h : checkSCD r a n s p b = true) : SCD (inCube r a) n where
  s := s
  p := p
  b := b
  b_le x hx := (check_at h hx).1
  le_n x hx := (check_at h hx).2.1
  s_some x y hx e := (check_at h hx).2.2.1 y e
  p_some x y hy e := by
    have := (check_at h hy).2.2.2.2.1 x e; exact ⟨this.1, this.2.1, this.2.2.1⟩
  s_def x hx e := by
    cases hs : s x with
    | none => have := (check_at h hx).2.2.2.1 hs; omega
    | some y => exact ⟨y, rfl⟩
  p_def x hx e := by
    cases hp : p x with
    | none => have := (check_at h hx).2.2.2.2.2 hp; omega
    | some y => exact ⟨y, rfl⟩
  p_none x hx e := by
    cases hp : p x with
    | none => rfl
    | some w => have := ((check_at h hx).2.2.2.2.1 w hp).2.2.2; omega

/-- The chains of `[0,2]^2` in the proof of `lema:scdsingular`. -/
def chains2 : List (List (List Nat)) :=
  [[[0,0],[1,0],[2,0],[2,1],[2,2]], [[0,1],[0,2],[1,2]], [[1,1]]]

/-- The chains of `[0,2]^3` in the proof of `lema:scdsingular`. -/
def chains3 : List (List (List Nat)) :=
  [[[0,0,0],[1,0,0],[2,0,0],[2,1,0],[2,2,0],[2,2,1],[2,2,2]],
   [[0,0,1],[1,0,1],[2,0,1],[2,1,1],[2,1,2]],
   [[0,1,0],[1,1,0],[1,2,0],[1,2,1],[1,2,2]],
   [[0,0,2],[1,0,2],[2,0,2]],
   [[0,1,1],[0,1,2],[1,1,2]],
   [[0,2,0],[0,2,1],[0,2,2]],
   [[1,1,1]]]

def sing2 : SCD (inCube 2 2) 4 :=
  SCD.ofCheck 2 2 4 (chS chains2) (chP chains2) (chB chains2) (by decide)

def sing3 : SCD (inCube 2 3) 6 :=
  SCD.ofCheck 2 3 6 (chS chains3) (chP chains3) (chB chains3) (by decide)

theorem vsum_replicate_one : ∀ k : Nat, vsum (List.replicate k 1) = k
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, vsum, vsum_replicate_one k]; omega

/-- **`lema:scdsingular`.** For `a ≥ 2`, `[0,2]^a` has a symmetric chain decomposition in
which `(1,…,1)` is a one-element chain (its chain starts at rank `a = 2a/2`). -/
theorem scd_singular : ∀ n : Nat,
    (∃ D : SCD (inCube 2 (n + 2)) (2 * (n + 2)), D.b (List.replicate (n + 2) 1) = n + 2) ∧
    (∃ D : SCD (inCube 2 (n + 3)) (2 * (n + 3)), D.b (List.replicate (n + 3) 1) = n + 3)
  | 0 => ⟨⟨sing2, by decide⟩, ⟨sing3, by decide⟩⟩
  | n + 1 => by
    refine ⟨(scd_singular n).2, ?_⟩
    obtain ⟨D, hD⟩ := (scd_singular n).1
    have hiff : ∀ z : List Nat, (inCube 2 (n + 2) (z.take (n + 2)) ∧ inCube 2 2 (z.drop (n + 2)))
        ↔ inCube 2 (n + 1 + 3) z := by
      intro z
      constructor
      · intro h; rw [← List.take_append_drop (n + 2) z]
        have := inCube_append h.1 h.2; rwa [show n + 2 + 2 = n + 1 + 3 by omega] at this
      · intro h; exact inCube_take_drop (a := n + 2) (a' := 2) (by rwa [show n + 2 + 2 = n + 1 + 3 by omega])
    refine ⟨SCD.congr hiff (by omega) (D.prod sing2 (n + 2) (fun _ h => h.1)), ?_⟩
    have hz : List.replicate (n + 1 + 3) 1 = List.replicate (n + 2) 1 ++ [1, 1] := by
      rw [show n + 1 + 3 = (n + 2) + 2 by omega, ← List.replicate_append_replicate]; rfl
    have hl : (List.replicate (n + 2) 1).length = n + 2 := List.length_replicate
    show pB D sing2 _ _ = _
    rw [hz, List.take_left' hl, List.drop_left' hl]
    have hI : D.I (List.replicate (n + 2) 1) = 0 := by
      unfold SCD.I; rw [hD, vsum_replicate_one]; omega
    have hL : D.L (List.replicate (n + 2) 1) = 0 := by
      unfold SCD.L; rw [hD]; omega
    unfold pB; rw [hD, hI, hL]
    have : sing2.b [1, 1] = 2 ∧ sing2.L [1, 1] = 0 ∧ sing2.I [1, 1] = 0 := by decide
    rw [this.1, this.2.1, this.2.2]; rfl

/-! ## `lema:trinomial` -/

theorem le_vsum_of_mem : ∀ {x : List Nat} {v : Nat}, v ∈ x → v ≤ vsum x
  | _ :: x, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [vsum]; omega
    · have := le_vsum_of_mem h; simp only [vsum]; omega

theorem vsum_map_two : ∀ y : List Nat, vsum (y.map (2 * ·)) = 2 * vsum y
  | [] => rfl
  | v :: y => by simp only [List.map_cons, vsum, vsum_map_two y]; omega

theorem vle_map_two : ∀ y : List Nat, vle y (y.map (2 * ·))
  | [] => rfl
  | v :: y => vle_cons.2 ⟨show v ≤ 2 * v by omega, vle_map_two y⟩

theorem two_mem_map_two : ∀ {y : List Nat}, vsum y = 1 → 2 ∈ y.map (2 * ·)
  | v :: y, h => by
    simp only [vsum] at h
    by_cases hv : v = 1
    · subst hv; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (two_mem_map_two (by omega))

theorem map_two_inj : ∀ {y y' : List Nat}, y.map (2 * ·) = y'.map (2 * ·) → y = y'
  | [], [], _ => rfl
  | v :: y, v' :: y', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [show v = v' by omega, map_two_inj h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A vector of `[0,2]^a` of rank `a` without any `2` is `(1,…,1)`. -/
theorem eq_ones_of_no_two : ∀ {a : Nat} {w : List Nat}, inCube 2 a w → vsum w = a → 2 ∉ w →
    w = List.replicate a 1
  | 0, w, hw, _, _ => by rw [inCube_zero hw]; rfl
  | a + 1, [], hw, _, _ => by simp [inCube] at hw
  | a + 1, v :: w, hw, hs, h2 => by
    have hc := inCube_cons.1 hw
    have hv2 : v ≠ 2 := fun e => h2 (e ▸ List.mem_cons_self ..)
    have h2' : 2 ∉ w := fun e => h2 (List.mem_cons_of_mem _ e)
    have hle : ∀ u ∈ w, u ≤ 1 := by
      intro u hu
      have := hc.2.2 u hu
      have : u ≠ 2 := fun e => h2' (e ▸ hu)
      omega
    have := vsum_le_length_mul hle
    rw [hc.2.1] at this
    simp only [vsum] at hs
    have hv : v = 1 := by omega
    subst hv
    rw [List.replicate_succ, eq_ones_of_no_two hc.2 (by omega) h2']

/-- The map of the inductive step of `lema:trinomial`, by the first coordinate `c`. -/
def phiStep (φ₁ φ₂ ψ : List Nat → List Nat) : List Nat → List Nat
  | [] => []
  | c :: z => if c = 0 then 0 :: φ₁ z else if c = 1 then 1 :: φ₂ z else c :: ψ z

/-- **`lema:trinomial`.** For `a = n + 2 ≥ 2` and `2 ≤ i ≤ a` there is an injective map
`φ : [0,2]^a_{i-1} → [0,2]^a_i` such that `φ(y)` covers `y` and has some coordinate `2`. -/
theorem trinomial : ∀ (n i : Nat), 2 ≤ i → i ≤ n + 2 → ∃ φ : List Nat → List Nat,
    (∀ y, inCube 2 (n + 2) y → vsum y + 1 = i →
      inCube 2 (n + 2) (φ y) ∧ Cov y (φ y) ∧ 2 ∈ φ y) ∧
    (∀ y y', inCube 2 (n + 2) y → vsum y + 1 = i → inCube 2 (n + 2) y' → vsum y' + 1 = i →
      φ y = φ y' → y = y') := by
  intro n
  induction n with
  | zero =>
    intro i h1 h2
    -- `a = 2`: only `i = 2`
    refine ⟨fun y => y.map (2 * ·), ?_, fun y y' _ _ _ _ h => map_two_inj h⟩
    intro y hy hs
    have hs1 : vsum y = 1 := by omega
    refine ⟨⟨by rw [List.length_map, hy.1], ?_⟩, ⟨vle_map_two y, by rw [vsum_map_two]; omega⟩,
      two_mem_map_two hs1⟩
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    have := le_vsum_of_mem hv; omega
  | succ n ih =>
    intro i h1 h2
    by_cases hi2 : i = 2
    · subst hi2
      refine ⟨fun y => y.map (2 * ·), ?_, fun y y' _ _ _ _ h => map_two_inj h⟩
      intro y hy hs
      have hs1 : vsum y = 1 := by omega
      refine ⟨⟨by rw [List.length_map, hy.1], ?_⟩, ⟨vle_map_two y, by rw [vsum_map_two]; omega⟩,
        two_mem_map_two hs1⟩
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      have := le_vsum_of_mem hv; omega
    by_cases hia : i = n + 1 + 2
    · -- `i = a`: successor in a decomposition where `(1,…,1)` is a one-element chain
      subst hia
      obtain ⟨D, hD⟩ := (scd_singular (n + 1)).1
      refine ⟨fun y => (D.s y).getD y, ?_, ?_⟩
      · intro y hy hs
        obtain ⟨w, hw, hX, hc⟩ := D.up hy (by omega)
        simp only [hw, Option.getD_some]
        refine ⟨hX, hc, Classical.byContradiction fun h2w => ?_⟩
        have := eq_ones_of_no_two hX (by rw [hc.2]; omega) h2w
        have hp := (D.s_some y w hy hw).2.2.1
        rw [this, D.p_none _ (by rw [← this]; exact hX) (by rw [hD, vsum_replicate_one])] at hp
        cases hp
      · intro y y' hy hs hy' hs' h
        obtain ⟨w, hw, -, -⟩ := D.up hy (by omega)
        obtain ⟨w', hw', -, -⟩ := D.up hy' (by omega)
        simp only [hw, hw', Option.getD_some] at h
        subst h
        exact D.s_inj hy hy' hw hw'
    · -- `3 ≤ i ≤ a - 1`: split off the first coordinate
      obtain ⟨φ₁, hφ₁, iφ₁⟩ := ih i (by omega) (by omega)
      obtain ⟨φ₂, hφ₂, iφ₂⟩ := ih (i - 1) (by omega) (by omega)
      let D := cubeSCD 2 (n + 2)
      refine ⟨phiStep φ₁ φ₂ (fun z => (D.s z).getD z), ?_, ?_⟩
      · intro y hy hs
        cases y with
        | nil => simp [inCube] at hy
        | cons c z =>
          have hc := inCube_cons.1 hy
          simp only [vsum] at hs
          obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          · obtain ⟨a1, a2, a3⟩ := hφ₁ z hc.2 (by omega)
            simp only [phiStep, ite_true]
            exact ⟨inCube_cons.2 ⟨by omega, a1⟩, cov_cons.2 a2, List.mem_cons_of_mem _ a3⟩
          · obtain ⟨a1, a2, a3⟩ := hφ₂ z hc.2 (by omega)
            simp only [phiStep, ite_true, ite_false, show (1 : Nat) ≠ 0 by omega]
            exact ⟨inCube_cons.2 ⟨by omega, a1⟩, cov_cons.2 a2, List.mem_cons_of_mem _ a3⟩
          · obtain ⟨w, hw, hX, hcv⟩ := D.up hc.2 (by omega)
            simp only [phiStep, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
              ite_false, hw, Option.getD_some]
            exact ⟨inCube_cons.2 ⟨by omega, hX⟩, cov_cons.2 hcv, List.mem_cons_self ..⟩
      · intro y y' hy hs hy' hs' h
        cases y with
        | nil => simp [inCube] at hy
        | cons c z =>
        cases y' with
        | nil => simp [inCube] at hy'
        | cons c' z' =>
          have hc := inCube_cons.1 hy
          have hc' := inCube_cons.1 hy'
          simp only [vsum] at hs hs'
          have hhead : ∀ (c : Nat) (z : List Nat),
              (phiStep φ₁ φ₂ (fun z => (D.s z).getD z) (c :: z)).head? = some c := by
            intro c z; simp only [phiStep]; split
            · simp [*]
            · split <;> simp [*]
          have hcc : c = c' := by
            have e1 := hhead c z; have e2 := hhead c' z'; rw [h, e2] at e1; exact (Option.some.inj e1).symm
          subst hcc
          obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          · simp only [phiStep, ite_true, List.cons.injEq, true_and] at h
            rw [iφ₁ z z' hc.2 (by omega) hc'.2 (by omega) h]
          · simp only [phiStep, ite_true, ite_false, show (1 : Nat) ≠ 0 by omega, List.cons.injEq,
              true_and] at h
            rw [iφ₂ z z' hc.2 (by omega) hc'.2 (by omega) h]
          · obtain ⟨w, hw, -, -⟩ := D.up hc.2 (by omega)
            obtain ⟨w', hw', -, -⟩ := D.up hc'.2 (by omega)
            simp only [phiStep, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
              ite_false, hw, hw', Option.getD_some, List.cons.injEq, true_and] at h
            subst h
            rw [D.s_inj hc.2 hc'.2 hw hw']

/-! ## Order-matchings toward a level bound the antichains (`[StaAC, Prop. 4.4]`)

A finite ranked set with injective order-matchings `N_k → N_{k+1}` for `k < j` and
`N_{k+1} → N_k` for `k ≥ j` is covered by `|N_j|` chains (the orbits), so every antichain has
at most `|N_j|` elements. -/

section matchings
variable {E : Type} (X : E → Prop) (rk : E → Nat) (le : E → E → Prop)

/-- An injective order-matching from level `k` up to level `k + 1`. -/
def MatchUp (k : Nat) (f : E → E) : Prop :=
  (∀ x, X x → rk x = k → X (f x) ∧ rk (f x) = k + 1 ∧ le x (f x)) ∧
  (∀ x y, X x → rk x = k → X y → rk y = k → f x = f y → x = y)

/-- An injective order-matching from level `k + 1` down to level `k`. -/
def MatchDown (k : Nat) (f : E → E) : Prop :=
  (∀ x, X x → rk x = k + 1 → X (f x) ∧ rk (f x) = k ∧ le (f x) x) ∧
  (∀ x y, X x → rk x = k + 1 → X y → rk y = k + 1 → f x = f y → x = y)

/-- `d` steps up from level `k`. -/
def upIter (U : Nat → E → E) : Nat → Nat → E → E
  | _, 0, x => x
  | k, d + 1, x => upIter U (k + 1) d (U k x)

/-- `d` steps down from level `k + d` to level `k`. -/
def downIter (D : Nat → E → E) : Nat → Nat → E → E
  | _, 0, x => x
  | k, d + 1, x => downIter D k d (D (k + d) x)

variable {X rk le}
variable (le_refl : ∀ x, le x x) (le_trans : ∀ x y z, le x y → le y z → le x z)
variable {j : Nat} {U D : Nat → E → E}

include le_refl le_trans in
theorem upIter_spec (hU : ∀ k < j, MatchUp X rk le k (U k)) :
    ∀ d k x, k + d ≤ j → X x → rk x = k →
      X (upIter U k d x) ∧ rk (upIter U k d x) = k + d ∧ le x (upIter U k d x)
  | 0, k, x, _, hx, hr => ⟨hx, hr, le_refl x⟩
  | d + 1, k, x, hkd, hx, hr => by
    obtain ⟨h1, h2, h3⟩ := (hU k (by omega)).1 x hx hr
    obtain ⟨i1, i2, i3⟩ := upIter_spec hU d (k + 1) (U k x) (by omega) h1 h2
    exact ⟨i1, show rk (upIter U (k + 1) d (U k x)) = _ by rw [i2]; omega, le_trans _ _ _ h3 i3⟩

theorem upIter_inj (hU : ∀ k < j, MatchUp X rk le k (U k)) :
    ∀ d k x y, k + d ≤ j → X x → rk x = k → X y → rk y = k →
      upIter U k d x = upIter U k d y → x = y
  | 0, _, _, _, _, _, _, _, _, h => h
  | d + 1, k, x, y, hkd, hx, hr, hy, hr', h => by
    have a1 := (hU k (by omega)).1 x hx hr
    have a2 := (hU k (by omega)).1 y hy hr'
    have := upIter_inj hU d (k + 1) (U k x) (U k y) (by omega) a1.1 a1.2.1 a2.1 a2.2.1 h
    exact (hU k (by omega)).2 x y hx hr hy hr' this

theorem upIter_add : ∀ d e k x, upIter U k (d + e) x = upIter U (k + d) e (upIter U k d x)
  | 0, e, k, x => by simp [upIter]
  | d + 1, e, k, x => by
    rw [show d + 1 + e = (d + e) + 1 by omega]
    simp only [upIter]
    rw [upIter_add d e (k + 1) (U k x), show k + 1 + d = k + (d + 1) by omega]

include le_refl le_trans in
theorem downIter_spec (hD : ∀ k, j ≤ k → MatchDown X rk le k (D k)) :
    ∀ d k x, j ≤ k → X x → rk x = k + d →
      X (downIter D k d x) ∧ rk (downIter D k d x) = k ∧ le (downIter D k d x) x
  | 0, k, x, _, hx, hr => ⟨hx, hr, le_refl x⟩
  | d + 1, k, x, hk, hx, hr => by
    obtain ⟨h1, h2, h3⟩ := (hD (k + d) (by omega)).1 x hx (by rw [hr]; omega)
    obtain ⟨i1, i2, i3⟩ := downIter_spec hD d k (D (k + d) x) hk h1 h2
    exact ⟨i1, i2, le_trans _ _ _ i3 h3⟩

theorem downIter_inj (hD : ∀ k, j ≤ k → MatchDown X rk le k (D k)) :
    ∀ d k x y, j ≤ k → X x → rk x = k + d → X y → rk y = k + d →
      downIter D k d x = downIter D k d y → x = y
  | 0, _, _, _, _, _, _, _, _, h => h
  | d + 1, k, x, y, hk, hx, hr, hy, hr', h => by
    have a1 := (hD (k + d) (by omega)).1 x hx (by rw [hr]; omega)
    have a2 := (hD (k + d) (by omega)).1 y hy (by rw [hr']; omega)
    have := downIter_inj hD d k (D (k + d) x) (D (k + d) y) hk a1.1 a1.2.1 a2.1 a2.2.1 h
    exact (hD (k + d) (by omega)).2 x y hx (by rw [hr]; omega) hy (by rw [hr']; omega) this

theorem downIter_add : ∀ e d k x, downIter D k (d + e) x = downIter D k d (downIter D (k + d) e x)
  | 0, d, k, x => by simp [downIter]
  | e + 1, d, k, x => by
    rw [show d + (e + 1) = (d + e) + 1 by omega]
    simp only [downIter]
    rw [downIter_add e d k, show k + (d + e) = k + d + e by omega]

/-- The element of level `j` on the chain (orbit) of `x`. -/
def label (U D : Nat → E → E) (rk : E → Nat) (j : Nat) (x : E) : E :=
  if rk x ≤ j then upIter U (rk x) (j - rk x) x else downIter D j (rk x - j) x

theorem label_of_le {x : E} (h : rk x ≤ j) :
    label U D rk j x = upIter U (rk x) (j - rk x) x := by simp [label, h]

theorem label_of_not_le {x : E} (h : ¬ rk x ≤ j) :
    label U D rk j x = downIter D j (rk x - j) x := by simp [label, h]

include le_refl le_trans in
theorem label_spec (hU : ∀ k < j, MatchUp X rk le k (U k))
    (hD : ∀ k, j ≤ k → MatchDown X rk le k (D k)) {x : E} (hx : X x) :
    X (label U D rk j x) ∧ rk (label U D rk j x) = j ∧
      (rk x ≤ j → le x (label U D rk j x)) ∧ (j ≤ rk x → le (label U D rk j x) x) := by
  by_cases h : rk x ≤ j
  · rw [label_of_le h]
    obtain ⟨a1, a2, a3⟩ := upIter_spec le_refl le_trans hU (j - rk x) (rk x) x (by omega) hx rfl
    refine ⟨a1, by omega, fun _ => a3, fun h' => ?_⟩
    have hj : rk x = j := by omega
    rw [show j - rk x = 0 by omega]; exact le_refl x
  · rw [label_of_not_le h]
    obtain ⟨a1, a2, a3⟩ :=
      downIter_spec le_refl le_trans hD (rk x - j) j x (Nat.le_refl j) hx (by omega)
    exact ⟨a1, a2, fun h' => absurd h' h, fun _ => a3⟩

include le_refl le_trans in
theorem label_comparable (hU : ∀ k < j, MatchUp X rk le k (U k))
    (hD : ∀ k, j ≤ k → MatchDown X rk le k (D k)) {x y : E} (hx : X x) (hy : X y)
    (hxy : rk x ≤ rk y) (h : label U D rk j x = label U D rk j y) : le x y := by
  have sx := label_spec le_refl le_trans hU hD hx
  have sy := label_spec le_refl le_trans hU hD hy
  by_cases hyj : rk y ≤ j
  · -- both below `j`: the orbit of `x` passes through `y`
    unfold label at h
    simp only [hyj, Nat.le_trans hxy hyj, ite_true] at h
    rw [show j - rk x = (rk y - rk x) + (j - rk y) by omega, upIter_add,
      show rk x + (rk y - rk x) = rk y by omega] at h
    obtain ⟨a1, a2, a3⟩ :=
      upIter_spec le_refl le_trans hU (rk y - rk x) (rk x) x (by omega) hx rfl
    have := upIter_inj hU (j - rk y) (rk y) _ y (by omega) a1
      (by rw [a2]; omega) hy rfl h
    rw [← this]; exact a3
  · by_cases hxj : rk x ≤ j
    · -- `x` below, `y` above: through the common element of level `j`
      exact le_trans _ _ _ (sx.2.2.1 hxj) (h ▸ sy.2.2.2 (by omega))
    · -- both above `j`: the orbit of `y` passes through `x`
      unfold label at h
      simp only [hyj, hxj, ite_false] at h
      rw [show rk y - j = (rk x - j) + (rk y - rk x) by omega, downIter_add,
        show j + (rk x - j) = rk x by omega] at h
      obtain ⟨a1, a2, a3⟩ :=
        downIter_spec le_refl le_trans hD (rk y - rk x) (rk x) y (by omega) hy (by omega)
      have := downIter_inj hD (rk x - j) j x _ (Nat.le_refl j) hx (by omega)
        a1 (by rw [a2]; omega) h
      rw [this]; exact a3

include le_refl le_trans in
/-- **Order-matchings bound antichains** (`[StaAC, Prop. 4.4]`, the part used here): with
injective order-matchings toward level `j` (up from every level below `j`, down from every
level above), every antichain has at most as many elements as a list containing level `j`. -/
theorem antichain_le_of_matchings [DecidableEq E] (N : List E)
    (hN : ∀ x, X x → rk x = j → x ∈ N)
    (hup : ∀ k < j, ∃ f, MatchUp X rk le k f)
    (hdown : ∀ k, j ≤ k → ∃ f, MatchDown X rk le k f)
    (L : List E) (hL : ∀ x ∈ L, X x) (hinc : L.Pairwise fun x y => ¬ le x y ∧ ¬ le y x) :
    L.length ≤ N.length := by
  classical
  let U : Nat → E → E := fun k => if h : k < j then Classical.choose (hup k h) else id
  let D : Nat → E → E := fun k => if h : j ≤ k then Classical.choose (hdown k h) else id
  have hU : ∀ k < j, MatchUp X rk le k (U k) := fun k h => by
    simp only [U, h, dite_true]; exact Classical.choose_spec (hup k h)
  have hD : ∀ k, j ≤ k → MatchDown X rk le k (D k) := fun k h => by
    simp only [D, h, dite_true]; exact Classical.choose_spec (hdown k h)
  have hnd : (L.map (label U D rk j)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hinc
    intro x y hx hy hxy he
    by_cases hr : rk x ≤ rk y
    · exact hxy.1 (label_comparable le_refl le_trans hU hD (hL x hx) (hL y hy) hr he)
    · exact hxy.2 (label_comparable le_refl le_trans hU hD (hL y hy) (hL x hx) (by omega) he.symm)
  have hsub : ∀ z ∈ L.map (label U D rk j), z ∈ N := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have := label_spec le_refl le_trans hU hD (hL x hx)
    exact hN _ this.1 this.2.1
  have := Tree.length_le_of_nodup_subset hnd hsub
  rwa [List.length_map] at this

end matchings

/-! ## The coordinate model `M_{2,a}` (`lema:coordestrellas`, `m = 2`) and its widths -/

/-- `M_{2,a} = {(r, x) : x_1,…,x_a ≤ r ≤ 2}`, written as the vector `r :: x`; the order is
componentwise (`vle`) and the rank is `r + |x|` (`vsum`). -/
def MemM (a : Nat) : List Nat → Prop
  | [] => False
  | r :: x => r ≤ 2 ∧ inCube r a x

/-- The coefficients of `(1 + q + q²)^a`: `trin a d = [q^d] (1 + q + q²)^a`. -/
def trin : Nat → Nat → Nat
  | 0, d => if d = 0 then 1 else 0
  | a + 1, d => trin a d + (if 1 ≤ d then trin a (d - 1) else 0) + (if 2 ≤ d then trin a (d - 2) else 0)

/-- The central trinomial coefficient `T_a = [q^a] (1 + q + q²)^a`. -/
def T (a : Nat) : Nat := trin a a

example : (List.range 7).map (fun a => T (a + 2)) = [3, 7, 19, 51, 141, 393, 1107] := by decide

theorem count_map_cons (c d : Nat) (l : List (List Nat)) :
    ((l.map (c :: ·)).filter (fun y => decide (vsum y = d))).length =
      if c ≤ d then (l.filter (fun y => decide (vsum y = d - c))).length else 0 := by
  rw [List.filter_map, List.length_map]
  split
  · congr 1
    apply List.filter_congr
    intro y _
    simp only [Function.comp_def, vsum]
    exact decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro y _
    simp only [Function.comp_def, vsum]
    intro h; have := of_decide_eq_true h; omega

/-- `|[0,2]^a_d| = [q^d] (1 + q + q²)^a`. -/
theorem card_level_cube : ∀ a d : Nat,
    ((cubeList 2 a).filter (fun y => decide (vsum y = d))).length = trin a d
  | 0, d => by
    by_cases h : d = 0
    · subst h; decide
    · simp only [cubeList, trin, h, ite_false, List.filter_cons, vsum]
      simp [show (0 = d) = False from propext ⟨fun e => h e.symm, False.elim⟩]
  | a + 1, d => by
    have h3 : List.range (2 + 1) = [0, 1, 2] := rfl
    simp only [cubeList, h3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append, List.length_append, count_map_cons, trin]
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, card_level_cube a]
    by_cases h1 : 1 ≤ d <;> by_cases h2 : 2 ≤ d <;> simp only [h1, h2, ite_true, ite_false] <;>
      first | rfl | omega

theorem nodup_cubeList (r : Nat) : ∀ a : Nat, (cubeList r a).Nodup
  | 0 => by simp [cubeList]
  | a + 1 => by
    unfold cubeList
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (nodup_cubeList r a).imp fun h e => h (List.cons.inj e).2
    · refine (List.nodup_range).imp ?_
      intro c c' hcc x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact hcc (List.cons.inj e).1

theorem memM_cons {a r : Nat} {x : List Nat} : MemM a (r :: x) ↔ r ≤ 2 ∧ inCube r a x := Iff.rfl

theorem memM_elim {a : Nat} {z : List Nat} (h : MemM a z) :
    ∃ r x, z = r :: x ∧ r ≤ 2 ∧ inCube r a x := by
  cases z with
  | nil => exact h.elim
  | cons r x => exact ⟨r, x, rfl, h⟩

/-- In a layer `r ≤ 1` the rank is at most `1 + a`. -/
theorem vsum_layer_le {a r : Nat} {x : List Nat} (h : inCube r a x) : vsum x ≤ r * a := by
  have := vsum_le_length_mul h.2; rwa [h.1] at this

/-- Level `a + 2` of `M_{2,a}` is `{2} × [0,2]^a_a`. -/
theorem level_top {a : Nat} {z : List Nat} (hz : MemM a z) (hr : vsum z = a + 2) :
    z ∈ ((cubeList 2 a).filter (fun y => decide (vsum y = a))).map (2 :: ·) := by
  obtain ⟨r, x, rfl, hr2, hx⟩ := memM_elim hz
  have := vsum_layer_le hx
  simp only [vsum] at hr
  have hr' : r = 2 := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h | h | h <;> subst h <;> omega
  subst hr'
  exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mem_cubeList.2 hx, by simp; omega⟩, rfl⟩

/-- The list of all elements of `M_{2,a}` (used only for `a = 2` and `a = 1`). -/
def mList (a : Nat) : List (List Nat) :=
  (cubeList 0 a).map (0 :: ·) ++ (cubeList 1 a).map (1 :: ·) ++ (cubeList 2 a).map (2 :: ·)

theorem mem_mList {a : Nat} {z : List Nat} (h : MemM a z) : z ∈ mList a := by
  obtain ⟨r, x, rfl, hr2, hx⟩ := memM_elim h
  simp only [mList, List.mem_append, List.mem_map, List.cons.injEq]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with e | e | e <;> subst e
  · exact Or.inl (Or.inl ⟨x, mem_cubeList.2 hx, rfl, rfl⟩)
  · exact Or.inl (Or.inr ⟨x, mem_cubeList.2 hx, rfl, rfl⟩)
  · exact Or.inr ⟨x, mem_cubeList.2 hx, rfl, rfl⟩

theorem memM_of_mem_mList {a : Nat} {z : List Nat} (h : z ∈ mList a) : MemM a z := by
  simp only [mList, List.mem_append, List.mem_map] at h
  rcases h with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩ <;>
    exact ⟨by omega, mem_cubeList.1 hx⟩

/-! ### The order-matchings of `teo:L2estrella` -/

/-- Above level `a + 2`: the predecessor in a symmetric chain decomposition of `[0,2]^a`. -/
theorem matchDown_M (a : Nat) (k : Nat) (hk : a + 2 ≤ k) :
    ∃ f, MatchDown (MemM a) vsum vle k f := by
  let Q := cubeSCD 2 a
  have key : ∀ z, MemM a z → vsum z = k + 1 →
      ∃ y w, z = 2 :: y ∧ inCube 2 a y ∧ Q.p y = some w ∧ inCube 2 a w ∧ Cov w y := by
    intro z hz hr
    obtain ⟨r, y, rfl, hr2, hy⟩ := memM_elim hz
    have := vsum_layer_le hy
    simp only [vsum] at hr
    have hr' : r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h | h | h <;> subst h <;> omega
    subst hr'
    obtain ⟨w, hw, hX, hc⟩ := Q.down hy (by omega)
    exact ⟨y, w, rfl, hy, hw, hX, hc⟩
  refine ⟨fun z => match z with
    | [] => []
    | r :: y => r :: (Q.p y).getD y, ?_, ?_⟩
  · intro z hz hr
    obtain ⟨y, w, rfl, hy, hw, hX, hc⟩ := key z hz hr
    simp only [hw, Option.getD_some]
    refine ⟨⟨by omega, hX⟩, ?_, vle_cons.2 ⟨Nat.le_refl _, hc.1⟩⟩
    simp only [vsum] at hr ⊢; have := hc.2; omega
  · intro z z' hz hr hz' hr' h
    obtain ⟨y, w, rfl, hy, hw, -, -⟩ := key z hz hr
    obtain ⟨y', w', rfl, hy', hw', -, -⟩ := key z' hz' hr'
    simp only [hw, hw', Option.getD_some, List.cons.injEq, true_and] at h
    subst h
    rw [Q.p_inj hy hy' hw hw']

/-- The special matching for `a = 2`, `i = 1` in the proof of `teo:L2estrella`. -/
def f22 (z : List Nat) : List Nat :=
  if z = [1, 1, 0] then [1, 1, 1] else if z = [1, 0, 1] then [2, 0, 1] else [2, 1, 0]

theorem f22_ok :
    (mList 2).all (fun z => !decide (vsum z = 2) ||
      (decide (f22 z ∈ mList 2) && decide (vsum (f22 z) = 3) && decide (vle z (f22 z)))) ∧
    (mList 2).all (fun z => (mList 2).all fun z' =>
      !(decide (vsum z = 2) && decide (vsum z' = 2) && decide (f22 z = f22 z')) || decide (z = z')) := by
  decide

/-- Below level `a + 2`. -/
theorem matchUp_M (a : Nat) (ha : 2 ≤ a) (k : Nat) (hk : k < a + 2) :
    ∃ f, MatchUp (MemM a) vsum vle k f := by
  by_cases hk0 : k = 0
  · -- `μ₀(0̂) = (1, 0)`
    subst hk0
    refine ⟨fun z => match z with
      | [] => []
      | r :: x => (r + 1) :: x, ?_, ?_⟩
    · intro z hz hr
      obtain ⟨r, x, rfl, hr2, hx⟩ := memM_elim hz
      simp only [vsum] at hr
      have : r = 0 := by omega
      subst this
      refine ⟨⟨by omega, inCube_mono (by omega) hx⟩, by simp only [vsum]; omega,
        vle_cons.2 ⟨by omega, vle_refl x⟩⟩
    · intro z z' hz _ hz' _ h
      obtain ⟨r, x, rfl, -, -⟩ := memM_elim hz
      obtain ⟨r', x', rfl, -, -⟩ := memM_elim hz'
      simp only [List.cons.injEq] at h
      rw [show r = r' by omega, h.2]
  -- level `k = i + 1` meets the layers `r = 1` (rank `i`) and `r = 2` (rank `i - 1`)
  have layer : ∀ z, MemM a z → vsum z = k →
      ∃ r x, z = r :: x ∧ (r = 1 ∨ r = 2) ∧ inCube r a x ∧ r + vsum x = k := by
    intro z hz hr
    obtain ⟨r, x, rfl, hr2, hx⟩ := memM_elim hz
    have := vsum_layer_le hx
    simp only [vsum] at hr
    refine ⟨r, x, rfl, ?_, hx, hr⟩
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h | h | h
    · subst h; omega
    · exact Or.inl h
    · exact Or.inr h
  by_cases hlow : 2 * (k - 1) < a
  · -- `2i < a`: successors inside each layer
    let B := cubeSCD 1 a
    let Q := cubeSCD 2 a
    let f : List Nat → List Nat := fun z => match z with
      | [] => []
      | r :: x => if r = 1 then 1 :: (B.s x).getD x else r :: (Q.s x).getD x
    have spec : ∀ z, MemM a z → vsum z = k → ∃ r x w, z = r :: x ∧ (r = 1 ∨ r = 2) ∧
        f z = r :: w ∧ inCube r a x ∧ inCube r a w ∧ Cov x w ∧
        (r = 1 → B.s x = some w) ∧ (r = 2 → Q.s x = some w) := by
      intro z hz hr
      obtain ⟨r, x, rfl, hr12, hx, hrx⟩ := layer z hz hr
      rcases hr12 with rfl | rfl
      · obtain ⟨w, hw, hX, hc⟩ := B.up hx (by omega)
        refine ⟨1, x, w, rfl, Or.inl rfl, by simp [f, hw], hx, hX, hc, fun _ => hw, by omega⟩
      · obtain ⟨w, hw, hX, hc⟩ := Q.up hx (by omega)
        refine ⟨2, x, w, rfl, Or.inr rfl, by simp [f, hw], hx, hX, hc, by omega, fun _ => hw⟩
    refine ⟨f, ?_, ?_⟩
    · intro z hz hr
      obtain ⟨r, x, w, rfl, hr12, hf, -, hw, hc, -, -⟩ := spec z hz hr
      rw [hf]
      refine ⟨⟨by omega, hw⟩, ?_, vle_cons.2 ⟨Nat.le_refl _, hc.1⟩⟩
      simp only [vsum] at hr ⊢; have := hc.2; omega
    · intro z z' hz hr hz' hr' h
      obtain ⟨r, x, w, rfl, hr12, hf, hx, -, -, h1, h2⟩ := spec z hz hr
      obtain ⟨r', x', w', rfl, hr12', hf', hx', -, -, h1', h2'⟩ := spec z' hz' hr'
      rw [hf, hf', List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases hr12 with rfl | rfl
      · rw [B.s_inj hx hx' (h1 rfl) (h1' rfl)]
      · rw [Q.s_inj hx hx' (h2 rfl) (h2' rfl)]
  by_cases hi2 : 2 ≤ k - 1
  · -- `2i ≥ a`, `i ≥ 2`: copy the layer `r = 1` into the layer `r = 2`, and `lema:trinomial`
    obtain ⟨φ, hφ, iφ⟩ := trinomial (a - 2) (k - 1) hi2 (by omega)
    rw [show a - 2 + 2 = a by omega] at hφ iφ
    let f : List Nat → List Nat := fun z => match z with
      | [] => []
      | r :: x => if r = 1 then 2 :: x else 2 :: φ x
    refine ⟨f, ?_, ?_⟩
    · intro z hz hr
      obtain ⟨r, x, rfl, hr12, hx, hrx⟩ := layer z hz hr
      rcases hr12 with rfl | rfl
      · simp only [f, ite_true]
        exact ⟨⟨by omega, inCube_mono (by omega) hx⟩, by simp only [vsum]; omega,
          vle_cons.2 ⟨by omega, vle_refl x⟩⟩
      · obtain ⟨a1, a2, -⟩ := hφ x hx (by omega)
        simp only [f, show (2 : Nat) ≠ 1 by omega, ite_false]
        refine ⟨⟨by omega, a1⟩, ?_, vle_cons.2 ⟨Nat.le_refl _, a2.1⟩⟩
        simp only [vsum]; have := a2.2; omega
    · intro z z' hz hr hz' hr' h
      obtain ⟨r, x, rfl, hr12, hx, hrx⟩ := layer z hz hr
      obtain ⟨r', x', rfl, hr12', hx', hrx'⟩ := layer z' hz' hr'
      -- images of the layer `r = 1` have no `2`; images of the layer `r = 2` have one
      have no2 : ∀ x, inCube 1 a x → 2 ∉ x := fun x hx h2 => by have := hx.2 2 h2; omega
      rcases hr12 with rfl | rfl <;> rcases hr12' with rfl | rfl <;>
        simp only [f, ite_true, ite_false, show (2 : Nat) ≠ 1 by omega, List.cons.injEq,
          true_and] at h
      · rw [h]
      · exact absurd (h ▸ (hφ x' hx' (by omega)).2.2) (no2 x hx)
      · exact absurd (h ▸ (hφ x hx (by omega)).2.2) (no2 x' hx')
      · rw [iφ x x' hx (by omega) hx' (by omega) h]
  · -- `a = 2`, `i = 1`: `(1,10) ↦ (1,11)`, `(1,01) ↦ (2,01)`, `(2,00) ↦ (2,10)`
    have ha2 : a = 2 := by omega
    have hk2 : k = 2 := by omega
    subst ha2 hk2
    have h1 := List.all_eq_true.1 f22_ok.1
    have h2 := List.all_eq_true.1 f22_ok.2
    refine ⟨f22, ?_, ?_⟩
    · intro z hz hr
      have := h1 z (mem_mList hz)
      simp only [hr, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at this
      exact ⟨memM_of_mem_mList this.1.1, this.1.2, this.2⟩
    · intro z z' hz hr hz' hr' h
      have := List.all_eq_true.1 (h2 z (mem_mList hz)) z' (mem_mList hz')
      simpa [hr, hr', h] using this

/-- **`teo:L2estrella`, coordinate form.** For `a ≥ 2`, `M_{2,a}` has injective
order-matchings toward level `a + 2`, so (`[StaAC, Prop. 4.4]`) it is rank-unimodal and
Sperner: every antichain has at most `|N_{a+2}| = |[0,2]^a_a| = T_a` elements. -/
theorem sperner_M (a : Nat) (ha : 2 ≤ a) (L : List (List Nat)) (hL : ∀ z ∈ L, MemM a z)
    (hinc : L.Pairwise fun z z' => ¬ vle z z' ∧ ¬ vle z' z) : L.length ≤ T a := by
  have := antichain_le_of_matchings vle_refl (fun _ _ _ => vle_trans) (j := a + 2)
    (((cubeList 2 a).filter (fun y => decide (vsum y = a))).map (2 :: ·))
    (fun z hz hr => level_top hz hr) (matchUp_M a ha) (matchDown_M a) L hL hinc
  rwa [List.length_map, card_level_cube] at this

/-! ## The link with the admissible sets of `(L₂, St_a)` (`lema:coordestrellas`, `m = 2`)

An admissible `A ⊆ V(L₂) × V(St_a)` (Lean orientation: down-closed in `L₂`, up-closed in
`St_a`; the paper's ideal is its complement) is determined by the numbers
`cnt A t = |{s : (s,t) ∈ A}| ∈ {0,1,2}`, `t ∈ V(St_a)`. The map
`F A = (2 - cnt A ρ, 2 - cnt A 1, …, 2 - cnt A a)` lands in `M_{2,a}` and reflects the order
(`subset_of_vle`), which is all the upper bound needs; `Gr` goes back from the top layer. -/

theorem withIdx_replicate : ∀ (a i : Nat),
    Tree.withIdx i (List.replicate a [[]]) = (List.range' i a).map (fun j => [j])
  | 0, _ => rfl
  | a + 1, i => by
    rw [List.replicate_succ, Tree.withIdx, withIdx_replicate a (i + 1), List.range'_succ]
    rfl

theorem vertices_St (a : Nat) :
    Tree.vertices (Tree.St a) = [] :: (List.range' 0 a).map (fun j => [j]) := by
  have h0 : Tree.vertices (Tree.node []) = [[]] := by simp [Tree.vertices, Tree.withIdx]
  unfold Tree.St
  rw [Tree.vertices, List.map_replicate, h0, withIdx_replicate]

theorem mem_vertices_St {a : Nat} {t : List Nat} :
    t ∈ Tree.vertices (Tree.St a) ↔ t = [] ∨ ∃ j, j < a ∧ t = [j] := by
  rw [vertices_St]
  simp only [List.mem_cons, List.mem_map, List.mem_range'_1]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, by omega, rfl⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, by omega, rfl⟩

theorem mem_vertices_L2 {s : List Nat} : s ∈ Tree.vertices Tree.L2 ↔ s = [] ∨ s = [0] := by
  rw [Tree.vertices_L2]; simp

/-- `|{s ∈ V(L₂) : (s,t) ∈ A}|`. -/
def cnt (A : Tree.Shuffle) (t : List Nat) : Nat :=
  (if ([], t) ∈ A then 1 else 0) + (if ([0], t) ∈ A then 1 else 0)

theorem cnt_le_two (A : Tree.Shuffle) (t : List Nat) : cnt A t ≤ 2 := by
  unfold cnt; split <;> split <;> omega

def Fx (A : Tree.Shuffle) : Nat → Nat → List Nat
  | _, 0 => []
  | j, n + 1 => (2 - cnt A [j]) :: Fx A (j + 1) n

/-- The coordinates `(r, x_1, …, x_a)` of the element of `M_{2,a}` of an admissible set. -/
def F (a : Nat) (A : Tree.Shuffle) : List Nat := (2 - cnt A []) :: Fx A 0 a

theorem length_Fx (A : Tree.Shuffle) : ∀ j n, (Fx A j n).length = n
  | _, 0 => rfl
  | j, n + 1 => by simp [Fx, length_Fx A (j + 1) n]

theorem mem_Fx {A : Tree.Shuffle} : ∀ {j n v}, v ∈ Fx A j n → ∃ k, j ≤ k ∧ k < j + n ∧ v = 2 - cnt A [k]
  | _, 0, _, h => by simp [Fx] at h
  | j, n + 1, v, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨j, Nat.le_refl _, by omega, rfl⟩
    · obtain ⟨k, h1, h2, rfl⟩ := mem_Fx h
      exact ⟨k, by omega, by omega, rfl⟩

theorem vle_Fx {A B : Tree.Shuffle} : ∀ {j n}, vle (Fx A j n) (Fx B j n) ↔
    ∀ k, j ≤ k → k < j + n → 2 - cnt A [k] ≤ 2 - cnt B [k]
  | _, 0 => by simp only [Fx]; exact ⟨fun _ _ _ h => by omega, fun _ => vle_nil⟩
  | j, n + 1 => by
    simp only [Fx, vle_cons, vle_Fx]
    constructor
    · intro h k h1 h2
      by_cases hk : k = j
      · subst hk; exact h.1
      · exact h.2 k (by omega) (by omega)
    · intro h
      exact ⟨h j (Nat.le_refl _) (by omega), fun k h1 h2 => h k (by omega) (by omega)⟩

section adm
variable {a : Nat} {A B : Tree.Shuffle}

theorem adm_down (hA : Tree.Admissible Tree.L2 (Tree.St a) A) {t : List Nat} (h : ([0], t) ∈ A) :
    ([], t) ∈ A :=
  hA.down ([0], t) h [] (mem_vertices_L2.2 (Or.inl rfl)) List.nil_prefix

theorem adm_up (hA : Tree.Admissible Tree.L2 (Tree.St a) A) {s : List Nat} (h : (s, []) ∈ A)
    {j : Nat} (hj : j < a) : (s, [j]) ∈ A :=
  hA.up (s, []) h [j] (mem_vertices_St.2 (Or.inr ⟨j, hj, rfl⟩)) List.nil_prefix

theorem memM_F (hA : Tree.Admissible Tree.L2 (Tree.St a) A) : MemM a (F a A) := by
  refine ⟨by omega, length_Fx A 0 a, ?_⟩
  intro v hv
  obtain ⟨k, -, hk, rfl⟩ := mem_Fx hv
  have : cnt A [] ≤ cnt A [k] := by
    unfold cnt
    have h1 := fun h => adm_up hA (s := []) h (j := k) (by omega)
    have h2 := fun h => adm_up hA (s := [0]) h (j := k) (by omega)
    by_cases e1 : ([], []) ∈ A <;> by_cases e2 : ([0], []) ∈ A <;>
      simp only [e1, e2, h1, h2, ite_true, ite_false] <;> (repeat' split) <;> omega
  omega

/-- `F` reflects the order: `F A ≤ F B` (in `M_{2,a}`) forces `B ⊆ A`. -/
theorem subset_of_vle (hA : Tree.Admissible Tree.L2 (Tree.St a) A)
    (hB : Tree.Admissible Tree.L2 (Tree.St a) B) (h : vle (F a A) (F a B)) : ∀ p ∈ B, p ∈ A := by
  rintro ⟨s, t⟩ hp
  obtain ⟨hs, ht⟩ := hB.sub (s, t) hp
  have hc : cnt B t ≤ cnt A t := by
    have := cnt_le_two A t; have := cnt_le_two B t
    rcases mem_vertices_St.1 ht with rfl | ⟨k, hk, rfl⟩
    · have := (vle_cons.1 h).1; omega
    · have := vle_Fx.1 (vle_cons.1 h).2 k (Nat.zero_le _) (by omega); omega
  unfold cnt at hc
  rcases mem_vertices_L2.1 hs with rfl | rfl
  · by_cases e : ([], t) ∈ A
    · exact e
    · have e' : ([0], t) ∉ A := fun h => e (adm_down hA h)
      simp only [hp, e, e', ite_true, ite_false] at hc; omega
  · have e := adm_down hB hp
    by_cases e' : ([0], t) ∈ A
    · exact e'
    · simp only [hp, e, e', ite_true, ite_false] at hc; split at hc <;> omega

/-- `F` is order-reversing. -/
theorem vle_of_subset (h : ∀ p ∈ A, p ∈ B) : vle (F a B) (F a A) := by
  have hc : ∀ t, cnt A t ≤ cnt B t := by
    intro t; unfold cnt
    have h1 := h ([], t); have h2 := h ([0], t)
    by_cases e1 : ([], t) ∈ A <;> by_cases e2 : ([0], t) ∈ A <;>
      simp only [e1, e2, h1, h2, ite_true, ite_false] <;> (repeat' split) <;> omega
  refine vle_cons.2 ⟨by have := hc []; omega, vle_Fx.2 fun k _ _ => by have := hc [k]; omega⟩

end adm

/-- **Upper bound.** For `a ≥ 2`, every family of pairwise incomparable admissible sets of
`(L₂, St_a)` has at most `T_a` members. -/
theorem antichain_L2_St (a : Nat) (ha : 2 ≤ a) (L : List Tree.Shuffle)
    (hL : ∀ A ∈ L, Tree.Admissible Tree.L2 (Tree.St a) A) (hinc : L.Pairwise Tree.Incomp) :
    L.length ≤ T a := by
  have := sperner_M a ha (L.map (F a))
    (by intro z hz; obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hz; exact memM_F (hL A hA))
    (by
      rw [List.pairwise_map]
      exact hinc.imp_of_mem fun hA hB h =>
        ⟨fun e => h.2 (subset_of_vle (hL _ hA) (hL _ hB) e),
         fun e => h.1 (subset_of_vle (hL _ hB) (hL _ hA) e)⟩)
  rwa [List.length_map] at this

/-! ### A largest level: the top layer `{2} × [0,2]^a_a` -/

/-- The admissible set whose coordinates are `(2, y)`: `([], j) ∈ A` iff `y_j ≤ 1`,
`([0], j) ∈ A` iff `y_j = 0`. -/
def Gr : Nat → List Nat → Tree.Shuffle
  | _, [] => []
  | j, v :: y => (if v ≤ 1 then [([], [j])] else []) ++
      ((if v = 0 then [([0], [j])] else []) ++ Gr (j + 1) y)

theorem mem_Gr : ∀ {y : List Nat} {j : Nat} {p : List Nat × List Nat}, p ∈ Gr j y →
    (p.1 = [] ∨ p.1 = [0]) ∧ ∃ k, j ≤ k ∧ k < j + y.length ∧ p.2 = [k]
  | [], _, _, h => by simp [Gr] at h
  | v :: y, j, p, h => by
    simp only [Gr, List.mem_append] at h
    rcases h with h | h | h
    · split at h
      · rw [List.mem_singleton] at h; subst h
        exact ⟨Or.inl rfl, j, Nat.le_refl _, by simp, rfl⟩
      · simp at h
    · split at h
      · rw [List.mem_singleton] at h; subst h
        exact ⟨Or.inr rfl, j, Nat.le_refl _, by simp, rfl⟩
      · simp at h
    · obtain ⟨h1, k, hk1, hk2, hk3⟩ := mem_Gr h
      exact ⟨h1, k, by omega, by simp only [List.length_cons]; omega, hk3⟩

theorem Gr_down : ∀ {y : List Nat} {j : Nat} {t : List Nat}, ([0], t) ∈ Gr j y → ([], t) ∈ Gr j y
  | [], _, _, h => by simp [Gr] at h
  | v :: y, j, t, h => by
    simp only [Gr, List.mem_append] at h ⊢
    rcases h with h | h | h
    · split at h
      · simp at h
      · simp at h
    · split at h
      · rename_i hv
        rw [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Or.inl (by simp only [show v ≤ 1 by omega, ite_true, List.mem_singleton])
      · simp at h
    · exact Or.inr (Or.inr (Gr_down h))

theorem mem_Gr_head {v : Nat} {y : List Nat} {j : Nat} {s : List Nat} :
    (s, [j]) ∈ Gr j (v :: y) ↔ (s = [] ∧ v ≤ 1) ∨ (s = [0] ∧ v = 0) := by
  have ht : (s, [j]) ∉ Gr (j + 1) y := fun h => by
    obtain ⟨-, k, hk, -, e⟩ := mem_Gr h; simp at e; omega
  simp only [Gr, List.mem_append]
  constructor
  · rintro (h | h | h)
    · split at h
      · simp at h; exact Or.inl ⟨h, by omega⟩
      · simp at h
    · split at h
      · simp at h; exact Or.inr ⟨h, by omega⟩
      · simp at h
    · exact absurd h ht
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hv⟩)
    · exact Or.inl (by simp [hv])
    · exact Or.inr (Or.inl (by simp [hv]))

theorem mem_Gr_tail {v : Nat} {y : List Nat} {j : Nat} {s t : List Nat} (ht : t ≠ [j]) :
    (s, t) ∈ Gr j (v :: y) ↔ (s, t) ∈ Gr (j + 1) y := by
  simp only [Gr, List.mem_append]
  constructor
  · rintro (h | h | h)
    · split at h
      · simp at h; exact absurd h.2 ht
      · simp at h
    · split at h
      · simp at h; exact absurd h.2 ht
      · simp at h
    · exact h
  · exact fun h => Or.inr (Or.inr h)

theorem cnt_Gr_nil : ∀ (y : List Nat) (j : Nat), cnt (Gr j y) [] = 0 := by
  intro y j
  have : ∀ s, (s, ([] : List Nat)) ∉ Gr j y := fun s h => by
    obtain ⟨-, k, -, -, e⟩ := mem_Gr h; simp at e
  unfold cnt; simp [this]

theorem Fx_congr {A B : Tree.Shuffle} : ∀ {i n}, (∀ k, i ≤ k → cnt A [k] = cnt B [k]) →
    Fx A i n = Fx B i n
  | _, 0, _ => rfl
  | i, n + 1, h => by
    simp only [Fx, h i (Nat.le_refl _)]
    rw [Fx_congr (fun k hk => h k (by omega))]

theorem Fx_Gr : ∀ {y : List Nat} {j : Nat}, (∀ v ∈ y, v ≤ 2) → Fx (Gr j y) j y.length = y
  | [], _, _ => rfl
  | v :: y, j, h => by
    have hv := h v (List.mem_cons_self ..)
    simp only [List.length_cons, Fx]
    have e1 : cnt (Gr j (v :: y)) [j] = (if v ≤ 1 then 1 else 0) + (if v = 0 then 1 else 0) := by
      unfold cnt
      have a1 : ([], [j]) ∈ Gr j (v :: y) ↔ v ≤ 1 := by rw [mem_Gr_head]; simp
      have a2 : ([0], [j]) ∈ Gr j (v :: y) ↔ v = 0 := by rw [mem_Gr_head]; simp
      simp only [a1, a2]
    have e2 : Fx (Gr j (v :: y)) (j + 1) y.length = Fx (Gr (j + 1) y) (j + 1) y.length := by
      apply Fx_congr
      intro k hk
      have hne : ([k] : List Nat) ≠ [j] := by simp; omega
      unfold cnt; simp only [mem_Gr_tail hne]
    rw [e1, e2, Fx_Gr (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    congr 1
    split <;> split <;> omega

theorem F_Gr {a : Nat} {y : List Nat} (hy : inCube 2 a y) : F a (Gr 0 y) = 2 :: y := by
  unfold F; rw [cnt_Gr_nil, ← hy.1, Fx_Gr hy.2]

theorem length_Gr : ∀ {y : List Nat} {j : Nat}, (∀ v ∈ y, v ≤ 2) →
    (Gr j y).length + vsum y = 2 * y.length
  | [], _, _ => rfl
  | v :: y, j, h => by
    have hv := h v (List.mem_cons_self ..)
    have := length_Gr (j := j + 1) (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [Gr, List.length_append, vsum, List.length_cons]
    split <;> split <;> simp <;> omega

theorem nodup_Gr : ∀ {y : List Nat} {j : Nat}, (Gr j y).Nodup
  | [], _ => List.nodup_nil
  | v :: y, j => by
    simp only [Gr]
    have hrest : ∀ p ∈ Gr (j + 1) y, p.2 ≠ [j] := fun p hp => by
      obtain ⟨-, k, hk, -, e⟩ := mem_Gr hp; rw [e]; simp; omega
    have nG := @nodup_Gr y (j + 1)
    have nj : ∀ s, (s, [j]) ∉ Gr (j + 1) y := fun s h => hrest _ h rfl
    by_cases h1 : v ≤ 1 <;> by_cases h2 : v = 0 <;>
      simp only [h1, h2, ite_true, ite_false, List.singleton_append, List.nil_append,
        List.nodup_cons] <;> simp_all

theorem admissible_Gr {a : Nat} {y : List Nat} (hy : inCube 2 a y) :
    Tree.Admissible Tree.L2 (Tree.St a) (Gr 0 y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, k, -, hk, h2⟩ := mem_Gr hp
    refine ⟨mem_vertices_L2.2 h1, mem_vertices_St.2 (Or.inr ⟨k, ?_, h2⟩)⟩
    rw [hy.1] at hk; omega
  · rintro ⟨s, t⟩ hp s' hs' hpre
    rcases mem_vertices_L2.1 hs' with rfl | rfl
    · obtain ⟨h1, -⟩ := mem_Gr hp
      rcases h1 with h1 | h1
      · simp only at h1; subst h1; exact hp
      · simp only at h1; subst h1; exact Gr_down hp
    · obtain ⟨h1, -⟩ := mem_Gr hp
      rcases h1 with h1 | h1
      · simp only at h1; subst h1; simp at hpre
      · simp only at h1; subst h1; exact hp
  · rintro ⟨s, t⟩ hp t' ht' hpre
    obtain ⟨-, k, -, -, h2⟩ := mem_Gr hp
    simp only at h2; subst h2
    rcases mem_vertices_St.1 ht' with rfl | ⟨j', -, rfl⟩
    · simp at hpre
    · simp only at hpre
      have e : [k] = [j'] := hpre.eq_of_length rfl
      rw [← e]; exact hp

/-- **Lower bound.** `T_a` pairwise incomparable admissible sets of `(L₂, St_a)`, all of
size `a` (the paper's level `a + 2`). -/
theorem level_L2_St (a : Nat) : ∃ L : List Tree.Shuffle, L.length = T a ∧
    (∀ A ∈ L, Tree.Admissible Tree.L2 (Tree.St a) A ∧ A.Nodup ∧ A.length = a) ∧
    L.Pairwise Tree.Incomp := by
  refine ⟨((cubeList 2 a).filter (fun y => decide (vsum y = a))).map (Gr 0), ?_, ?_, ?_⟩
  · rw [List.length_map, card_level_cube]; rfl
  · intro A hA
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hA
    rw [List.mem_filter, mem_cubeList, decide_eq_true_eq] at hy
    refine ⟨admissible_Gr hy.1, nodup_Gr, ?_⟩
    have := length_Gr (j := 0) hy.1.2
    rw [hy.2, hy.1.1] at this; omega
  · rw [List.pairwise_map]
    refine ((nodup_cubeList 2 a).filter _).imp_of_mem ?_
    intro y y' hy hy' hne
    rw [List.mem_filter, mem_cubeList, decide_eq_true_eq] at hy hy'
    have key : ∀ {u u' : List Nat}, inCube 2 a u → vsum u = a → inCube 2 a u' → vsum u' = a →
        (∀ p ∈ Gr 0 u, p ∈ Gr 0 u') → u = u' := by
      intro u u' hu su hu' su' hsub
      have := vle_of_subset (a := a) hsub
      rw [F_Gr hu, F_Gr hu'] at this
      exact (eq_of_vle_of_vsum (vle_cons.1 this).2 (by omega)).symm
    exact ⟨fun h => hne (key hy.1 hy.2 hy'.1 hy'.2 h),
      fun h => hne (key hy'.1 hy'.2 hy.1 hy.2 h).symm⟩

/-! ### `lema:coordestrellas` for `m = 2`: `F` is an order-reversing bijection onto `M_{2,a}` -/

theorem Gr_all_le_one : ∀ {y : List Nat} {j k : Nat}, (∀ v ∈ y, v ≤ 1) → j ≤ k → k < j + y.length →
    ([], [k]) ∈ Gr j y
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | v :: y, j, k, h, h1, h2 => by
    by_cases hk : k = j
    · subst hk; rw [mem_Gr_head]; exact Or.inl ⟨rfl, h v (List.mem_cons_self ..)⟩
    · have hne : ([k] : List Nat) ≠ [j] := by simp; omega
      rw [mem_Gr_tail hne]
      exact Gr_all_le_one (fun w hw => h w (List.mem_cons_of_mem _ hw)) (by omega)
        (by simp only [List.length_cons] at h2; omega)

theorem Gr_all_zero : ∀ {y : List Nat} {j k : Nat}, (∀ v ∈ y, v = 0) → j ≤ k → k < j + y.length →
    ([0], [k]) ∈ Gr j y
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | v :: y, j, k, h, h1, h2 => by
    by_cases hk : k = j
    · subst hk; rw [mem_Gr_head]; exact Or.inr ⟨rfl, h v (List.mem_cons_self ..)⟩
    · have hne : ([k] : List Nat) ≠ [j] := by simp; omega
      rw [mem_Gr_tail hne]
      exact Gr_all_zero (fun w hw => h w (List.mem_cons_of_mem _ hw)) (by omega)
        (by simp only [List.length_cons] at h2; omega)

/-- The admissible set with coordinates `z = (r, x) ∈ M_{2,a}`. -/
def Gfull : List Nat → Tree.Shuffle
  | [] => []
  | r :: x => (if r ≤ 1 then [([], [])] else []) ++ ((if r = 0 then [([0], [])] else []) ++ Gr 0 x)

theorem mem_Gfull {r : Nat} {x : List Nat} {s t : List Nat} :
    (s, t) ∈ Gfull (r :: x) ↔ (t = [] ∧ ((s = [] ∧ r ≤ 1) ∨ (s = [0] ∧ r = 0))) ∨ (s, t) ∈ Gr 0 x := by
  simp only [Gfull, List.mem_append]
  constructor
  · rintro (h | h | h)
    · split at h
      · simp at h; exact Or.inl ⟨h.2, Or.inl ⟨h.1, by omega⟩⟩
      · simp at h
    · split at h
      · simp at h; exact Or.inl ⟨h.2, Or.inr ⟨h.1, by omega⟩⟩
      · simp at h
    · exact Or.inr h
  · rintro (⟨rfl, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩ | h)
    · exact Or.inl (by simp [hr])
    · exact Or.inr (Or.inl (by simp [hr]))
    · exact Or.inr (Or.inr h)

theorem F_Gfull {a : Nat} {z : List Nat} (hz : MemM a z) : F a (Gfull z) = z := by
  obtain ⟨r, x, rfl, hr, hx⟩ := memM_elim hz
  have hc : ∀ k : Nat, cnt (Gfull (r :: x)) [k] = cnt (Gr 0 x) [k] := by
    intro k; unfold cnt
    have e : ∀ s, (s, [k]) ∈ Gfull (r :: x) ↔ (s, [k]) ∈ Gr 0 x := by
      intro s; rw [mem_Gfull]; simp
    simp only [e]
  unfold F
  rw [Fx_congr (fun k _ => hc k), ← hx.1, Fx_Gr (fun v hv => Nat.le_trans (hx.2 v hv) hr)]
  congr 1
  have e1 : ([], []) ∈ Gfull (r :: x) ↔ r ≤ 1 := by
    rw [mem_Gfull]
    constructor
    · rintro (⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩ | h)
      · exact h
      · simp at h
      · obtain ⟨-, k, -, -, e⟩ := mem_Gr h; simp at e
    · exact fun h => Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩
  have e2 : ([0], []) ∈ Gfull (r :: x) ↔ r = 0 := by
    rw [mem_Gfull]
    constructor
    · rintro (⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ | h)
      · simp at h
      · exact h
      · obtain ⟨-, k, -, -, e⟩ := mem_Gr h; simp at e
    · exact fun h => Or.inl ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  unfold cnt; simp only [e1, e2]
  split <;> split <;> omega

theorem admissible_Gfull {a : Nat} {z : List Nat} (hz : MemM a z) :
    Tree.Admissible Tree.L2 (Tree.St a) (Gfull z) := by
  obtain ⟨r, x, rfl, hr, hx⟩ := memM_elim hz
  have hx2 : inCube 2 a x := inCube_mono hr hx
  have hG := admissible_Gr hx2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ hp
    rcases mem_Gfull.1 hp with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | h
    · exact ⟨mem_vertices_L2.2 (Or.inl rfl), mem_vertices_St.2 (Or.inl rfl)⟩
    · exact ⟨mem_vertices_L2.2 (Or.inr rfl), mem_vertices_St.2 (Or.inl rfl)⟩
    · exact hG.sub _ h
  · rintro ⟨s, t⟩ hp s' hs' hpre
    rcases mem_Gfull.1 hp with ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | h
    · simp only at hpre; rw [List.prefix_nil.1 hpre]; exact hp
    · rcases mem_vertices_L2.1 hs' with rfl | rfl
      · exact mem_Gfull.2 (Or.inl ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩)
      · exact hp
    · exact mem_Gfull.2 (Or.inr (hG.down _ h s' hs' hpre))
  · rintro ⟨s, t⟩ hp t' ht' hpre
    rcases mem_Gfull.1 hp with ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | h
    · rcases mem_vertices_St.1 ht' with rfl | ⟨j, hj, rfl⟩
      · exact hp
      · refine mem_Gfull.2 (Or.inr (Gr_all_le_one ?_ (Nat.zero_le _) (by rw [hx.1]; omega)))
        exact fun v hv => Nat.le_trans (hx.2 v hv) h
    · rcases mem_vertices_St.1 ht' with rfl | ⟨j, hj, rfl⟩
      · exact hp
      · refine mem_Gfull.2 (Or.inr (Gr_all_zero ?_ (Nat.zero_le _) (by rw [hx.1]; omega)))
        exact fun v hv => by have := hx.2 v hv; omega
    · exact mem_Gfull.2 (Or.inr (hG.up _ h t' ht' hpre))

/-- **`lema:coordestrellas` (i), `m = 2`.** `A ↦ F A` maps the admissible sets of `(L₂, St_a)`
onto `M_{2,a}` and `F A ≤ F B ↔ B ⊆ A` (the admissible sets are the complements of the paper's
ideals, so this is the isomorphism `J(P_{L₂,St_a}) ≅ M_{2,a}`). -/
theorem coord_L2_St (a : Nat) :
    (∀ A, Tree.Admissible Tree.L2 (Tree.St a) A → MemM a (F a A)) ∧
    (∀ A B, Tree.Admissible Tree.L2 (Tree.St a) A → Tree.Admissible Tree.L2 (Tree.St a) B →
      (vle (F a A) (F a B) ↔ ∀ p ∈ B, p ∈ A)) ∧
    (∀ z, MemM a z → ∃ A, Tree.Admissible Tree.L2 (Tree.St a) A ∧ F a A = z) :=
  ⟨fun _ hA => memM_F hA, fun _ _ hA hB => ⟨subset_of_vle hA hB, vle_of_subset⟩,
    fun z hz => ⟨Gfull z, admissible_Gfull hz, F_Gfull hz⟩⟩

/-! ### Rank-unimodality of `M_{2,a}` -/

/-- Level `k` of `M_{2,a}`. -/
def levelM (a k : Nat) : List (List Nat) := (mList a).filter fun z => decide (vsum z = k)

theorem nodup_mList (a : Nat) : (mList a).Nodup := by
  have hm : ∀ (c : Nat) (l : List (List Nat)), l.Nodup → (l.map (c :: ·)).Nodup :=
    fun c l hl => by
      rw [List.Nodup, List.pairwise_map]; exact hl.imp fun h e => h (List.cons.inj e).2
  have hd : ∀ (c c' : Nat) (l l' : List (List Nat)), c ≠ c' →
      ∀ u ∈ l.map (c :: ·), ∀ v ∈ l'.map (c' :: ·), u ≠ v := by
    intro c c' l l' hc u hu v hv e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv
    exact hc (List.cons.inj e).1
  unfold mList
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hm _ _ (nodup_cubeList 0 a), hm _ _ (nodup_cubeList 1 a), hd _ _ _ _ (by omega)⟩,
    hm _ _ (nodup_cubeList 2 a), ?_⟩
  intro u hu v hv
  rcases List.mem_append.1 hu with hu | hu
  · exact hd 0 2 _ _ (by omega) u hu v hv
  · exact hd 1 2 _ _ (by omega) u hu v hv

theorem mem_levelM {a k : Nat} {z : List Nat} : z ∈ levelM a k ↔ MemM a z ∧ vsum z = k := by
  unfold levelM
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨memM_of_mem_mList h.1, h.2⟩, fun h => ⟨mem_mList h.1, h.2⟩⟩

theorem levelM_le_of_matchUp {a k : Nat} {f : List Nat → List Nat}
    (hf : MatchUp (MemM a) vsum vle k f) : (levelM a k).length ≤ (levelM a (k + 1)).length := by
  have hnd : ((levelM a k).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine ((nodup_mList a).filter _).imp_of_mem ?_
    intro z z' hz hz' hne e
    rw [← levelM, mem_levelM] at hz hz'
    exact hne (hf.2 z z' hz.1 hz.2 hz'.1 hz'.2 e)
  have := Tree.length_le_of_nodup_subset hnd (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    rw [mem_levelM] at hz ⊢
    have := hf.1 z hz.1 hz.2
    exact ⟨this.1, this.2.1⟩)
  rwa [List.length_map] at this

theorem levelM_le_of_matchDown {a k : Nat} {f : List Nat → List Nat}
    (hf : MatchDown (MemM a) vsum vle k f) : (levelM a (k + 1)).length ≤ (levelM a k).length := by
  have hnd : ((levelM a (k + 1)).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine ((nodup_mList a).filter _).imp_of_mem ?_
    intro z z' hz hz' hne e
    rw [← levelM, mem_levelM] at hz hz'
    exact hne (hf.2 z z' hz.1 hz.2 hz'.1 hz'.2 e)
  have := Tree.length_le_of_nodup_subset hnd (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    rw [mem_levelM] at hz ⊢
    have := hf.1 z hz.1 hz.2
    exact ⟨this.1, this.2.1⟩)
  rwa [List.length_map] at this

/-- `{2} × [0,2]^a_a`. -/
def topList (a : Nat) : List (List Nat) :=
  ((cubeList 2 a).filter (fun y => decide (vsum y = a))).map (2 :: ·)

theorem length_levelM_top (a : Nat) : (levelM a (a + 2)).length = T a := by
  have hN : (topList a).Nodup := by
    unfold topList
    rw [List.Nodup, List.pairwise_map]
    exact ((nodup_cubeList 2 a).filter _).imp fun h e => h (List.cons.inj e).2
  have hlen : (topList a).length = T a := by
    unfold topList; rw [List.length_map, card_level_cube]; rfl
  have hl : (levelM a (a + 2)).Nodup := by unfold levelM; exact (nodup_mList a).filter _
  have h1 := Tree.length_le_of_nodup_subset hl
    (fun z hz => level_top (mem_levelM.1 hz).1 (mem_levelM.1 hz).2)
  have h2 := Tree.length_le_of_nodup_subset hN (M := levelM a (a + 2)) (fun z hz => by
    unfold topList at hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_filter, mem_cubeList, decide_eq_true_eq] at hy
    rw [mem_levelM]
    exact ⟨⟨by omega, hy.1⟩, by simp only [vsum]; omega⟩)
  change _ ≤ (topList a).length at h1
  omega

/-- **`teo:L2estrella`, unimodality.** For `a ≥ 2` the levels of `M_{2,a}` grow up to level
`a + 2`, which has `T_a` elements, and decrease afterwards. -/
theorem unimodal_M (a : Nat) (ha : 2 ≤ a) :
    (∀ k < a + 2, (levelM a k).length ≤ (levelM a (k + 1)).length) ∧
    (∀ k, a + 2 ≤ k → (levelM a (k + 1)).length ≤ (levelM a k).length) ∧
    (levelM a (a + 2)).length = T a := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, length_levelM_top a⟩
  · obtain ⟨f, hf⟩ := matchUp_M a ha k hk; exact levelM_le_of_matchUp hf
  · obtain ⟨f, hf⟩ := matchDown_M a k hk; exact levelM_le_of_matchDown hf

/-- **`teo:L2estrella` (`a ≥ 2`).** The pair `(L₂, St_a)` is Sperner, of width the central
trinomial coefficient `T_a`: there are `T_a` pairwise incomparable admissible sets (all of
size `a`, i.e. one level), and no family of pairwise incomparable admissible sets is larger. -/
theorem sperner_L2_St (a : Nat) (ha : 2 ≤ a) :
    (∃ L : List Tree.Shuffle, L.length = T a ∧
        (∀ A ∈ L, Tree.Admissible Tree.L2 (Tree.St a) A ∧ A.Nodup ∧ A.length = a) ∧
        L.Pairwise Tree.Incomp) ∧
    (∀ L : List Tree.Shuffle, (∀ A ∈ L, Tree.Admissible Tree.L2 (Tree.St a) A) →
        L.Pairwise Tree.Incomp → L.length ≤ T a) :=
  ⟨level_L2_St a, antichain_L2_St a ha⟩

/-- `(St₁, St_a)`: the same statement, since `St₁ = L₂`. -/
theorem sperner_St1_St (a : Nat) (ha : 2 ≤ a) :
    (∃ L : List Tree.Shuffle, L.length = T a ∧
        (∀ A ∈ L, Tree.Admissible (Tree.St 1) (Tree.St a) A ∧ A.Nodup ∧ A.length = a) ∧
        L.Pairwise Tree.Incomp) ∧
    (∀ L : List Tree.Shuffle, (∀ A ∈ L, Tree.Admissible (Tree.St 1) (Tree.St a) A) →
        L.Pairwise Tree.Incomp → L.length ≤ T a) :=
  sperner_L2_St a ha

/-! ### `a = 1`: `(L₂, St₁) = (L₂, L₂)`, the lattice `L(2,2)`, of width `2` -/

def level_L2_St1 : List Tree.Shuffle := [[([], []), ([], [0])], [([], [0]), ([0], [0])]]

def chains_L2_St1 : List (List (List (List Bool))) := [
  [[[false, false], [false, false]], [[false, true], [false, false]],
   [[true, true], [false, false]], [[true, true], [false, true]], [[true, true], [true, true]]],
  [[[false, true], [false, true]]]]

theorem sperner_L2_St1 :
    (∃ L : List Tree.Shuffle, L.length = 2 ∧
        (∀ A ∈ L, Tree.Admissible Tree.L2 (Tree.St 1) A ∧ A.Nodup ∧ A.length = 2) ∧
        L.Pairwise Tree.Incomp) ∧
    (∀ L : List Tree.Shuffle, (∀ A ∈ L, Tree.Admissible Tree.L2 (Tree.St 1) A) →
        L.Pairwise Tree.Incomp → L.length ≤ 2) := by
  have hSt : Tree.St 1 = Tree.L2 := rfl
  rw [hSt]
  refine ⟨⟨level_L2_St1, ?_⟩, ?_⟩
  · unfold Tree.Admissible; rw [Tree.vertices_L2]; decide +kernel
  · intro L hL hinc
    have h : Tree.chainsOK [[], [0]] [[], [0]] chains_L2_St1 = true := by decide +kernel
    rw [← Tree.vertices_L2] at h
    exact Tree.antichain_bound_of_chains h L hL hinc

end StarsGen
