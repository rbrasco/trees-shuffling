import Shuffle.Chains2
import ShuffleCorrelationFull

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Rows and columns of products of posets: `X^op × Q`, trees, and `obs:correlacion2b`
(Lean 4 core, no Mathlib)

Self-contained (no imports). Two blocks are **copied literally**:
* `ShuffleCorrelationFull.lean` (namespace `ShuffleCorrelationFull`), everything after its
  header comment, with its examples: `lin`, `Om`, `prodRel`, `correlacion2disc`,
  **`correlacion2`** (`e(X)^m e(Q)^n (nm)! ≤ e(X×Q) (m!)^n (n!)^m`), …;
* from `ShuffleChains2.lean` (namespace `ShuffleSemantics.Tree`): its `ShuffleSemantics`
  block up to section A (trees, vertices as root paths, cells, the recursive count
  `linExtCount`, the paper's `e(S,T)`, …),
  sections `Abstract` and `Abstract2` (the abstract count `ext r xs` of linear extensions,
  `ext_perm`, …), section B up to `linExtCount_eq_ext : linExtCount S T = ext Qr (cells S T)`,
  and from section `Abstract4` `del_append_left`, `ext_append_indep` (disjoint unions).
Everything in namespace `ShuffleCorrelationTrees` (after the heading "New material") is new.

New (no `sorry`; axioms only `propext`, `Classical.choice`, `Quot.sound`; `native_decide`
only in `example`s):
* §1 `opRel r` (the opposite relation); **`lin_op : e(X^op) = e(X)`** (reversal
  `f ↦ p-1-f`); `prodRel_op : (X × Q)^op = X^op × Q^op`, `lin_prodRel_op :
  e(X^op × Q) = e(X × Q^op)`; **`correlacion2_op`**: `e(X)^m e(Q)^n (nm)! ≤ e(X^op × Q)
  (m!)^n (n!)^m`.
* §2 the bridge between the two counts: `lin_split` (first-element decomposition of
  `lin`: `e(R on {0..p}) = ∑_{i minimal} e(R on {0..p} ∖ {i})`), **`ext_eq_lin`**: for a list
  `xs` without repetitions, `ext r xs = lin (r pulled back to positions) |xs|`.
* §3 trees: `relV S` (the order of `V(S)`, root at the bottom, on the positions of
  `vertices S`); **`linExtCount_eq_lin : e(S,T) = e(V(S)^op × V(T))`** (`prodRel n_T`,
  the paper's orientation `P_{S,T}`), **`linExtCount_C_eq_lin : e(S,C) = e(V(S))`**, and
  **`correlacion_trees`** (cor:correlacion, second form):
  `e(S,C)^{n_T} e(T,C)^{n_S} (n_S n_T)! ≤ e(S,T) (n_S!)^{n_T} (n_T!)^{n_S}`.
* §4 obs:correlacion2b: (i) equality for `m = 1` and `n = 1` (`correlacion2_m_one`,
  `correlacion2_n_one`); the symmetry `lin_prodRel_swap : e(X × Q) = e(Q × X)`;
  (iv) equality when `X` or `Q` is an antichain (`correlacion2_antichain_X`,
  `correlacion2_antichain_Q`, from `lin_copies : e(A_n × Q) (m!)^n = (nm)! e(Q)^n`).

**Not formalised**: the first form of cor:correlacion (hook products; it follows from the
second and the hook formula `hook_formula` of `ShuffleChains2.lean`, not copied here);
obs:correlacion2b (i) beyond `m = 1` (the comparison with teo:correlacion needs the
Björner–Wachs inequality), (ii) (log-supermodular measures), (iii) (a conjecture),
and in (iv) the multiplicativity under disjoint sums, the computed minimum `4/3` (only
`L_2 × L_2` is checked, in an example) and the strictness for connected pairs.
-/

set_option linter.deprecated false

section

/-! ## 10. Examples -/

/-- `e(L_2) = 1`, `e(N) = 5`, `e(K_{2,2}) = 4` (`ext_N`, `ext_K22` in
`ShuffleCorrelation2.lean`), `e(L_2 × L_2) = 2`. -/
example : lin relL2 2 = 1 ∧ lin relN 4 = 5 ∧ lin relK22 4 = 4 ∧ lin (prodRel 2 relL2 relL2) 4 = 2 := by
  native_decide

/-- `lema:polorden` for `N`: `ē_s(N) = 0, 1, 6, 10, 5`, and
`Ω_N(K) = C(K,1) + 6 C(K,2) + 10 C(K,3) + 5 C(K,4)` for `K ≤ 4`. -/
example : (List.range 5).map (ebar relN 4) = [0, 1, 6, 10, 5] ∧
    (List.range 5).map (Om relN 4) = [0, 1, 8, 31, 85] := by native_decide

/-- `teo:correlacion2disc` for `X = N`, `Q = L_2`, `K = 3`:
`Ω_N(3)^2 e(L_2)^4 = 961 ≤ 5232 = Ω_{N × L_2}(3) (2!)^4`. -/
example : Om relN 4 3 ^ 2 * lin relL2 2 ^ 4 = 961 ∧
    Om (prodRel 2 relN relL2) (4 * 2) 3 * fact 2 ^ 4 = 5232 := by native_decide

/-- `teo:correlacion2` for `X = N`, `Q = L_2`: `e(N × L_2) (2!)^4 (4!)^2 ≥ 5^2 · 8!`. -/
example : lin relN 4 ^ 2 * lin relL2 2 ^ 4 * fact (4 * 2) ≤
    lin (prodRel 2 relN relL2) (4 * 2) * fact 2 ^ 4 * fact 4 ^ 2 :=
  correlacion2 relN relL2 4 2 (by decide) (by decide)

end
/-! # New material -/

namespace ShuffleCorrelationTrees

open Tree (ext ext_sum ext_nil isMinB isMinB_iff del length_del del_nodup sumList vertices cells pairs linExtCount linExtCount_eq_ext cells_nodup root_mem_vertices vertices_C C)

/-! ## 1. The opposite relation: `e(X^op) = e(X)` and the `X^op × Q` form -/

/-- The opposite relation (`X^op`). -/
def opRel (r : Nat → Nat → Bool) (i j : Nat) : Bool := r j i

/-- `lin` only depends on which maps are order-preserving. -/
theorem lin_congr {R R' : Nat → Nat → Bool} {p : Nat}
    (h : ∀ f : List Nat, f.length = p → (∀ x ∈ f, x < p) → (mono R p f ↔ mono R' p f)) :
    lin R p = lin R' p := by
  unfold lin; apply bsum_congr; intro f hl hx
  apply ind_iff
  exact ⟨fun ⟨a, b⟩ => ⟨(h f hl hx).mp a, b⟩, fun ⟨a, b⟩ => ⟨(h f hl hx).mpr a, b⟩⟩

/-- `lin` only depends on the relation on `{0, …, p-1}`. -/
theorem lin_congr_pt {R R' : Nat → Nat → Bool} {p : Nat}
    (h : ∀ a b, a < p → b < p → R a b = R' a b) : lin R p = lin R' p :=
  lin_congr fun _ _ _ =>
    ⟨fun hm i hi j hj hr => hm i hi j hj ((h i j hi hj).trans hr),
     fun hm i hi j hj hr => hm i hi j hj ((h i j hi hj).symm.trans hr)⟩

theorem lin_op_le (r : Nat → Nat → Bool) (p : Nat) : lin (opRel r) p ≤ lin r p := by
  unfold lin; rw [bsum_ind, bsum_ind]
  have hval : ∀ f : List Nat, (f.length = p ∧ ∀ x ∈ f, x < p) → ∀ i, i < p → nth f i < p :=
    fun f hf i hi => hf.2 _ (nth_mem f i (by omega))
  apply length_le_of_inj (fun f : List Nat => f.map (fun v => p - 1 - v)) _ _ (filt_nodup _ _ _)
  · intro f hf f' hf' e
    have hf := (mem_filt.mp hf).1; have hf' := (mem_filt.mp hf').1
    apply ext_nth f f' (by omega)
    intro i hi
    have e1 : nth (f.map (fun v => p - 1 - v)) i = nth (f'.map (fun v => p - 1 - v)) i := by rw [e]
    rw [nth_map _ f i hi, nth_map _ f' i (by omega)] at e1
    have := hval f hf i (by omega); have := hval f' hf' i (by omega)
    omega
  · intro f hf
    obtain ⟨hf, hm, hinj⟩ := mem_filt.mp hf
    apply mem_filt.mpr
    refine ⟨⟨by simp [hf.1], fun x hx => ?_⟩, fun i hi j hj hr => ?_, fun i hi j hj e => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      have := hf.2 v hv; omega
    · rw [nth_map _ f i (by omega), nth_map _ f j (by omega)]
      have := hm j hj i hi hr; omega
    · rw [nth_map _ f i (by omega), nth_map _ f j (by omega)] at e
      have := hval f hf i hi; have := hval f hf j hj
      exact hinj i hi j hj (by omega)

/-- **`e(X^op) = e(X)`** (reversal `f ↦ p - 1 - f` of the linear extensions). -/
theorem lin_op (r : Nat → Nat → Bool) (p : Nat) : lin (opRel r) p = lin r p :=
  Nat.le_antisymm (lin_op_le r p) (lin_op_le (opRel r) p)

theorem prodRel_op (m : Nat) (rX rQ : Nat → Nat → Bool) :
    opRel (prodRel m rX rQ) = prodRel m (opRel rX) (opRel rQ) := by
  funext i j
  simp only [opRel, prodRel]
  rw [decide_eq_decide.mpr (show j / m = i / m ↔ i / m = j / m from ⟨Eq.symm, Eq.symm⟩),
    decide_eq_decide.mpr (show j % m = i % m ↔ i % m = j % m from ⟨Eq.symm, Eq.symm⟩)]

/-- `(X × Q)^op = X^op × Q^op`, hence `e(X^op × Q) = e(X × Q^op)`. -/
theorem lin_prodRel_op (m p : Nat) (rX rQ : Nat → Nat → Bool) :
    lin (prodRel m (opRel rX) rQ) p = lin (prodRel m rX (opRel rQ)) p := by
  rw [← lin_op (prodRel m rX (opRel rQ)), prodRel_op]; rfl

/-- **Theorem `teo:correlacion2` for `X^op × Q`** (rows ordered by `X^op`, columns by `Q`):
`e(X)^m e(Q)^n (nm)! ≤ e(X^op × Q) (m!)^n (n!)^m`. -/
theorem correlacion2_op (rX rQ : Nat → Nat → Bool) (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    lin rX n ^ m * lin rQ m ^ n * fact (n * m) ≤
      lin (prodRel m (opRel rX) rQ) (n * m) * fact m ^ n * fact n ^ m := by
  have h := correlacion2 (opRel rX) rQ n m hn hm
  rwa [lin_op] at h

/-! ## 2. `ext` (the recursive count of `ShuffleChains2.lean`) equals `lin`

`nthD d l i` is the `i`-th entry of `l` (`d` out of range). The bridge
`ext_eq_lin` says that for a list `xs` without repetitions, `ext r xs` (choose a
minimal first element, recursively) is `lin` of the relation pulled back to the
positions `{0, …, |xs|-1}`. It rests on `lin_split`: a linear extension of
`{0, …, p}` is a minimal element `i` (the one sent to `0`) followed by a linear
extension of the rest, re-indexed by `skip i`. -/

def nthD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthD d xs n

/-- `skip i : {0, …, p-1} → {0, …, p} ∖ {i}` (increasing). -/
def skip (i k : Nat) : Nat := if k < i then k else k + 1

/-- Its inverse on `{0, …, p} ∖ {i}`. -/
def unskip (i j : Nat) : Nat := if j < i then j else j - 1

theorem skip_ne (i k : Nat) : skip i k ≠ i := by unfold skip; split <;> omega

theorem skip_lt (i : Nat) {k p : Nat} (hk : k < p) : skip i k < p + 1 := by unfold skip; split <;> omega

theorem unskip_skip (i k : Nat) : unskip i (skip i k) = k := by
  unfold skip unskip; split <;> (try split) <;> omega

theorem skip_unskip {i j : Nat} (h : j ≠ i) : skip i (unskip i j) = j := by
  unfold skip unskip; split <;> (try split) <;> omega

theorem unskip_lt {i j p : Nat} (h : j ≠ i) (hi : i < p + 1) (hj : j < p + 1) : unskip i j < p := by
  unfold unskip; split <;> omega

theorem skip_inj {i a b : Nat} (h : skip i a = skip i b) : a = b := by
  have := congrArg (unskip i) h; rwa [unskip_skip, unskip_skip] at this

section Bridge
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem nthD_mem (d : α) : ∀ (l : List α) (i : Nat), i < l.length → nthD d l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, h => List.mem_cons_of_mem _ (nthD_mem d xs i (by simp at h; omega))

theorem mem_nthD (d : α) : ∀ (l : List α) (x : α), x ∈ l → ∃ i, i < l.length ∧ nthD d l i = x
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with e | e
    · exact ⟨0, by simp, e.symm⟩
    · obtain ⟨i, hi, hx⟩ := mem_nthD d ys x e
      exact ⟨i + 1, by simp; omega, hx⟩

theorem nthD_inj (d : α) : ∀ (l : List α), l.Nodup → ∀ i j, i < l.length → j < l.length →
    nthD d l i = nthD d l j → i = j
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | y :: ys, hnd, i, j, hi, hj, e => by
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    match i, j with
    | 0, 0 => rfl
    | 0, j + 1 =>
      exfalso; apply hy; simp only [nthD] at e; rw [e]; exact nthD_mem d ys j (by simp at hj; omega)
    | i + 1, 0 =>
      exfalso; apply hy; simp only [nthD] at e; rw [← e]; exact nthD_mem d ys i (by simp at hi; omega)
    | i + 1, j + 1 =>
      simp only [nthD] at e
      have := nthD_inj d ys hys i j (by simp at hi; omega) (by simp at hj; omega) e
      omega

theorem nthD_map {β : Type} (d : α) (d' : β) (g : α → β) :
    ∀ (l : List α) (i : Nat), i < l.length → nthD d' (l.map g) i = g (nthD d l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => nthD_map d d' g xs i (by simp at h; omega)

theorem nthD_append_lt (d : α) : ∀ (l1 l2 : List α) (i : Nat), i < l1.length →
    nthD d (l1 ++ l2) i = nthD d l1 i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, l2, i + 1, h => nthD_append_lt d xs l2 i (by simp at h; omega)

theorem nthD_append_len (d : α) : ∀ (l1 l2 : List α) (i : Nat),
    nthD d (l1 ++ l2) (l1.length + i) = nthD d l2 i
  | [], _, i => by simp
  | _ :: xs, l2, i => by
    rw [List.length_cons, Nat.add_right_comm]; exact nthD_append_len d xs l2 i

/-- Deleting the `i`-th entry of a list without repetitions re-indexes it by `skip i`. -/
theorem nthD_del (d : α) : ∀ (l : List α), l.Nodup → ∀ i, i < l.length → ∀ k,
    nthD d (del (nthD d l i) l) k = nthD d l (skip i k)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | y :: ys, hnd, i, hi, k => by
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    match i with
    | 0 =>
      have h1 : del y (y :: ys) = ys := by
        simp only [del, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr fun c hc => by
          simp only [decide_eq_true_eq]; intro e; subst e; exact hy hc
      simp only [nthD]; rw [h1]
      simp [skip, nthD]
    | i + 1 =>
      have hx : nthD d ys i ∈ ys := nthD_mem d ys i (by simp at hi; omega)
      have hne : y ≠ nthD d ys i := fun e => hy (e ▸ hx)
      have h1 : del (nthD d ys i) (y :: ys) = y :: del (nthD d ys i) ys := by
        simp [del, hne]
      simp only [nthD]; rw [h1]
      match k with
      | 0 => simp [skip, nthD]
      | k + 1 =>
        have hs : skip (i + 1) (k + 1) = skip i k + 1 := by unfold skip; split <;> (try split) <;> omega
        rw [hs]; simp only [nthD]
        exact nthD_del d ys hys i (by simp at hi; omega) k

theorem sumTo_shift (f : Nat → Nat) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun i => f (i + 1)) n
  | 0 => by simp [sumTo]
  | n + 1 => by
    rw [sumTo, sumTo_shift f n, sumTo, Nat.add_assoc]

theorem sumList_map_nthD (d : α) (h : α → Nat) : ∀ (l : List α),
    sumList (l.map h) = sumTo (fun i => h (nthD d l i)) l.length
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, sumList, sumList_map_nthD d h l, List.length_cons, sumTo_shift]
    rfl

end Bridge

/-- `lin R 0 = 1`. -/
theorem lin_zero (R : Nat → Nat → Bool) : lin R 0 = 1 := by
  unfold lin bsum
  exact ind_pos ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- Exactly one `i < n` satisfies `P`. -/
theorem sumTo_ind_one (P : Nat → Prop) [DecidablePred P] (n i0 : Nat) (hi0 : i0 < n) (h0 : P i0)
    (huniq : ∀ i, i < n → P i → i = i0) : sumTo (fun i => ind (P i)) n = 1 := by
  rw [sumTo_congr n (g := fun t => (fun _ => 1) t * if i0 = t then 1 else 0) (fun t ht => ?_)]
  · exact sumTo_single (fun _ => 1) n hi0
  · by_cases e : i0 = t
    · subst e; simp [ind_pos h0]
    · rw [if_neg e, ind_neg (fun h => e (huniq t ht h).symm)]; rfl

/-- The linear extensions of `{0, …, p}` with `i` first, for `i` minimal, are those of the rest. -/
theorem count_first (R : Nat → Nat → Bool) (p i : Nat) (hi : i < p + 1)
    (hm : ∀ j, j < p + 1 → j ≠ i → R j i = false) :
    bsum (p + 1) (p + 1) (fun f => ind (mono R (p + 1) f ∧ injOn (p + 1) f ∧ nth f i = 0)) =
      lin (fun a b => R (skip i a) (skip i b)) p := by
  unfold lin; rw [bsum_ind, bsum_ind]
  apply Nat.le_antisymm
  · apply length_le_of_inj (fun f : List Nat => tab (fun k => nth f (skip i k) - 1) p) _ _
      (filt_nodup _ _ _)
    · intro f hf f' hf' e
      obtain ⟨hf, _, hinj, h0⟩ := mem_filt.mp hf
      obtain ⟨hf', _, hinj', h0'⟩ := mem_filt.mp hf'
      apply ext_nth f f' (by omega)
      intro j hj
      by_cases hji : j = i
      · rw [hji, h0, h0']
      · have hk := unskip_lt hji hi (by omega)
        have e1 : nth (tab (fun k => nth f (skip i k) - 1) p) (unskip i j) =
            nth (tab (fun k => nth f' (skip i k) - 1) p) (unskip i j) := by rw [e]
        rw [nth_tab p _ _ hk, nth_tab p _ _ hk, skip_unskip hji] at e1
        have n1 : nth f j ≠ 0 := fun e0 => hji (hinj j (by omega) i hi (by rw [e0, h0]))
        have n2 : nth f' j ≠ 0 := fun e0 => hji (hinj' j (by omega) i hi (by rw [e0, h0']))
        omega
    · intro f hf
      obtain ⟨hf, hmo, hinj, h0⟩ := mem_filt.mp hf
      have hv : ∀ j, j < p + 1 → nth f j < p + 1 := fun j hj => hf.2 _ (nth_mem f j (by omega))
      have hnz : ∀ k, k < p → nth f (skip i k) ≠ 0 := fun k hk e0 =>
        skip_ne i k (hinj _ (skip_lt i hk) i hi (by rw [e0, h0]))
      apply mem_filt.mpr
      refine ⟨⟨length_tab p _, fun x hx => ?_⟩, fun a ha b hb hr => ?_, fun a ha b hb e => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := mem_tab p _ x hx
        have := hv _ (skip_lt i hk); omega
      · rw [nth_tab p _ _ ha, nth_tab p _ _ hb]
        have := hmo _ (skip_lt i ha) _ (skip_lt i hb) hr; omega
      · rw [nth_tab p _ _ ha, nth_tab p _ _ hb] at e
        have := hnz a ha; have := hnz b hb
        exact skip_inj (hinj _ (skip_lt i ha) _ (skip_lt i hb) (by omega))
  · apply length_le_of_inj
      (fun g : List Nat => tab (fun j => if j = i then 0 else nth g (unskip i j) + 1) (p + 1)) _ _
      (filt_nodup _ _ _)
    · intro g hg g' hg' e
      obtain ⟨hg, _⟩ := mem_filt.mp hg
      obtain ⟨hg', _⟩ := mem_filt.mp hg'
      apply ext_nth g g' (by omega)
      intro k hk
      have e1 : nth (tab (fun j => if j = i then 0 else nth g (unskip i j) + 1) (p + 1)) (skip i k) =
          nth (tab (fun j => if j = i then 0 else nth g' (unskip i j) + 1) (p + 1)) (skip i k) := by
        rw [e]
      rw [nth_tab _ _ _ (skip_lt i (by omega)), nth_tab _ _ _ (skip_lt i (by omega)),
        if_neg (skip_ne i k), if_neg (skip_ne i k), unskip_skip] at e1
      omega
    · intro g hg
      obtain ⟨hg, hmo, hinj⟩ := mem_filt.mp hg
      have hv : ∀ k, k < p → nth g k < p := fun k hk => hg.2 _ (nth_mem g k (by omega))
      have hval : ∀ j, j < p + 1 →
          nth (tab (fun j => if j = i then 0 else nth g (unskip i j) + 1) (p + 1)) j =
            if j = i then 0 else nth g (unskip i j) + 1 := fun j hj => nth_tab _ _ _ hj
      apply mem_filt.mpr
      refine ⟨⟨length_tab _ _, fun x hx => ?_⟩, fun a ha b hb hr => ?_, fun a ha b hb e => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := mem_tab _ _ x hx
        by_cases hji : j = i
        · rw [if_pos hji]; omega
        · rw [if_neg hji]; have := hv _ (unskip_lt hji hi hj); omega
      · rw [hval a ha, hval b hb]
        by_cases hai : a = i
        · rw [if_pos hai]; exact Nat.zero_le _
        · by_cases hbi : b = i
          · subst hbi; rw [hm a ha hai] at hr; exact absurd hr (by decide)
          · rw [if_neg hai, if_neg hbi]
            have := hmo _ (unskip_lt hai hi ha) _ (unskip_lt hbi hi hb)
              (by show R _ _ = true; rw [skip_unskip hai, skip_unskip hbi]; exact hr)
            omega
      · rw [hval a ha, hval b hb] at e
        by_cases hai : a = i
        · by_cases hbi : b = i
          · rw [hai, hbi]
          · rw [if_pos hai, if_neg hbi] at e; omega
        · by_cases hbi : b = i
          · rw [if_neg hai, if_pos hbi] at e; omega
          · rw [if_neg hai, if_neg hbi] at e
            have := hinj _ (unskip_lt hai hi ha) _ (unskip_lt hbi hi hb) (by omega)
            rw [← skip_unskip hai, ← skip_unskip hbi, this]
      · rw [hval i hi, if_pos rfl]

/-- **First-element decomposition**: `e(R on {0, …, p}) = ∑_{i minimal} e(R on {0, …, p} ∖ {i})`. -/
theorem lin_split (R : Nat → Nat → Bool) (p : Nat) :
    lin R (p + 1) = sumTo (fun i => if (∀ j, j < p + 1 → j ≠ i → R j i = false) then
      lin (fun a b => R (skip i a) (skip i b)) p else 0) (p + 1) := by
  have step1 : lin R (p + 1) = bsum (p + 1) (p + 1) (fun f => sumTo (fun i =>
      ind (mono R (p + 1) f ∧ injOn (p + 1) f ∧ nth f i = 0)) (p + 1)) := by
    unfold lin; apply bsum_congr; intro f hl hx
    by_cases hA : mono R (p + 1) f ∧ injOn (p + 1) f
    · rw [ind_pos hA]
      have hv : ∀ j, j < p + 1 → nth f j < p + 1 := fun j hj => hx _ (nth_mem f j (by omega))
      obtain ⟨i0, hi0, h0⟩ := pigeon (p + 1) (nth f) hv (fun a b ha hb e => hA.2 a ha b hb e) 0
        (by omega)
      exact (sumTo_ind_one _ (p + 1) i0 hi0 ⟨hA.1, hA.2, h0⟩
        (fun i hi h => hA.2 i hi i0 hi0 (by rw [h.2.2, h0]))).symm
    · rw [ind_neg hA]
      exact (sumTo_zero _ _ (fun i _ => ind_neg (fun h => hA ⟨h.1, h.2.1⟩))).symm
  rw [step1, bsum_sumTo]
  apply sumTo_congr; intro i hi
  by_cases hm : ∀ j, j < p + 1 → j ≠ i → R j i = false
  · rw [if_pos hm]; exact count_first R p i hi hm
  · rw [if_neg hm]
    refine Eq.trans (bsum_congr _ (fun f _ _ => ?_)) (bsum_zero _ _)
    apply ind_neg; rintro ⟨hmo, hinj, h0⟩
    apply hm; intro j hj hji
    cases hR : R j i
    · rfl
    · have := hmo j hj i hi hR
      rw [h0] at this
      exact absurd (hinj j hj i hi (by omega)) hji

/-- **`ext = lin`**: for a list `xs` without repetitions, the recursive count `ext r xs` of
`ShuffleChains2.lean` is the number of linear extensions of `r` pulled back to the positions. -/
theorem ext_eq_lin {α : Type} [DecidableEq α] (r : α → α → Bool) (d : α) : ∀ p (xs : List α),
    xs.length = p → xs.Nodup → ext r xs = lin (fun i j => r (nthD d xs i) (nthD d xs j)) p
  | 0, xs, hl, _ => by
    rw [List.length_eq_zero_iff.mp hl, ext_nil, lin_zero]
  | p + 1, xs, hl, hnd => by
    have hne : xs ≠ [] := fun e => by rw [e] at hl; simp at hl
    rw [ext_sum r hne, sumList_map_nthD d _ xs, hl, lin_split]
    apply sumTo_congr; intro i hi
    have hx : nthD d xs i ∈ xs := nthD_mem d xs i (by omega)
    have hmin : isMinB r xs (nthD d xs i) = true ↔
        ∀ j, j < p + 1 → j ≠ i → r (nthD d xs j) (nthD d xs i) = false := by
      rw [isMinB_iff]
      constructor
      · intro h j hj hji
        exact h _ (nthD_mem d xs j (by omega))
          (fun e => hji (nthD_inj d xs hnd j i (by omega) (by omega) e))
      · intro h y hy hne
        obtain ⟨j, hj, rfl⟩ := mem_nthD d xs y hy
        exact h j (by omega) (fun e => hne (by rw [e]))
    by_cases hm : ∀ j, j < p + 1 → j ≠ i → r (nthD d xs j) (nthD d xs i) = false
    · rw [if_pos (hmin.mpr hm), if_pos hm]
      have hlen : (del (nthD d xs i) xs).length = p := by
        have := length_del hnd hx; omega
      rw [ext_eq_lin r d p _ hlen (del_nodup _ hnd)]
      apply lin_congr_pt; intro a b _ _
      rw [nthD_del d xs hnd i (by omega), nthD_del d xs hnd i (by omega)]
    · rw [if_neg (fun h => hm (hmin.mp h)), if_neg hm]

/-! ## 3. Trees: `e(S,T) = e(V(S)^op × V(T))` and the second form of `cor:correlacion`

`V(S)` is encoded on `{0, …, n_S - 1}` through the vertex list `vertices S` of
`ShuffleChains2.lean` (root paths; `v ≤ w` iff `v` is a prefix of `w`, the root at the
bottom): `relV S i j` says that the `i`-th vertex is below the `j`-th one. The cells
`V(S) × V(T)` are listed by `pairs` in the order `(a, b) ↦ a n_T + b`, which is the
indexing of `prodRel n_T`. -/

/-- The order of `V(S)` on the positions `{0, …, n_S - 1}` of `vertices S`. -/
def relV (S : _root_.Tree) (i j : Nat) : Bool :=
  decide (nthD [] (vertices S) i <+: nthD [] (vertices S) j)

theorem length_pairs (ts : List (List Nat)) : ∀ ss : List (List Nat),
    (pairs ss ts).length = ss.length * ts.length
  | [] => by simp [pairs]
  | s :: ss => by
    rw [pairs, List.length_append, List.length_map, length_pairs ts ss, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem nthD_pairs (ts : List (List Nat)) : ∀ (ss : List (List Nat)) (a b : Nat),
    a < ss.length → b < ts.length →
    nthD ([], []) (pairs ss ts) (ts.length * a + b) = (nthD [] ss a, nthD [] ts b)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | s :: ss, 0, b, _, hb => by
    rw [pairs, Nat.mul_zero, Nat.zero_add,
      nthD_append_lt _ _ _ _ (by rw [List.length_map]; exact hb), nthD_map [] _ _ ts b hb]
    rfl
  | s :: ss, a + 1, b, ha, hb => by
    have e : ts.length * (a + 1) + b = (ts.map fun t => (s, t)).length + (ts.length * a + b) := by
      rw [List.length_map, Nat.mul_succ]; omega
    rw [pairs, e, nthD_append_len, nthD_pairs ts ss a b (by simp at ha; omega) hb]
    rfl

theorem vertices_pos (S : _root_.Tree) : 1 ≤ (vertices S).length :=
  List.length_pos_of_mem (root_mem_vertices S)

/-- The `i`-th cell is `(i / n_T, i % n_T)`. -/
theorem nthD_cells (S T : _root_.Tree) {i : Nat}
    (hi : i < (vertices S).length * (vertices T).length) :
    nthD ([], []) (cells S T) i =
      (nthD [] (vertices S) (i / (vertices T).length), nthD [] (vertices T) (i % (vertices T).length)) := by
  have hm := vertices_pos T
  have h1 : i / (vertices T).length < (vertices S).length :=
    (Nat.div_lt_iff_lt_mul hm).mpr hi
  have h2 := nthD_pairs (vertices T) (vertices S) _ _ h1 (Nat.mod_lt i hm)
  rwa [Nat.div_add_mod] at h2

/-- `e(S,T)` (`linExtCount`, the paper's count of maximal chains) is the number of linear
extensions of `V(S) × V(T)^op` in the encoding of `ShuffleCorrelationFull.lean`. -/
theorem linExtCount_eq_lin_aux (S T : _root_.Tree) :
    linExtCount S T = lin (prodRel (vertices T).length (relV S) (opRel (relV T)))
      ((vertices S).length * (vertices T).length) := by
  have hm := vertices_pos T
  rw [linExtCount_eq_ext, ext_eq_lin _ ([], []) _ (cells S T)
    (length_pairs _ _) (cells_nodup S T)]
  apply lin_congr; intro f _ _
  -- the relation `Qr` on positions
  have hQ : ∀ i j, i < (vertices S).length * (vertices T).length →
      j < (vertices S).length * (vertices T).length →
      (_root_.Tree.Qr (nthD ([], []) (cells S T) i) (nthD ([], []) (cells S T) j) = true ↔
        relV S (i / (vertices T).length) (j / (vertices T).length) = true ∧
        relV T (j % (vertices T).length) (i % (vertices T).length) = true) := by
    intro i j hi hj
    rw [nthD_cells S T hi, nthD_cells S T hj]
    simp [_root_.Tree.Qr, relV]
  have hP : ∀ i j, prodRel (vertices T).length (relV S) (opRel (relV T)) i j = true ↔
      (i / (vertices T).length = j / (vertices T).length ∧
        relV T (j % (vertices T).length) (i % (vertices T).length) = true) ∨
      (i % (vertices T).length = j % (vertices T).length ∧
        relV S (i / (vertices T).length) (j / (vertices T).length) = true) := by
    intro i j; simp [prodRel, opRel]
  have hrefl : ∀ (U : _root_.Tree) k, relV U k k = true := fun U k => by
    simp [relV]
  constructor
  · intro hmo i hi j hj hr
    apply hmo i hi j hj
    apply (hQ i j hi hj).mpr
    rcases (hP i j).mp hr with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e]; exact ⟨hrefl S _, h⟩
    · rw [e]; exact ⟨h, hrefl T _⟩
  · intro hmo i hi j hj hr
    obtain ⟨h1, h2⟩ := (hQ i j hi hj).mp hr
    generalize (vertices T).length = m at *
    obtain ⟨k, hkdef⟩ : ∃ k, k = m * (j / m) + i % m := ⟨_, rfl⟩
    have hkd : k / m = j / m := by
      rw [hkdef, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt i hm), Nat.add_zero]
    have hkm : k % m = i % m := by
      rw [hkdef, Nat.mul_add_mod, Nat.mod_mod]
    have hk : k < (vertices S).length * m := by
      have hjm : j / m < (vertices S).length := (Nat.div_lt_iff_lt_mul hm).mpr hj
      have := Nat.mod_lt i hm
      have : m * (j / m + 1) ≤ m * (vertices S).length := Nat.mul_le_mul_left _ hjm
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm (vertices S).length, hkdef]
      omega
    have a1 := hmo i hi k hk ((hP i k).mpr (Or.inr ⟨hkm.symm, by rw [hkd]; exact h1⟩))
    have a2 := hmo k hk j hj ((hP k j).mpr (Or.inl ⟨hkd, by rw [hkm]; exact h2⟩))
    exact Nat.le_trans a1 a2

/-- **`e(S,T) = e(V(S)^op × V(T))`**, with the paper's orientation (`P_{S,T}`: rows
ordered by `V(S)^op`, columns by `V(T)`; observation `obs:correlacion`). -/
theorem linExtCount_eq_lin (S T : _root_.Tree) :
    linExtCount S T = lin (prodRel (vertices T).length (opRel (relV S)) (relV T))
      ((vertices S).length * (vertices T).length) := by
  rw [linExtCount_eq_lin_aux, lin_prodRel_op]

/-- `X × Q` with `Q` a single point is `X`. -/
theorem lin_prodRel_one (rX rQ : Nat → Nat → Bool) (n : Nat) :
    lin (prodRel 1 rX rQ) n = lin rX n := by
  apply lin_congr; intro f _ _
  have h : ∀ i j, prodRel 1 rX rQ i j = true ↔ (i = j ∧ rQ 0 0 = true) ∨ rX i j = true := by
    intro i j; simp [prodRel, Nat.div_one, Nat.mod_one]
  constructor
  · intro hmo i hi j hj hr; exact hmo i hi j hj ((h i j).mpr (Or.inr hr))
  · intro hmo i hi j hj hr
    rcases (h i j).mp hr with ⟨e, _⟩ | hr
    · rw [e]; exact Nat.le_refl _
    · exact hmo i hi j hj hr

theorem length_vertices_C : (vertices C).length = 1 := by
  rw [C, vertices_C]; rfl

/-- **`e(S,C) = e(V(S))`**. -/
theorem linExtCount_C_eq_lin (S : _root_.Tree) :
    linExtCount S C = lin (relV S) (vertices S).length := by
  rw [linExtCount_eq_lin, length_vertices_C, Nat.mul_one, lin_prodRel_one, lin_op]

/-- **Corollary `cor:correlacion`, second form**: for all trees `S`, `T`,
`e(S,T)/(n_S n_T)! ≥ (e(S,C)/n_S!)^{n_T} (e(T,C)/n_T!)^{n_S}`, i.e.
`e(S,C)^{n_T} e(T,C)^{n_S} (n_S n_T)! ≤ e(S,T) (n_S!)^{n_T} (n_T!)^{n_S}`:
the events "every row is ordered by `V(S)^op`" and "every column is ordered by `V(T)`"
are positively correlated. From `correlacion2` with `X = V(S)^op`, `Q = V(T)`. -/
theorem correlacion_trees (S T : _root_.Tree) :
    linExtCount S C ^ (vertices T).length * linExtCount T C ^ (vertices S).length *
        fact ((vertices S).length * (vertices T).length) ≤
      linExtCount S T * fact (vertices S).length ^ (vertices T).length *
        fact (vertices T).length ^ (vertices S).length := by
  have h := correlacion2 (opRel (relV S)) (relV T) _ _ (vertices_pos S) (vertices_pos T)
  rw [lin_op, ← linExtCount_C_eq_lin, ← linExtCount_C_eq_lin, ← linExtCount_eq_lin] at h
  rwa [Nat.mul_assoc (linExtCount S T), Nat.mul_comm (fact (vertices S).length ^ _),
    ← Nat.mul_assoc]

/-! ## 4. `obs:correlacion2b`: the precise parts

* (i) for `m = 1` (and, symmetrically, `n = 1`) `teo:correlacion2` is an equality
  (`correlacion2_m_one`, `correlacion2_n_one`);
* the symmetry `e(X × Q) = e(Q × X)` (`lin_prodRel_swap`, transposition);
* (iv) if `X` or `Q` is an antichain, equality holds (`correlacion2_antichain_X`,
  `correlacion2_antichain_Q`), from `e(n copies of Q) (m!)^n = (nm)! e(Q)^n` (`lin_copies`,
  through `ext_append_indep` of `ShuffleChains2.lean`).
The other items are not formalised (see the companion note). -/

theorem fact_eq : ∀ n, _root_.Tree.fact n = fact n
  | 0 => rfl
  | n + 1 => by rw [_root_.Tree.fact, fact, fact_eq n]

theorem lin_one (R : Nat → Nat → Bool) : lin R 1 = 1 := by
  unfold lin
  simp only [bsum, sumTo, Nat.zero_add]
  apply ind_pos
  refine ⟨fun i hi j hj _ => ?_, fun i hi j hj _ => by omega⟩
  rw [show i = 0 by omega, show j = 0 by omega]; exact Nat.le_refl _

/-- `X × Q` with `X` a single point is `Q`. -/
theorem lin_prodRel_point (rX rQ : Nat → Nat → Bool) (m : Nat) :
    lin (prodRel m rX rQ) (1 * m) = lin rQ m := by
  rw [Nat.one_mul]
  apply lin_congr; intro f _ _
  have h : ∀ i j, i < m → j < m →
      (prodRel m rX rQ i j = true ↔ rQ i j = true ∨ (i = j ∧ rX 0 0 = true)) := by
    intro i j hi hj
    simp [prodRel, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt hj]
  constructor
  · intro hmo i hi j hj hr; exact hmo i hi j hj ((h i j hi hj).mpr (Or.inl hr))
  · intro hmo i hi j hj hr
    rcases (h i j hi hj).mp hr with hr | ⟨e, _⟩
    · exact hmo i hi j hj hr
    · rw [e]; exact Nat.le_refl _

/-- **`obs:correlacion2b`(i)**: for `m = 1`, `teo:correlacion2` is an equality. -/
theorem correlacion2_m_one (rX rQ : Nat → Nat → Bool) (n : Nat) :
    lin rX n ^ 1 * lin rQ 1 ^ n * fact (n * 1) =
      lin (prodRel 1 rX rQ) (n * 1) * fact 1 ^ n * fact n ^ 1 := by
  rw [lin_one, Nat.mul_one, lin_prodRel_one, show fact 1 = 1 from rfl]
  simp only [Nat.one_pow, Nat.pow_one, Nat.mul_one]

/-- The same for `n = 1`. -/
theorem correlacion2_n_one (rX rQ : Nat → Nat → Bool) (m : Nat) :
    lin rX 1 ^ m * lin rQ m ^ 1 * fact (1 * m) =
      lin (prodRel m rX rQ) (1 * m) * fact m ^ 1 * fact 1 ^ m := by
  rw [lin_one, lin_prodRel_point, Nat.one_mul, show fact 1 = 1 from rfl]
  simp only [Nat.one_pow, Nat.pow_one, Nat.mul_one, Nat.one_mul]

theorem nthD_range : ∀ (p i : Nat), i < p → nthD 0 (List.range p) i = i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | p + 1, i, h => by
    rw [List.range_succ]
    by_cases hi : i < p
    · rw [nthD_append_lt _ _ _ _ (by rw [List.length_range]; exact hi), nthD_range p i hi]
    · have e : i = (List.range p).length + 0 := by rw [List.length_range]; omega
      rw [e, nthD_append_len, List.length_range]; rfl

/-- `lin` as `ext` on `[0, …, p-1]`. -/
theorem lin_eq_ext (R : Nat → Nat → Bool) (p : Nat) : lin R p = ext R (List.range p) := by
  rw [ext_eq_lin R 0 p _ List.length_range List.nodup_range]
  exact lin_congr_pt fun a b ha hb => by rw [nthD_range p a ha, nthD_range p b hb]

/-- The transposition `(x, q) ↦ (q, x)`, `x m + q ↦ q n + x`. -/
def tr (n m i : Nat) : Nat := (i % m) * n + i / m

theorem tr_div_mod {n m i : Nat} (hi : i < n * m) : tr n m i / n = i % m ∧ tr n m i % n = i / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hi; omega)
  have hq : i / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  unfold tr
  rw [Nat.mul_comm (i % m) n, Nat.mul_add_div hn, Nat.div_eq_of_lt hq, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  exact ⟨rfl, rfl⟩

theorem tr_lt {n m i : Nat} (hi : i < n * m) : tr n m i < m * n := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hi; omega)
  have hq : i / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have hr : i % m < m := Nat.mod_lt i hm
  have : (i % m + 1) * n ≤ m * n := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at this
  unfold tr; omega

/-- **Symmetry**: `e(X × Q) = e(Q × X)` (so `teo:correlacion2` is symmetric in `X`, `Q`). -/
theorem lin_prodRel_swap (rX rQ : Nat → Nat → Bool) (n m : Nat) :
    lin (prodRel m rX rQ) (n * m) = lin (prodRel n rQ rX) (m * n) := by
  have hlen : ((List.range (n * m)).map (tr n m)).length = n * m := by simp
  have hnd : ((List.range (n * m)).map (tr n m)).Nodup := by
    apply _root_.Tree.nodup_map_on _ _ _ List.nodup_range
    intro a ha b hb e
    have ha' := List.mem_range.mp ha; have hb' := List.mem_range.mp hb
    obtain ⟨a1, a2⟩ := tr_div_mod ha'; obtain ⟨b1, b2⟩ := tr_div_mod hb'
    rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, ← a1, ← a2, ← b1, ← b2, e]
  have hperm : ((List.range (n * m)).map (tr n m)).Perm (List.range (m * n)) := by
    apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr
    intro y
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact tr_lt hi
    · intro hy
      refine ⟨(y % n) * m + y / n, ?_, ?_⟩
      · have := tr_lt (n := m) (m := n) hy; unfold tr at this; exact this
      · have h := tr_div_mod (n := m) (m := n) hy
        unfold tr at h ⊢
        rw [h.1, h.2, Nat.mul_comm, Nat.div_add_mod]
  rw [lin_eq_ext _ (m * n), ← _root_.Tree.ext_perm _ _ _ _ hlen hperm,
    ext_eq_lin _ 0 _ _ hlen hnd]
  apply lin_congr_pt; intro a b ha hb
  rw [nthD_map 0 0 _ _ _ (by simpa using ha), nthD_map 0 0 _ _ _ (by simpa using hb),
    nthD_range _ _ ha, nthD_range _ _ hb]
  obtain ⟨a1, a2⟩ := tr_div_mod ha; obtain ⟨b1, b2⟩ := tr_div_mod hb
  simp only [prodRel, a1, a2, b1, b2, Bool.or_comm]

/-- The antichain. -/
def anti (_ _ : Nat) : Bool := false

/-- `e(antichain_n) = n!`. -/
theorem lin_anti : ∀ n, lin anti n = fact n
  | 0 => lin_zero anti
  | n + 1 => by
    have h : ∀ i, i < n + 1 → (if (∀ j, j < n + 1 → j ≠ i → anti j i = false) then
        lin (fun a b => anti (skip i a) (skip i b)) n else 0) = lin anti n :=
      fun i _ => if_pos (fun _ _ _ => rfl)
    rw [lin_split, sumTo_congr (n + 1) h, sumTo_const, lin_anti n]
    rfl

/-- **`n` disjoint copies of `Q`**: `e(A_n × Q) (m!)^n = (nm)! e(Q)^n`, `A_n` the antichain. -/
theorem lin_copies (rQ : Nat → Nat → Bool) (m : Nat) : ∀ n,
    lin (prodRel m anti rQ) (n * m) * fact m ^ n = fact (n * m) * lin rQ m ^ n
  | 0 => by rw [Nat.zero_mul, lin_zero]; rfl
  | n + 1 => by
    let R := prodRel m anti rQ
    let X := List.range (n * m)
    let Y := (List.range m).map (n * m + ·)
    have hXY : List.range ((n + 1) * m) = X ++ Y := by rw [Nat.succ_mul, List.range_add]
    have hY : ∀ k, k < m → nthD 0 Y k = n * m + k := fun k hk => by
      rw [nthD_map 0 0 _ _ _ (by simpa using hk), nthD_range _ _ hk]
    have hdiv : ∀ k, k < m → (n * m + k) / m = n ∧ (n * m + k) % m = k := by
      intro k hk
      rw [Nat.mul_comm n m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hk]
      exact ⟨rfl, rfl⟩
    have hYlin : ext R Y = lin rQ m := by
      rw [ext_eq_lin R 0 m Y (by simp [Y]) (_root_.Tree.nodup_map_of_inj (fun a b h => by omega) List.nodup_range)]
      apply lin_congr_pt; intro a b ha hb
      rw [hY a ha, hY b hb]
      simp [R, prodRel, (hdiv a ha).1, (hdiv a ha).2, (hdiv b hb).1, (hdiv b hb).2, anti]
    have hdis : ∀ x ∈ X, x ∉ Y := by
      intro x hx hy
      obtain ⟨k, _, e⟩ := List.mem_map.mp hy
      have := List.mem_range.mp hx; omega
    have hnorel : ∀ x ∈ X, ∀ y ∈ Y, R x y = false ∧ R y x = false := by
      intro x hx y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      have hk := List.mem_range.mp hk
      have hx := List.mem_range.mp hx
      have hm : 0 < m := by omega
      have hxd : x / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hx
      have hne : x / m ≠ (n * m + k) / m := by rw [(hdiv k hk).1]; omega
      constructor
      · simp [R, prodRel, hne, anti]
      · simp [R, prodRel, Ne.symm hne, anti]
    have happ := _root_.Tree.ext_append_indep R _ X Y rfl List.nodup_range
      (_root_.Tree.nodup_map_of_inj (fun a b h => by omega) List.nodup_range) hdis hnorel
    have hXl : X.length = n * m := List.length_range
    have hYl : Y.length = m := by simp [Y]
    rw [hXl, hYl, fact_eq, fact_eq, fact_eq, ← lin_eq_ext, hYlin, ← hXY, ← lin_eq_ext] at happ
    have ih := lin_copies rQ m n
    have key : lin R ((n + 1) * m) * fact m ^ (n + 1) * fact (n * m) =
        fact ((n + 1) * m) * lin rQ m ^ (n + 1) * fact (n * m) :=
      calc lin R ((n + 1) * m) * fact m ^ (n + 1) * fact (n * m)
          = lin R ((n + 1) * m) * (fact (n * m) * fact m) * fact m ^ n := by
            rw [Nat.pow_succ]; ac_rfl
        _ = fact (n * m + m) * (lin R (n * m) * lin rQ m) * fact m ^ n := by rw [happ]
        _ = fact (n * m + m) * lin rQ m * (lin R (n * m) * fact m ^ n) := by ac_rfl
        _ = fact (n * m + m) * lin rQ m * (fact (n * m) * lin rQ m ^ n) := by rw [ih]
        _ = fact ((n + 1) * m) * lin rQ m ^ (n + 1) * fact (n * m) := by
            rw [Nat.pow_succ, Nat.succ_mul]; ac_rfl
    exact Nat.eq_of_mul_eq_mul_right (fact_pos _) key

/-- **`obs:correlacion2b`(iv)**: if `X` is an antichain, `teo:correlacion2` is an equality. -/
theorem correlacion2_antichain_X (rQ : Nat → Nat → Bool) (n m : Nat) :
    lin anti n ^ m * lin rQ m ^ n * fact (n * m) =
      lin (prodRel m anti rQ) (n * m) * fact m ^ n * fact n ^ m := by
  rw [lin_anti]
  calc fact n ^ m * lin rQ m ^ n * fact (n * m) = fact (n * m) * lin rQ m ^ n * fact n ^ m := by
        ac_rfl
    _ = _ := by rw [← lin_copies]

/-- **`obs:correlacion2b`(iv)**: if `Q` is an antichain, `teo:correlacion2` is an equality. -/
theorem correlacion2_antichain_Q (rX : Nat → Nat → Bool) (n m : Nat) :
    lin rX n ^ m * lin anti m ^ n * fact (n * m) =
      lin (prodRel m rX anti) (n * m) * fact m ^ n * fact n ^ m := by
  have h := correlacion2_antichain_X rX m n
  rw [lin_prodRel_swap rX anti n m, Nat.mul_comm n m]
  calc lin rX n ^ m * lin anti m ^ n * fact (m * n) = lin anti m ^ n * lin rX n ^ m * fact (m * n) := by
        ac_rfl
    _ = _ := by rw [h]; ac_rfl

/-! ## 5. Examples (`native_decide` only here) -/

/-- `L_2 × L_2` (`obs:correlacion2b`(iv)): `e(L_2 × L_2) (2!)^2 (2!)^2 = 32` and
`e(L_2)^2 e(L_2)^2 4! = 24`, ratio `4/3`. -/
example : lin (prodRel 2 relL2 relL2) (2 * 2) * fact 2 ^ 2 * fact 2 ^ 2 = 32 ∧
    lin relL2 2 ^ 2 * lin relL2 2 ^ 2 * fact (2 * 2) = 24 := by native_decide

/-- `e(L_2, St_2) = e(V(L_2)^op × V(St_2)) = 16` and `e(St_2, C) = e(V(St_2)) = 2`. -/
example : linExtCount (_root_.Tree.L 1) (_root_.Tree.St 2) = 16 ∧
    lin (prodRel 3 (opRel (relV (_root_.Tree.L 1))) (relV (_root_.Tree.St 2)))
      (2 * 3) = 16 ∧
    lin (relV (_root_.Tree.St 2)) 3 = 2 := by native_decide

end ShuffleCorrelationTrees
