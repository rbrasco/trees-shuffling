import Shuffle.Chains2
import ShuffleGrowth

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Maximal chains of the shuffle lattice: general properties (Lean 4 core, no Mathlib)

Self-contained (no imports). Two blocks are **copied literally** from other
files of this directory:

* sections A–F of `ShuffleGrowth.lean` (namespace `ShuffleGrowth`: the word
  model `paths`, `e cs m n`, `multi`, and `growth_lower`, `growth_lower_pow`,
  `growth_natural`, with everything they use); its examples are not copied;
* from `ShuffleChains.lean` (trees, `sumList`, vertices as root paths,
  `Admissible`, `C`, `L`, `St`, cells, `remaining`, `admissibleB`,
  `linExtFrom`, `linExtCount`, `admissible_nil`, `fact`, `linExtFrom_unique`,
  `vertices_C`, `withIdx_rep`, `vertices_St`, `sumRange` and its first lemmas)
  and `ShuffleSemantics.lean` (`prodList`, `size`, `size_lt_of_mem`, the
  `withIdx` lemmas, `nodup_map_of_inj`, `root_mem_vertices`,
  `sumList_map_mul_*`, `sumList_map_add`, `sumList_map_zero`,
  `length_vertices`, `nodup_map_on`, `withIdx_nodup`, `vertices_nodup`,
  `sumList_perm`, `nodup_filter`, `pairs_nodup`, `cells_nodup`,
  `length_filter_ne`, `remaining_cons`, `sumList_map_perm`), namespace
  `ShuffleSemantics`.

Everything after the heading "New material" is new.

`linExtCount S T` is the paper's `e(S,T)` (`maxChainCount_eq_linExtCount` in
`ShuffleSemantics.lean`); it counts the linear extensions of
`V(S) × V(T)^op = P_{S,T}^op`. **Indexing**: `L k` has `k + 1` vertices, so the
paper's `L_n` is `L (n - 1)`; `St a` has `a + 1` vertices, as in the paper;
`n_S` is `(vertices S).length` (`= S.size` by `length_vertices`).

New material:
* A. an abstract count `ext r xs` of the linear extensions of a list `xs`
  under a Boolean precedence `r`, with: invariance under permutation
  (`ext_perm`) and injective relabelling (`ext_map`); **duality**
  `ext_flip : ext r xs = ext (flip r) xs` (no repetitions); concatenation
  `ext_append_ge`; the row-by-row bound `ext_fiber_ge`; positivity
  `ext_pos`; the bound `ext_le_pow`; disjoint unions `ext_append_indep`
  (`e(X ⊔ Y) |X|! |Y|! = (|X|+|Y|)! e(X) e(Y)`); bottom removal `ext_cons_bot`.
* B. `linExtCount_eq_ext : linExtCount S T = ext Qr (cells S T)`.
* **`linExtCount_comm : linExtCount S T = linExtCount T S`** (prop. (i)).
* **`hook_formula : linExtCount S C * hookProd S = fact (vertices S).length`**
  and `hook_formula_div` (prop. (ii)).
* **`linExtCount_ge_rows : linExtCount T C * linExtCount S C ^ (vertices T).length
  ≤ linExtCount S T`** and `linExtCount_ge_cols` (prop. (iii)).
* **`linExtCount_L_supermul : linExtCount S (L m) * linExtCount S (L n) ≤
  linExtCount S (L (m + n + 1))`**, and the bounds before the limit
  `linExtCount_L_lower : e(S,C)^(k+1) ≤ e(S, L k)`,
  `linExtCount_L_upper : e(S, L k) ≤ n_S^(n_S (k+1))` (prop. (iv)).
* **`linExtCount_St_L : linExtCount (St a) (L m) = excCount a (m + 1)`** and
  `linExtCount_L_St` (theorem `teo:caminos`), where `excCount a n =
  walkCount a ((a+1) n) 0` counts the walks in `ℕ^a` from the origin to the
  origin of length `(a+1) n` with steps `e_1, …, e_a, -(e_1+⋯+e_a)`.
* I. **`linExtCount_L_word : linExtCount S (L k) = ShuffleGrowth.e (chainCs S)
  (vertices S).length (k + 1)`**: the word model of `ShuffleGrowth.lean`
  computes `e(S, L_{k+1})`, with `chainCs S` the pairs `(a, b)` of positions
  in `vertices S`, `a ≠ b`, `V[a]` a prefix (ancestor) of `V[b]`. Hence
  **`linExtCount_L_growth`**: for `k, N ≥ 1`, `m = n_S` and `D = D_S`
  (`depthMax S`, the maximal depth),
  `m^(m k N) ≤ (m k + 1)^((m-1) N) · linExtCount S (L (k (N + D) - 1))`
  (the lower bound behind `γ(S) = n_S^{n_S}` for genuine maximal chains);
  `linExtCount_L_upper_multinomial : e(S, L_n) (n!)^{n_S} ≤ (n_S n)!`.

Paper-only: Fekete's lemma, roots and limits (existence and value of `γ(S)`);
the stronger bound `e(S,T) ≥ e(S,C)^{n_T} e(T,C)^{n_S}`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`;
`native_decide` only in `example`s.
-/

section

namespace Tree

/-! # New material -/

/-! ## C. Symmetry `e(S,T) = e(T,S)` -/

/-- **Prop. `prop:cadenasgen`(i)**: `e(S,T) = e(T,S)`. -/
theorem linExtCount_comm (S T : Tree) : linExtCount S T = linExtCount T S := by
  rw [linExtCount_eq_ext, linExtCount_eq_ext]
  have hperm : (cells T S).Perm ((cells S T).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup (cells_nodup T S)
      (nodup_map_of_inj (fun a b h => by simpa using h) (cells_nodup S T))).mpr
    intro c
    simp only [List.mem_map, mem_cells]
    constructor
    · intro h; exact ⟨c.swap, by simpa using h.symm, by simp⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨hd.2, hd.1⟩
  rw [ext_perm Qr _ _ _ rfl hperm,
    ext_map Qr Prod.swap (fun a b h => by simpa using h) _ _ rfl,
    ext_flip Qr _ _ rfl (cells_nodup S T)]
  apply ext_congr_rel
  intro a b
  simp only [Qr, Prod.fst_swap, Prod.snd_swap, Bool.and_comm]

/-! ## D. `e(S,C)` and the row-by-row lower bound -/

theorem pairs_C (ss : List Vertex) : pairs ss [[]] = ss.map fun s => (s, []) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [pairs, ih]

/-- `e(S,C)` is the number of linear extensions of `V(S)`. -/
theorem linExtCount_C (S : Tree) : linExtCount S C = ext pre (vertices S) := by
  rw [linExtCount_eq_ext, cells, C, vertices_C, pairs_C,
    ext_map Qr (fun s => (s, ([] : Vertex))) (fun a b h => by simpa using h) _ _ rfl]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

theorem ext_fib_cells (S T : Tree) {t : Vertex} (ht : t ∈ vertices T) :
    ext Qr (fib Prod.snd t (cells S T)) = linExtCount S C := by
  have hperm : (fib Prod.snd t (cells S T)).Perm ((vertices S).map fun s => (s, t)) := by
    apply (List.perm_ext_iff_of_nodup (nodup_filter _ (cells_nodup S T))
      (nodup_map_of_inj (fun a b h => by simpa using h) (vertices_nodup S))).mpr
    intro c
    simp only [List.mem_filter, mem_cells, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨c.1, h1, by rw [← h3]⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨hs, ht⟩, rfl⟩
  rw [ext_perm Qr _ _ _ rfl hperm,
    ext_map Qr (fun s => (s, t)) (fun a b h => by simpa using h) _ _ rfl, linExtCount_C]
  apply ext_congr_rel
  intro a b
  simp [Qr, pre]

/-- **Prop. `prop:cadenasgen`(iii)**, first inequality:
`e(S,T) ≥ e(T,C) · e(S,C)^{n_T}`. -/
theorem linExtCount_ge_rows (S T : Tree) :
    linExtCount T C * linExtCount S C ^ (vertices T).length ≤ linExtCount S T := by
  have h := ext_fiber_ge Qr (fun t t' => pre t' t) Prod.snd (linExtCount S C)
    (fun a b hab _ => by simp only [Qr, Bool.and_eq_true] at hab; simpa [pre] using hab.2)
    _ (vertices T) (cells S T) rfl (vertices_nodup T)
    (fun a ha => (mem_cells.mp ha).2)
    (fun t ht => ⟨fun e => by
        have : (([] : Vertex), t) ∈ fib Prod.snd t (cells S T) :=
          List.mem_filter.mpr ⟨mem_cells.mpr ⟨root_mem_vertices S, ht⟩, by simp⟩
        rw [e] at this; exact absurd this List.not_mem_nil,
      Nat.le_of_eq (ext_fib_cells S T ht).symm⟩)
  rw [← ext_flip pre _ _ rfl (vertices_nodup T), ← linExtCount_C, ← linExtCount_eq_ext] at h
  rw [Nat.mul_comm]; exact h

/-- **Prop. `prop:cadenasgen`(iii)**, second inequality:
`e(S,T) ≥ e(S,C) · e(T,C)^{n_S}`. -/
theorem linExtCount_ge_cols (S T : Tree) :
    linExtCount S C * linExtCount T C ^ (vertices S).length ≤ linExtCount S T := by
  rw [linExtCount_comm S T]; exact linExtCount_ge_rows T S

/-! ## E. Linear trees: supermultiplicativity and the bounds on `e(S, L_n)` -/

/-- All pairs, first coordinate outermost (the generic form of `pairs`). -/
def gp {β γ : Type} : List β → List γ → List (β × γ)
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => (s, t)) ++ gp ss ts

theorem mem_gp {β γ : Type} {ss : List β} {ts : List γ} {p : β × γ} :
    p ∈ gp ss ts ↔ p.1 ∈ ss ∧ p.2 ∈ ts := by
  induction ss with
  | nil => simp [gp]
  | cons s ss ih =>
    simp only [gp, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
      · exact Or.inr ⟨h1, h2⟩

theorem gp_nodup {β γ : Type} : ∀ (ss : List β) (ts : List γ), ss.Nodup → ts.Nodup → (gp ss ts).Nodup
  | [], _, _, _ => List.nodup_nil
  | s :: ss, ts, hs, ht => by
    obtain ⟨hs1, hs2⟩ := List.nodup_cons.mp hs
    rw [gp, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => by cases e; rfl) ht, gp_nodup ss ts hs2 ht, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_gp.mp hb).1
    rw [← hab] at this; exact hs1 this

theorem length_gp {β γ : Type} (ss : List β) (ts : List γ) :
    (gp ss ts).length = ss.length * ts.length := by
  induction ss with
  | nil => simp [gp]
  | cons s ss ih => simp [gp, ih, Nat.succ_mul, Nat.add_comm]

theorem pairs_map (ss : List Vertex) {γ : Type} (ts : List γ) (g : γ → Vertex) :
    pairs ss (ts.map g) = (gp ss ts).map fun p => (p.1, g p.2) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [pairs, gp, ih]

theorem vertices_L : ∀ k : Nat, vertices (L k) = (List.range (k + 1)).map fun j => List.replicate j 0
  | 0 => by rw [L, vertices_C]; rfl
  | k + 1 => by
    rw [L, vertices, List.map_cons, List.map_nil, withIdx, withIdx, List.append_nil,
      vertices_L k]
    conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.map_map]
    rfl

theorem replicate_prefix {a b : Nat} : List.replicate a 0 <+: List.replicate b 0 ↔ a ≤ b := by
  constructor
  · intro h; simpa using h.length_le
  · intro h
    refine ⟨List.replicate (b - a) 0, ?_⟩
    rw [List.replicate_append_replicate]; congr 1; omega

/-- The order of `V(S) × V(L_k)^op` on `(vertex, height)` pairs. -/
def R2 (c d : Vertex × Nat) : Bool := decide (c.1 <+: d.1) && decide (d.2 ≤ c.2)

theorem linExtCount_L_eq (S : Tree) (k : Nat) :
    linExtCount S (L k) = ext R2 (gp (vertices S) (List.range (k + 1))) := by
  rw [linExtCount_eq_ext, cells, vertices_L, pairs_map,
    ext_map Qr (fun p : Vertex × Nat => (p.1, List.replicate p.2 0)) (fun a b h => by
      simp only [Prod.mk.injEq] at h
      have h2 := congrArg List.length h.2
      simp only [List.length_replicate] at h2
      exact Prod.ext h.1 h2) _ _ rfl]
  apply ext_congr_rel
  intro a b
  simp only [Qr, R2, replicate_prefix]

/-- **Prop. `prop:cadenasgen`(iv)**, supermultiplicativity: the paper's
`e(S, L_{m+n}) ≥ e(S, L_m) e(S, L_n)`; in Lean `L k` has `k + 1` vertices, so
the paper's `L_m, L_n, L_{m+n}` are `L m, L n, L (m + n + 1)` here (`m, n ≥ 0`). -/
theorem linExtCount_L_supermul (S : Tree) (m n : Nat) :
    linExtCount S (L m) * linExtCount S (L n) ≤ linExtCount S (L (m + n + 1)) := by
  rw [linExtCount_L_eq, linExtCount_L_eq, linExtCount_L_eq]
  let sh : Vertex × Nat → Vertex × Nat := fun p => (p.1, p.2 + (n + 1))
  have hsh : ∀ a b, sh a = sh b → a = b := fun a b h => by
    simp only [sh, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
  let X := (gp (vertices S) (List.range (m + 1))).map sh
  let Y := gp (vertices S) (List.range (n + 1))
  have hX : ext R2 X = ext R2 (gp (vertices S) (List.range (m + 1))) := by
    rw [ext_map R2 sh hsh _ _ rfl]
    apply ext_congr_rel
    intro a b
    simp only [R2, sh, Nat.add_le_add_iff_right]
  have hperm : (gp (vertices S) (List.range (m + n + 1 + 1))).Perm (X ++ Y) := by
    have hndX : X.Nodup := nodup_map_of_inj hsh (gp_nodup _ _ (vertices_nodup S) List.nodup_range)
    have hndY : Y.Nodup := gp_nodup _ _ (vertices_nodup S) List.nodup_range
    apply (List.perm_ext_iff_of_nodup (gp_nodup _ _ (vertices_nodup S) List.nodup_range) ?_).mpr
    · intro p
      simp only [X, Y, sh, List.mem_append, List.mem_map, mem_gp, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hp : p.2 < n + 1
        · exact Or.inr ⟨h1, hp⟩
        · exact Or.inl ⟨(p.1, p.2 - (n + 1)), ⟨h1, by simp; omega⟩, by
            apply Prod.ext <;> simp; omega⟩
      · rintro (⟨q, ⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by simp; omega⟩
        · exact ⟨h1, by omega⟩
    · rw [List.nodup_append]
      refine ⟨hndX, hndY, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      have := (mem_gp.mp hb).2
      simp [sh, List.mem_range] at this; omega
  rw [ext_perm R2 _ _ _ rfl hperm, ← hX]
  refine ext_append_ge R2 _ X Y rfl ?_ ?_
  · intro a ha hb
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    have := (mem_gp.mp hb).2
    simp [sh, List.mem_range] at this; omega
  · intro y hy x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    have := (mem_gp.mp hy).2
    simp only [List.mem_range] at this
    simp only [R2, sh, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

section Abstract3
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

theorem exists_min_measure (μ : α → Nat) : ∀ xs : List α, xs ≠ [] → ∃ a ∈ xs, ∀ b ∈ xs, μ a ≤ μ b
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun b hb => by rw [List.mem_singleton.mp hb]; exact Nat.le_refl _⟩
  | x :: y :: t, _ => by
    obtain ⟨a, ha, hmin⟩ := exists_min_measure μ (y :: t) (List.cons_ne_nil _ _)
    by_cases hx : μ x ≤ μ a
    · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with e | e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans hx (hmin b e)
    · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with e | e
      · rw [e]; omega
      · exact hmin b e

theorem le_sumList_map {f : α → Nat} {l : List α} {a : α} (ha : a ∈ l) : f a ≤ sumList (l.map f) :=
  le_sumList_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- A relation compatible with a strictly increasing measure has an extension. -/
theorem ext_pos (r : α → α → Bool) (μ : α → Nat) : ∀ (n : Nat) (xs : List α), xs.length = n →
    (∀ a ∈ xs, ∀ b ∈ xs, r a b = true → a ≠ b → μ a < μ b) → 1 ≤ ext r xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn hμ
  by_cases hx : xs = []
  · subst hx; rw [ext_nil]; exact Nat.le_refl _
  obtain ⟨a, ha, hmin⟩ := exists_min_measure μ xs hx
  have hma : isMinB r xs a = true := by
    rw [isMinB_iff]
    intro b hb hne
    cases h : r b a
    · rfl
    · have := hμ b hb a ha h hne; have := hmin b hb; omega
  rw [ext_sum r hx]
  refine Nat.le_trans ?_ (le_sumList_map (f := fun x => if isMinB r xs x = true then ext r (del x xs) else 0) ha)
  rw [ite_pos' hma]
  exact ih _ (hn ▸ length_del_lt ha) _ rfl
    (fun a' ha' b hb => hμ a' (mem_del.mp ha').1 b (mem_del.mp hb).1)

theorem sumList_map_const (c : Nat) : ∀ l : List α, sumList (l.map fun _ => c) = l.length * c
  | [] => by simp [sumList]
  | x :: l => by simp [sumList, sumList_map_const c l, Nat.succ_mul, Nat.add_comm]

/-- If elements with the same key are always comparable, at each step at most
one element per key is minimal, so `ext r xs ≤ |K|^{|xs|}`. -/
theorem ext_le_pow {γ : Type} (r : α → α → Bool) (key : α → γ) (K : List γ) :
    ∀ (n : Nat) (xs : List α), xs.length = n → xs.Nodup → (∀ a ∈ xs, key a ∈ K) →
      (∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a ≠ b → r a b = true ∨ r b a = true) →
      ext r xs ≤ K.length ^ n := by
  intro n
  induction n with
  | zero =>
    intro xs hn _ _ _
    rw [List.eq_nil_of_length_eq_zero hn, ext_nil]; exact Nat.le_refl _
  | succ n ih =>
    intro xs hn hnd hK hcmp
    have hx : xs ≠ [] := fun e => by simp [e] at hn
    rw [ext_eq, ite_neg' hx]
    have hmins : (xs.filter (isMinB r xs)).length ≤ K.length := by
      have hnd' : ((xs.filter (isMinB r xs)).map key).Nodup := by
        apply nodup_map_on
        · intro a ha b hb hab
          by_cases e : a = b
          · exact e
          exfalso
          have ha' := List.mem_filter.mp ha
          have hb' := List.mem_filter.mp hb
          rcases hcmp a ha'.1 b hb'.1 hab e with h | h
          · have := (isMinB_iff.mp hb'.2) a ha'.1 e; rw [h] at this; exact absurd this (by simp)
          · have := (isMinB_iff.mp ha'.2) b hb'.1 (Ne.symm e); rw [h] at this
            exact absurd this (by simp)
        · exact nodup_filter _ hnd
      have := hnd'.length_le_of_subset (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact hK a (List.mem_filter.mp ha).1)
      simpa using this
    calc sumList ((xs.filter (isMinB r xs)).map fun x => ext r (del x xs))
        ≤ sumList ((xs.filter (isMinB r xs)).map fun _ => K.length ^ n) := by
          apply sumList_map_le
          intro a ha
          have ha' := (List.mem_filter.mp ha).1
          exact ih _ (by have := length_del hnd ha'; omega) (del_nodup _ hnd)
            (fun b hb => hK b (mem_del.mp hb).1)
            (fun b hb c hc => hcmp b (mem_del.mp hb).1 c (mem_del.mp hc).1)
      _ = (xs.filter (isMinB r xs)).length * K.length ^ n := sumList_map_const _ _
      _ ≤ K.length * K.length ^ n := Nat.mul_le_mul_right _ hmins
      _ = K.length ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

end Abstract3

theorem linExtCount_C_pos (T : Tree) : 1 ≤ linExtCount T C := by
  rw [linExtCount_C]
  refine ext_pos pre List.length _ _ rfl ?_
  intro a _ b _ h hne
  have h' : a <+: b := by simpa [pre] using h
  have := h'.length_le
  rcases Nat.lt_or_eq_of_le this with h1 | h1
  · exact h1
  · exact absurd (h'.eq_of_length h1) hne

theorem length_vertices_L (k : Nat) : (vertices (L k)).length = k + 1 := by
  simp [vertices_L]

/-- The lower bound in **Prop. `prop:cadenasgen`(iv)** before the limit:
`e(S,C)^n ≤ e(S, L_n)` (paper's `L_n` = Lean `L (n-1)`; here `n = k + 1`). -/
theorem linExtCount_L_lower (S : Tree) (k : Nat) :
    linExtCount S C ^ (k + 1) ≤ linExtCount S (L k) := by
  have h := linExtCount_ge_rows S (L k)
  rw [length_vertices_L] at h
  have h1 := linExtCount_C_pos (L k)
  calc linExtCount S C ^ (k + 1) ≤ linExtCount (L k) C * linExtCount S C ^ (k + 1) :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ _ := h

/-- The upper bound in **Prop. `prop:cadenasgen`(iv)** before the limit:
`e(S, L_n) ≤ n_S^{n_S n}` (paper's `L_n` = Lean `L (n-1)`; here `n = k + 1`). -/
theorem linExtCount_L_upper (S : Tree) (k : Nat) :
    linExtCount S (L k) ≤ (vertices S).length ^ ((vertices S).length * (k + 1)) := by
  rw [linExtCount_L_eq]
  refine ext_le_pow R2 Prod.fst (vertices S) _ _ (by rw [length_gp, List.length_range])
    (gp_nodup _ _ (vertices_nodup S) List.nodup_range) (fun a ha => (mem_gp.mp ha).1) ?_
  intro a _ b _ hab _
  simp only [R2, hab, List.prefix_refl, decide_true, Bool.true_and, decide_eq_true_eq]
  omega

/-! ## G. Knuth's hook formula for `e(S, C)` -/

section Abstract4
set_option linter.unusedSectionVars false
variable {α : Type} [DecidableEq α]

/-- A bottom element can be removed. -/
theorem ext_cons_bot (r : α → α → Bool) {x : α} {W : List α} (hx : x ∉ W)
    (h : ∀ w ∈ W, r x w = true ∧ r w x = false) : ext r (x :: W) = ext r W := by
  rw [ext_sum r (List.cons_ne_nil _ _), List.map_cons, sumList]
  have hmx : isMinB r (x :: W) x = true := by
    rw [isMinB_iff]; intro y hy hne
    rcases List.mem_cons.mp hy with e | e
    · exact absurd e hne
    · exact (h y e).2
  have hdel : del x (x :: W) = W := by
    simp only [del, List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact List.filter_eq_self.mpr fun w hw => by simp; intro e; subst e; exact hx hw
  have hrest : sumList (W.map fun y => if isMinB r (x :: W) y = true then ext r (del y (x :: W)) else 0)
      = 0 := by
    apply sumList_map_zero_on
    intro w hw
    have : isMinB r (x :: W) w = false := by
      cases hm : isMinB r (x :: W) w
      · rfl
      · have := (isMinB_iff.mp hm) x List.mem_cons_self (fun e => hx (e ▸ hw))
        rw [(h w hw).1] at this; exact absurd this (by simp)
    simp [this]
  rw [hrest, ite_pos' hmx, hdel, Nat.add_zero]

end Abstract4

theorem prodList'_append (a b : List Nat) : prodList' (a ++ b) = prodList' a * prodList' b := by
  induction a with
  | nil => simp [prodList']
  | cons x xs ih => simp [prodList', ih, Nat.mul_assoc]

theorem prodList'_map_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    prodList' (l.map f) = prodList' (l.map g) := by
  rw [List.map_congr_left h]

theorem pre_cons (i : Nat) (a b : Vertex) : pre (i :: a) (i :: b) = pre a b := by
  simp [pre, List.cons_prefix_cons]

theorem hooks_map (i : Nat) (V : List Vertex) :
    hooks (V.map (i :: ·)) (V.map (i :: ·)) = hooks V V := by
  unfold hooks
  rw [List.map_map]
  apply prodList'_map_congr
  intro v _
  simp only [Function.comp, List.filter_map, List.length_map]
  congr 2
  funext w; exact pre_cons i v w

theorem ext_pre_map (i : Nat) (V : List Vertex) : ext pre (V.map (i :: ·)) = ext pre V := by
  rw [ext_map pre (i :: ·) (fun a b h => (List.cons.inj h).2) _ _ rfl]
  apply ext_congr_rel; intro a b; exact pre_cons i a b

theorem hook_forest : ∀ (i : Nat) (Vs : List (List Vertex)),
    (∀ V ∈ Vs, V.Nodup ∧ ext pre V * hooks V V = fact V.length) →
    ext pre (withIdx i Vs) * hooks (withIdx i Vs) (withIdx i Vs) = fact (withIdx i Vs).length
  | _, [], _ => by simp [withIdx, ext_nil, hooks, prodList', fact]
  | i, V :: Vs, h => by
    have hV := h V List.mem_cons_self
    have ih := hook_forest (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW))
    have hsep := sep_withIdx (i := i) (V := V) (Vs := Vs)
    let W := V.map (i :: ·)
    let W' := withIdx (i + 1) Vs
    have hWnd : W.Nodup := nodup_map_of_inj (fun a b e => (List.cons.inj e).2) hV.1
    have hW'nd : W'.Nodup := withIdx_nodup (i + 1) Vs (fun U hU => (h U (List.mem_cons_of_mem _ hU)).1)
    rw [withIdx]
    show ext pre (W ++ W') * hooks (W ++ W') (W ++ W') = fact (W ++ W').length
    have hmult := ext_append_indep pre _ W W' rfl hWnd hW'nd
      (fun x hx hx' => (hsep x hx x hx').1 (List.prefix_refl x))
      (fun x hx y hy => ⟨by simpa [pre] using (hsep x hx y hy).2,
        by simpa [pre] using (hsep x hx y hy).1⟩)
    have hh : hooks (W ++ W') (W ++ W') = hooks W W * hooks W' W' := by
      unfold hooks
      rw [List.map_append, prodList'_append]
      congr 1
      · apply prodList'_map_congr
        intro u hu
        rw [List.filter_append, List.length_append]
        have : W'.filter (pre u) = [] := List.filter_eq_nil_iff.mpr fun w hw => by
          simpa [pre] using (hsep u hu w hw).2
        rw [this]; simp
      · apply prodList'_map_congr
        intro u hu
        rw [List.filter_append, List.length_append]
        have : W.filter (pre u) = [] := List.filter_eq_nil_iff.mpr fun w hw => by
          simpa [pre] using (hsep w hw u hu).1
        rw [this]; simp
    have hW : ext pre W * hooks W W = fact W.length := by
      rw [ext_pre_map, hooks_map, List.length_map]; exact hV.2
    rw [hh, List.length_append]
    -- cancel `ext W * ext W'`, which is positive
    have ih' : ext pre W' * hooks W' W' = fact W'.length := ih
    have hpos : 0 < ext pre W * ext pre W' := by
      apply Nat.mul_pos
      · apply Nat.pos_of_ne_zero; intro e; rw [e] at hW; have := fact_pos W.length; simp at hW; omega
      · apply Nat.pos_of_ne_zero; intro e; rw [e] at ih'; have := fact_pos W'.length; simp at ih'; omega
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ext pre (W ++ W') * (hooks W W * hooks W' W') * (ext pre W * ext pre W')
        = ext pre (W ++ W') * ((ext pre W * hooks W W) * (ext pre W' * hooks W' W')) := by ac_rfl
      _ = ext pre (W ++ W') * (fact W.length * fact W'.length) := by rw [hW, ih]
      _ = _ := hmult

theorem hook_aux : ∀ S : Tree, (vertices S).Nodup ∧
    ext pre (vertices S) * hookProd S = fact (vertices S).length
  | node cs => by
    refine ⟨vertices_nodup _, ?_⟩
    have hf := hook_forest 0 (cs.map vertices) (by
      intro V hV
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
      exact hook_aux c)
    let W := withIdx 0 (cs.map vertices)
    have hW : ∀ w ∈ W, w ≠ [] := fun w hw => ne_nil_of_mem_withIdx hw
    unfold hookProd
    rw [vertices]
    show ext pre ([] :: W) * hooks ([] :: W) ([] :: W) = fact (W.length + 1)
    rw [ext_cons_bot pre (fun h => hW [] h rfl) (fun w hw => ⟨by simp [pre],
      by simpa [pre] using hW w hw⟩)]
    have : hooks ([] :: W) ([] :: W) = (W.length + 1) * hooks W W := by
      unfold hooks
      rw [List.map_cons, prodList']
      congr 1
      · simp [pre]
      · apply prodList'_map_congr
        intro u hu
        simp [pre, hW u hu]
    rw [this, fact]
    show ext pre W * ((W.length + 1) * hooks W W) = (W.length + 1) * fact W.length
    rw [← hf]; ac_rfl
termination_by S => S.size
decreasing_by exact size_lt_of_mem hc

/-- **Prop. `prop:cadenasgen`(ii)** (Knuth's hook formula), multiplied out:
`e(S,C) · ∏_{v ∈ V(S)} h_v = n_S!`. -/
theorem hook_formula (S : Tree) : linExtCount S C * hookProd S = fact (vertices S).length := by
  rw [linExtCount_C]; exact (hook_aux S).2

/-- **Prop. `prop:cadenasgen`(ii)** as stated: `e(S,C) = n_S! / ∏_{v} h_v`. -/
theorem hook_formula_div (S : Tree) : linExtCount S C = fact (vertices S).length / hookProd S := by
  have h := hook_formula S
  have hpos : 0 < hookProd S := by
    apply Nat.pos_of_ne_zero; intro e; rw [e] at h; have := fact_pos (vertices S).length; simp at h; omega
  exact (Nat.div_eq_of_eq_mul_left hpos h.symm).symm

/-! ## H. The walk model for a star against a linear tree -/

/-! ### Walks in `ℕ^a` -/

/-- `v + e_i`. -/
def bump (v : Nat → Nat) (i : Nat) : Nat → Nat := fun j => if j = i then v j + 1 else v j

/-- The number of walks of length `ℓ` in `ℕ^a` that start at `v = (v 0, …, v (a-1))`,
end at the origin, and use the steps `e_1, …, e_a` and `-(e_1 + ⋯ + e_a)`. -/
def walkCount (a : Nat) : Nat → (Nat → Nat) → Nat
  | 0, v => if (List.range a).all (fun i => v i == 0) then 1 else 0
  | ℓ + 1, v => sumRange (fun i => walkCount a ℓ (bump v i)) a +
      if (List.range a).all (fun i => decide (1 ≤ v i)) then walkCount a ℓ (fun j => v j - 1) else 0

/-- `|Exc_a(n)|`: the walks of length `(a+1) n` in `ℕ^a` from the origin to the
origin with steps `e_1, …, e_a` and `-(e_1 + ⋯ + e_a)`. -/
def excCount (a n : Nat) : Nat := walkCount a ((a + 1) * n) (fun _ => 0)

theorem all_range_iff {a : Nat} {p : Nat → Bool} :
    (List.range a).all p = true ↔ ∀ i, i < a → p i = true := by
  simp [List.all_eq_true, List.mem_range]

theorem sumRange_bump (v : Nat → Nat) {i : Nat} : ∀ a, i < a → sumRange (bump v i) a = sumRange v a + 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, h => by
    simp only [sumRange]
    by_cases e : i = a
    · subst e
      rw [sumRange_congr i (g := v) (fun j hj => by simp [bump]; omega)]
      simp [bump]; omega
    · rw [sumRange_bump v a (by omega)]
      have : bump v i a = v a := by simp [bump]; omega
      rw [this]; omega

theorem sumRange_pred (v : Nat → Nat) : ∀ a, (∀ j, j < a → 1 ≤ v j) →
    sumRange (fun j => v j - 1) a + a = sumRange v a
  | 0, _ => rfl
  | a + 1, h => by
    simp only [sumRange]
    have := sumRange_pred v a (fun j hj => h j (by omega))
    have := h a (by omega)
    omega

theorem exists_of_sumRange_ne_zero (f : Nat → Nat) : ∀ a, sumRange f a ≠ 0 → ∃ i, i < a ∧ f i ≠ 0
  | 0, h => absurd rfl h
  | a + 1, h => by
    simp only [sumRange] at h
    by_cases e : f a = 0
    · obtain ⟨i, hi, hf⟩ := exists_of_sumRange_ne_zero f a (by omega)
      exact ⟨i, by omega, hf⟩
    · exact ⟨a, by omega, e⟩

theorem sumRange_eq_zero (f : Nat → Nat) : ∀ a, sumRange f a = 0 → ∀ i, i < a → f i = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | a + 1, h, i, hi => by
    simp only [sumRange] at h
    by_cases e : i = a
    · subst e; omega
    · exact sumRange_eq_zero f a (by omega) i (by omega)

theorem sumRange_const (c : Nat) : ∀ a, sumRange (fun _ => c) a = a * c
  | 0 => by simp [sumRange]
  | a + 1 => by simp only [sumRange, sumRange_const c a, Nat.succ_mul]

theorem sumRange_shift (f : Nat → Nat) : ∀ a, sumRange f (a + 1) = f 0 + sumRange (fun i => f (i + 1)) a
  | 0 => by simp [sumRange]
  | a + 1 => by
    rw [sumRange, sumRange_shift f a, sumRange]; omega

/-- A walk that reaches the origin never has a coordinate exceeding the number
`(ℓ + Σ v)/(a+1)` of `-(e_1+⋯+e_a)` steps it must still take. -/
theorem walkCount_ne_zero (a : Nat) : ∀ (ℓ : Nat) (v : Nat → Nat), walkCount a ℓ v ≠ 0 →
    ∀ i, i < a → (a + 1) * v i ≤ ℓ + sumRange v a := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro v h i hi
    simp only [walkCount] at h
    split at h
    · rename_i hall
      have := (all_range_iff.mp hall) i hi
      simp at this; rw [this]; simp
    · exact absurd rfl h
  | succ ℓ ih =>
    intro v h i hi
    simp only [walkCount] at h
    by_cases hs : sumRange (fun i => walkCount a ℓ (bump v i)) a = 0
    · rw [hs, Nat.zero_add] at h
      split at h
      · rename_i hall
        have hall' := all_range_iff.mp hall
        have h1 := ih _ h i hi
        have h2 := sumRange_pred v a (fun j hj => by simpa using hall' j hj)
        have h3 : 1 ≤ v i := by simpa using hall' i hi
        have h4 : a ≤ sumRange v a := by omega
        have h5 : (a + 1) * (v i - 1) + (a + 1) = (a + 1) * v i := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      · exact absurd rfl h
    · obtain ⟨k, hk, hne⟩ := exists_of_sumRange_ne_zero _ a hs
      have h1 := ih _ hne i hi
      rw [sumRange_bump v a hk] at h1
      have : v i ≤ bump v k i := by simp only [bump]; split <;> omega
      have := Nat.mul_le_mul_left (a + 1) this
      omega

/-! ### Linear extensions of `V(L_n) × V(St_a)^op` as states -/

/-- `(j, u)` stands for the cell (height `j` in `L`, vertex `u` of `St a`),
with `u = 0` the root and `u = i + 1` the `i`-th leaf; `RW c d`: `c` before `d`. -/
def RW (c d : Nat × Nat) : Bool := decide (c.1 ≤ d.1) && (decide (d.2 = c.2) || decide (d.2 = 0))

/-- The vertex of `St a` coded by `u`. -/
def stV (u : Nat) : Vertex := if u = 0 then [] else [u - 1]

theorem stV_prefix (u u' : Nat) : stV u' <+: stV u ↔ u' = u ∨ u' = 0 := by
  unfold stV
  by_cases h' : u' = 0
  · simp [h']
  · by_cases h : u = 0
    · simp [h, h']
    · simp only [h', h, ↓reduceIte, List.cons_prefix_cons, List.nil_prefix, and_true]
      constructor
      · intro e; left; omega
      · intro e; rcases e with e | e
        · rw [e]
        · exact e.elim

theorem linExtCount_L_St_eq (a m : Nat) :
    linExtCount (L m) (St a) = ext RW (gp (List.range (m + 1)) (List.range (a + 1))) := by
  let φ : Nat × Nat → Cell := fun p => (List.replicate p.1 0, stV p.2)
  have hφ : ∀ x y, φ x = φ y → x = y := by
    intro x y h
    simp only [φ, Prod.mk.injEq] at h
    have h1 := congrArg List.length h.1
    simp only [List.length_replicate] at h1
    have h2 : x.2 = y.2 := by
      have := h.2; unfold stV at this
      split at this <;> split at this <;> simp_all <;> omega
    exact Prod.ext h1 h2
  have hperm : (cells (L m) (St a)).Perm ((gp (List.range (m + 1)) (List.range (a + 1))).map φ) := by
    apply (List.perm_ext_iff_of_nodup (cells_nodup _ _)
      (nodup_map_of_inj hφ (gp_nodup _ _ List.nodup_range List.nodup_range))).mpr
    intro c
    simp only [mem_cells, vertices_L, vertices_St, List.mem_map, List.mem_range, List.mem_cons, mem_gp]
    constructor
    · rintro ⟨⟨j, hj, h1⟩, h2⟩
      rcases h2 with h2 | ⟨i, hi, h2⟩
      · exact ⟨(j, 0), ⟨hj, by omega⟩, Prod.ext h1 (by simp [φ, stV, h2])⟩
      · exact ⟨(j, i + 1), ⟨hj, by omega⟩, Prod.ext h1 (by simp [φ, stV, ← h2])⟩
    · rintro ⟨⟨j, u⟩, ⟨hj, hu⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      simp only [φ, stV]
      split
      · left; rfl
      · right; exact ⟨u - 1, by omega, rfl⟩
  rw [linExtCount_eq_ext, ext_perm Qr _ _ _ rfl hperm, ext_map Qr φ hφ _ _ rfl]
  apply ext_congr_rel
  intro x y
  simp only [Qr, RW, φ, replicate_prefix, stV_prefix]
  simp only [Bool.decide_or]

/-- Column `u` of the cells not yet placed when `d u` of them are. -/
def col (n : Nat) (d : Nat → Nat) (u : Nat) : List (Nat × Nat) :=
  (List.range' (d u) (n - d u)).map fun j => (j, u)

/-- The cells not yet placed, columns `0, …, k-1`. -/
def cols (n : Nat) (d : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => cols n d k ++ col n d k

theorem mem_col {n : Nat} {d : Nat → Nat} {u : Nat} {c : Nat × Nat} :
    c ∈ col n d u ↔ c.2 = u ∧ d u ≤ c.1 ∧ c.1 < n := by
  simp only [col, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨c.1, ⟨h2, by omega⟩, by rw [← h1]⟩

theorem mem_cols {n : Nat} {d : Nat → Nat} {c : Nat × Nat} : ∀ {k : Nat},
    c ∈ cols n d k ↔ c.2 < k ∧ d c.2 ≤ c.1 ∧ c.1 < n
  | 0 => by simp [cols]
  | k + 1 => by
    rw [cols, List.mem_append, mem_cols, mem_col]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, h2, h3⟩
      · subst h1; exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases e : c.2 = k
      · right; subst e; exact ⟨rfl, h2, h3⟩
      · left; exact ⟨by omega, h2, h3⟩

theorem cols_nodup (n : Nat) (d : Nat → Nat) : ∀ k, (cols n d k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [cols, List.nodup_append]
    refine ⟨cols_nodup n d k, nodup_map_of_inj (fun a b h => by simpa using h) (List.nodup_range' _), ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := (mem_cols.mp hx).1
    have h2 := (mem_col.mp hy).1
    omega

/-- Place one more cell in column `w`. -/
def upd (d : Nat → Nat) (w : Nat) : Nat → Nat := fun u => if u = w then d u + 1 else d u

theorem del_cols {n : Nat} {d : Nat → Nat} {w : Nat} (hw : d w < n) :
    ∀ k, del (d w, w) (cols n d k) = cols n (upd d w) k
  | 0 => rfl
  | k + 1 => by
    rw [cols, cols, del, List.filter_append]
    show del (d w, w) (cols n d k) ++ del (d w, w) (col n d k) = _
    rw [del_cols hw k]
    congr 1
    by_cases e : k = w
    · subst e
      have h1 : n - d k = (n - (d k + 1)) + 1 := by omega
      unfold col del
      rw [h1, List.range'_succ, List.map_cons, List.filter_cons]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, upd]
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := (List.mem_range'_1.mp hj).1
      simp; omega
    · have hd : upd d w k = d k := by simp [upd, e]
      unfold col
      rw [hd]
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp; omega

theorem sumList_cols (n : Nat) (d : Nat → Nat) (F : Nat × Nat → Nat) :
    ∀ k, sumList ((cols n d k).map F) = sumRange (fun u => sumList ((col n d u).map F)) k
  | 0 => rfl
  | k + 1 => by rw [cols, List.map_append, sumList_append, sumList_cols n d F k, sumRange]

/-- In each column only the lowest remaining cell can be minimal. -/
theorem sumList_col (n : Nat) (d : Nat → Nat) (u : Nat) (F : Nat × Nat → Nat)
    (hF : ∀ j, d u < j → j < n → F (j, u) = 0) :
    sumList ((col n d u).map F) = if d u < n then F (d u, u) else 0 := by
  unfold col
  by_cases h : d u < n
  · rw [ite_pos' h]
    have h1 : n - d u = (n - (d u + 1)) + 1 := by omega
    rw [h1, List.range'_succ, List.map_cons, List.map_cons, sumList]
    rw [sumList_map_zero_on (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range'_1.mp hj
      exact hF j (by omega) (by omega))]
    simp
  · rw [ite_neg' h]
    have : n - d u = 0 := by omega
    rw [this]; rfl

/-- States `d` reachable from the empty set: the root column is never ahead. -/
def Valid (a n : Nat) (d : Nat → Nat) : Prop := d 0 ≤ n ∧ ∀ i, i < a → d 0 ≤ d (i + 1) ∧ d (i + 1) ≤ n

theorem sumRange_upd (n : Nat) (d : Nat → Nat) {w : Nat} (hw : d w < n) :
    ∀ k, w < k → sumRange (fun u => n - upd d w u) k + 1 = sumRange (fun u => n - d u) k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [sumRange]
    by_cases e : w = k
    · subst e
      rw [sumRange_congr w (g := fun u => n - d u) (fun j hj => by
        have : j ≠ w := by omega
        simp [upd, this])]
      simp [upd]; omega
    · have := sumRange_upd n d hw k (by omega)
      have h2 : upd d w k = d k := by simp [upd]; omega
      rw [h2]; omega

theorem ext_cols_walk (a n : Nat) : ∀ (ℓ : Nat) (d : Nat → Nat), Valid a n d →
    sumRange (fun u => n - d u) (a + 1) = ℓ →
    ext RW (cols n d (a + 1)) = walkCount a ℓ (fun i => d (i + 1) - d 0) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro d hd hℓ
    have hz := sumRange_eq_zero _ _ hℓ
    have hnil : cols n d (a + 1) = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
      have := mem_cols.mp hc
      have := hz c.2 this.1; omega
    rw [hnil, ext_nil, walkCount, ite_pos']
    apply all_range_iff.mpr
    intro i hi
    have h1 : n - d 0 = 0 := hz 0 (by omega)
    have h2 : n - d (i + 1) = 0 := hz (i + 1) (by omega)
    have := hd.2 i hi
    simp; omega
  | succ ℓ ih =>
    intro d hd hℓ
    let xs := cols n d (a + 1)
    let v : Nat → Nat := fun i => d (i + 1) - d 0
    have hd0 : d 0 < n := by
      apply Nat.lt_of_not_le; intro h
      have : sumRange (fun u => n - d u) (a + 1) = 0 := by
        rw [sumRange_shift]
        rw [sumRange_congr a (g := fun _ => 0) (fun i hi => by have := hd.2 i hi; show n - d (i + 1) = 0; omega)]
        rw [sumRange_const]; simp; omega
      omega
    have hx0 : (d 0, 0) ∈ xs := mem_cols.mpr ⟨by omega, Nat.le_refl _, hd0⟩
    have hne : xs ≠ [] := fun e => by rw [e] at hx0; exact absurd hx0 List.not_mem_nil
    -- the identity `ℓ + 1 + Σ v = (a + 1) (n - d 0)`
    have hid : ℓ + 1 + sumRange v a = (a + 1) * (n - d 0) := by
      rw [← hℓ, sumRange_shift, Nat.add_assoc, ← sumRange_add]
      rw [sumRange_congr a (g := fun _ => n - d 0) (fun i hi => by have := hd.2 i hi; simp [v]; omega)]
      rw [sumRange_const, Nat.succ_mul]; omega
    have hIH : ∀ w, w < a + 1 → d w < n → Valid a n (upd d w) →
        ext RW (cols n (upd d w) (a + 1)) = walkCount a ℓ (fun i => upd d w (i + 1) - upd d w 0) := by
      intro w hw hdw hv
      apply ih _ hv
      have := sumRange_upd n d hdw (a + 1) hw
      omega
    rw [ext_sum RW hne, sumList_cols, sumRange_shift, walkCount, Nat.add_comm]
    congr 1
    · -- leaves
      apply sumRange_congr
      intro i hi
      have hleaf : ∀ j, d (i + 1) < j → j < n → (fun x => if isMinB RW xs x = true then ext RW (del x xs) else 0)
          (j, i + 1) = 0 := by
        intro j hj hjn
        have : isMinB RW xs (j, i + 1) = false := by
          cases hm : isMinB RW xs (j, i + 1)
          · rfl
          · have hd1 := (hd.2 i hi).2
            have := (isMinB_iff.mp hm) (d (i + 1), i + 1) (mem_cols.mpr ⟨by omega, Nat.le_refl _, by omega⟩)
              (by simp; omega)
            simp [RW] at this; omega
        simp [this]
      rw [sumList_col n d (i + 1) _ hleaf]
      by_cases hlt : d (i + 1) < n
      · rw [ite_pos' hlt]
        have hmin : isMinB RW xs (d (i + 1), i + 1) = true := by
          rw [isMinB_iff]
          intro y hy hne
          have hy' := mem_cols.mp hy
          simp only [RW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases e : y.2 = i + 1
          · left; intro hle
            rw [e] at hy'
            apply hne; apply Prod.ext <;> simp <;> omega
          · right; simp; omega
        rw [ite_pos' hmin, del_cols hlt]
        have hv : Valid a n (upd d (i + 1)) := by
          refine ⟨by simp [upd]; omega, fun j hj => ?_⟩
          have := hd.2 j hj
          by_cases e : j = i
          · subst e; refine ⟨?_, ?_⟩ <;> simp [upd] <;> omega
          · have : j + 1 ≠ i + 1 := by omega
            refine ⟨?_, ?_⟩ <;> simp [upd, e] <;> omega
        rw [hIH (i + 1) (by omega) hlt hv]
        congr 1
        funext j
        have := hd.2 i hi
        by_cases e : j = i
        · subst e; simp [upd, bump]; omega
        · have : j + 1 ≠ i + 1 := by omega
          simp [upd, bump, e]
      · rw [ite_neg' hlt]
        symm
        apply Nat.eq_zero_of_not_pos
        intro hpos
        have h1 := walkCount_ne_zero a ℓ (bump v i) (Nat.ne_of_gt hpos) i hi
        rw [sumRange_bump v a hi] at h1
        have hdn : d (i + 1) = n := by have := (hd.2 i hi).2; omega
        have : bump v i i = n - d 0 + 1 := by simp [bump, v, hdn]
        rw [this, Nat.mul_add] at h1
        omega
    · -- the root
      have hroot : ∀ j, d 0 < j → j < n → (fun x => if isMinB RW xs x = true then ext RW (del x xs) else 0)
          (j, 0) = 0 := by
        intro j hj _
        have : isMinB RW xs (j, 0) = false := by
          cases hm : isMinB RW xs (j, 0)
          · rfl
          · have := (isMinB_iff.mp hm) (d 0, 0) hx0 (by simp; omega)
            simp [RW] at this; omega
        simp [this]
      rw [sumList_col n d 0 _ hroot, ite_pos' hd0]
      have hcond : isMinB RW xs (d 0, 0) = (List.range a).all (fun i => decide (1 ≤ v i)) := by
        apply Bool.eq_iff_iff.mpr
        rw [isMinB_iff, all_range_iff]
        constructor
        · intro h i hi
          have := hd.2 i hi
          by_cases e : d (i + 1) = d 0
          · exfalso
            have := h (d (i + 1), i + 1) (mem_cols.mpr ⟨by omega, Nat.le_refl _, by omega⟩)
              (by simp)
            simp [RW] at this; omega
          · simp [v]; omega
        · intro h y hy hne
          have hy' := mem_cols.mp hy
          simp only [RW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left; intro hle
          by_cases e : y.2 = 0
          · apply hne; apply Prod.ext <;> simp <;> rw [e] at hy' <;> omega
          · have := h (y.2 - 1) (by omega)
            simp [v] at this
            have e2 : y.2 - 1 + 1 = y.2 := by omega
            rw [e2] at this; omega
      rw [hcond]
      split
      · rename_i hc
        have hc' := all_range_iff.mp hc
        rw [del_cols hd0]
        have hv : Valid a n (upd d 0) := by
          refine ⟨by simp [upd]; omega, fun j hj => ?_⟩
          have := hd.2 j hj
          have := hc' j hj
          simp [upd, v] at this ⊢; omega
        rw [hIH 0 (by omega) hd0 hv]
        congr 1
      · rfl

/-- **Theorem `teo:caminos`**, in the orientation of the proof:
`e(L_n, St_a) = |Exc_a(n)|` (paper's `L_n` = Lean `L (n-1)`, here `n = m + 1`;
`a = 0` is allowed). -/
theorem linExtCount_L_St (a m : Nat) : linExtCount (L m) (St a) = excCount a (m + 1) := by
  rw [linExtCount_L_St_eq]
  have hperm : (gp (List.range (m + 1)) (List.range (a + 1))).Perm (cols (m + 1) (fun _ => 0) (a + 1)) := by
    apply (List.perm_ext_iff_of_nodup (gp_nodup _ _ List.nodup_range List.nodup_range)
      (cols_nodup _ _ _)).mpr
    intro c
    simp only [mem_gp, mem_cols, List.mem_range]
    omega
  rw [ext_perm RW _ _ _ rfl hperm,
    ext_cols_walk a (m + 1) _ _ ⟨by omega, fun i _ => ⟨by omega, by omega⟩⟩ rfl, excCount]
  rw [sumRange_const]
  rfl

/-- **Theorem `teo:caminos`**: `e(St_a, L_n) = e(L_n, St_a) = |Exc_a(n)|` for `n ≥ 1`
(Lean: `L m` with `n = m + 1`). -/
theorem linExtCount_St_L (a m : Nat) : linExtCount (St a) (L m) = excCount a (m + 1) := by
  rw [linExtCount_comm]; exact linExtCount_L_St a m

/-! ## I. The word model of `ShuffleGrowth` computes `e(S, L_n)`

Let `V = vertices S`, `m = |V|`, and number the vertices by their position in
`V`.  The constraint list `chainCs S` has the pairs `(a, b)` of indices `< m`
with `a ≠ b` and `V[a]` a prefix of `V[b]` (`V[a]` a strict ancestor of `V[b]`).
`linExtCount_L_word : linExtCount S (L k) = ShuffleGrowth.e (chainCs S) m (k + 1)`:
a state `x` of the word model (`x i` = letters `i` used) corresponds to the set
of cells `(V[i], j)` with `j + x i ≥ k + 1` already placed. -/

section WordLink

/-- `ShuffleGrowth.sumR` and `sumRange` are the same function. -/
theorem sumRange_eq_sumR (f : Nat → Nat) : ∀ m, sumRange f m = _root_.sumR f m
  | 0 => rfl
  | m + 1 => by simp only [sumRange, _root_.sumR, sumRange_eq_sumR f m]

theorem map_getD_range {β : Type} (d : β) : ∀ l : List β,
    (List.range l.length).map (fun i => l.getD i d) = l
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact map_getD_range d l

theorem getD_mem {β : Type} (d : β) : ∀ (l : List β) (i : Nat), i < l.length → l.getD i d ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => List.mem_cons_self
  | a :: l, i + 1, h => List.mem_cons_of_mem _ (getD_mem d l i (by simpa using h))

theorem getD_inj {β : Type} (d : β) : ∀ (l : List β), l.Nodup → ∀ i j, i < l.length →
    j < l.length → l.getD i d = l.getD j d → i = j
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, hnd, i, j, hi, hj, e => by
    obtain ⟨hnd1, hnd2⟩ := List.nodup_cons.mp hnd
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at e
        exact absurd (e ▸ getD_mem d l j (by omega)) hnd1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at e
        exact absurd (e ▸ getD_mem d l i (by omega)) hnd1
      | succ j =>
        simp only [List.getD_cons_succ] at e
        rw [getD_inj d l hnd2 i j (by omega) (by omega) e]

theorem gp_map_left {β β' γ : Type} (g : β → β') (ss : List β) (ts : List γ) :
    gp (ss.map g) ts = (gp ss ts).map fun p => (g p.1, p.2) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [gp, ih]

theorem sumList_gp {β γ : Type} (ss : List β) (ts : List γ) (g : β × γ → Nat) :
    sumList ((gp ss ts).map g) = sumList (ss.map fun s => sumList (ts.map fun t => g (s, t))) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [gp, List.map_append, sumList_append, List.map_map, ih,
      List.map_cons, sumList]; rfl

theorem sumList_range_single (a c : Nat) : ∀ n,
    sumList ((List.range n).map fun j => if j = a then c else 0) = if a < n then c else 0
  | 0 => by simp [sumList]
  | n + 1 => by
    rw [List.range_succ, List.map_append, sumList_append, sumList_range_single a c n]
    simp only [List.map_cons, List.map_nil, sumList]
    by_cases h1 : a < n
    · simp [h1, show a < n + 1 by omega, show n ≠ a by omega]
    · by_cases h2 : a = n
      · subst h2; simp
      · simp [h1, show ¬ a < n + 1 by omega, show n ≠ a by omega]

/-- `ext` under a relabelling that is injective on the list. -/
theorem ext_map_on {α β : Type} [DecidableEq α] [DecidableEq β] (r : β → β → Bool) (f : α → β) :
    ∀ (n : Nat) (xs : List α), xs.length = n → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) →
    ext r (xs.map f) = ext (fun a b => r (f a) (f b)) xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro xs hn hf
  have hmin : ∀ x ∈ xs, isMinB r (xs.map f) (f x) = isMinB (fun a b => r (f a) (f b)) xs x := by
    intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [isMinB_iff, isMinB_iff]
    constructor
    · intro h y hy hne
      exact h (f y) (List.mem_map_of_mem hy) (fun e => hne (hf _ hy _ hx e))
    · intro h y' hy' hne
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      exact h y hy (fun e => hne (e ▸ rfl))
  have hdel : ∀ x ∈ xs, del (f x) (xs.map f) = (del x xs).map f := by
    intro x hx
    simp only [del, List.filter_map]
    congr 1
    apply List.filter_congr
    intro y hy
    simp only [Function.comp, ne_eq, decide_not]
    by_cases e : y = x
    · subst e; simp
    · have : f y ≠ f x := fun h => e (hf _ hy _ hx h)
      simp [e, this]
  rw [ext_eq, ext_eq]
  by_cases hx : xs = []
  · subst hx; rfl
  · have hx' : xs.map f ≠ [] := by simpa using hx
    rw [ite_neg' hx, ite_neg' hx', List.filter_map, List.map_map]
    rw [List.filter_congr (p := isMinB r (List.map f xs) ∘ f)
      (q := isMinB (fun a b => r (f a) (f b)) xs) (fun x hx => hmin x hx)]
    apply sumList_map_congr
    intro x hxm
    have hxm' := (List.mem_filter.mp hxm).1
    simp only [Function.comp, hdel x hxm']
    exact ih _ (hn ▸ length_del_lt hxm') _ rfl (fun a ha b hb => hf a (mem_del.mp ha).1 b
      (mem_del.mp hb).1)

/-- The vertex with index `i`. -/
def vx (S : Tree) (i : Nat) : Vertex := (vertices S).getD i []

/-- **The constraint list of `S`**: pairs of indices `(a, b)`, `a ≠ b`, with
`V[a]` an ancestor of `V[b]` (indices are positions in `vertices S`). -/
def chainCs (S : Tree) : List (Nat × Nat) :=
  (gp (List.range (vertices S).length) (List.range (vertices S).length)).filter
    fun p => decide (p.1 ≠ p.2) && decide (vx S p.1 <+: vx S p.2)

theorem mem_chainCs {S : Tree} {p : Nat × Nat} : p ∈ chainCs S ↔
    p.1 < (vertices S).length ∧ p.2 < (vertices S).length ∧ p.1 ≠ p.2 ∧ vx S p.1 <+: vx S p.2 := by
  simp only [chainCs, List.mem_filter, mem_gp, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The order of `V(S) × V(L_k)^op` on index cells `(i, j)`. -/
def RI (S : Tree) (c d : Nat × Nat) : Bool := decide (vx S c.1 <+: vx S d.1) && decide (d.2 ≤ c.2)

/-- The cells not yet placed in state `x`: `(i, j)` with `j + x i < n`. -/
def remI (S : Tree) (n : Nat) (x : Nat → Nat) : List (Nat × Nat) :=
  (gp (List.range (vertices S).length) (List.range n)).filter fun c => decide (c.2 + x c.1 < n)

theorem mem_remI {S : Tree} {n : Nat} {x : Nat → Nat} {c : Nat × Nat} :
    c ∈ remI S n x ↔ c.1 < (vertices S).length ∧ c.2 + x c.1 < n := by
  simp only [remI, List.mem_filter, mem_gp, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

theorem sumList_remI (S : Tree) (n : Nat) (x : Nat → Nat) (g : Nat × Nat → Nat) :
    sumList ((remI S n x).map g) = _root_.sumR (fun i => sumList ((List.range n).map
      fun j => if j + x i < n then g (i, j) else 0)) (vertices S).length := by
  rw [remI, sumList_filter_ite, sumList_gp, sumList_map_range, sumRange_eq_sumR]
  apply _root_.sumR_congr
  intro i _
  apply sumList_map_congr
  intro j _
  simp only [decide_eq_true_eq]

theorem vx_strict {S : Tree} {a b : Nat} (ha : a < (vertices S).length)
    (hb : b < (vertices S).length) (hab : a ≠ b) : vx S a ≠ vx S b :=
  fun e => hab (getD_inj [] _ (vertices_nodup S) a b ha hb e)

/-- The minimal remaining cells are the tops of the columns whose letter may be used. -/
theorem isMinB_remI {S : Tree} {n : Nat} {x : Nat → Nat}
    (hok : _root_.ok (chainCs S) x = true) {i j : Nat} (hc : (i, j) ∈ remI S n x) :
    isMinB (RI S) (remI S n x) (i, j) =
      (decide (j + 1 + x i = n) && _root_.ok (chainCs S) (_root_.upd x i)) := by
  have hc' := mem_remI.mp hc
  simp only at hc'
  have hok' := _root_.ok_iff.mp hok
  apply Bool.eq_iff_iff.mpr
  rw [isMinB_iff, Bool.and_eq_true, decide_eq_true_eq, _root_.ok_iff]
  constructor
  · intro h
    have htop : j + 1 + x i = n := by
      apply Classical.byContradiction; intro hne
      have := h (i, j + 1) (mem_remI.mpr ⟨hc'.1, by simp only; omega⟩)
        (by simp only [ne_eq, Prod.mk.injEq]; omega)
      simp [RI] at this
    refine ⟨htop, ?_⟩
    intro p hp
    have hp' := mem_chainCs.mp hp
    by_cases h2 : p.2 = i
    · have h1 : p.1 ≠ i := by omega
      rw [h2, _root_.upd_self, _root_.upd_ne h1]
      apply Classical.byContradiction; intro hlt
      have := h (p.1, j) (mem_remI.mpr ⟨hp'.1, by simp only; omega⟩)
        (by simp only [ne_eq, Prod.mk.injEq]; omega)
      simp only [RI, Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
      rcases this with h3 | h3
      · exact h3 (h2 ▸ hp'.2.2.2)
      · exact h3 (Nat.le_refl _)
    · have := hok' p hp
      rw [_root_.upd_ne h2]
      by_cases h1 : p.1 = i
      · rw [h1, _root_.upd_self]; rw [h1] at this; omega
      · rw [_root_.upd_ne h1]; exact this
  · rintro ⟨htop, hup⟩ ⟨a, b⟩ hy hne
    have hy' := mem_remI.mp hy
    simp only at hy'
    cases hq : RI S (a, b) (i, j)
    · rfl
    · exfalso
      simp only [RI, Bool.and_eq_true, decide_eq_true_eq] at hq
      by_cases hai : a = i
      · subst hai
        apply hne; simp only [Prod.mk.injEq, true_and]; omega
      · have hp : (a, i) ∈ chainCs S := mem_chainCs.mpr ⟨hy'.1, hc'.1, hai, hq.1⟩
        have := hup _ hp
        simp only [_root_.upd_self, _root_.upd_ne hai] at this
        omega

theorem del_remI {S : Tree} {n : Nat} {x : Nat → Nat} {i j : Nat} (htop : j + 1 + x i = n) :
    del (i, j) (remI S n x) = remI S n (_root_.upd x i) := by
  simp only [del, remI, List.filter_filter]
  apply List.filter_congr
  intro ⟨a, b⟩ _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, Prod.mk.injEq]
  by_cases hai : a = i
  · subst hai; rw [_root_.upd_self]; omega
  · rw [_root_.upd_ne hai]; simp [hai]

/-- The state recursion: `ext` of the remaining cells is the number of valid paths. -/
theorem ext_remI_paths (S : Tree) (n : Nat) (hn : 1 ≤ n) : ∀ (f : Nat) (x : Nat → Nat),
    (∀ i, i < (vertices S).length → x i ≤ n) → _root_.ok (chainCs S) x = true →
    _root_.dist (vertices S).length x (fun _ => n) = f →
    ext (RI S) (remI S n x) = _root_.paths (chainCs S) (vertices S).length f x (fun _ => n) := by
  intro f
  induction f with
  | zero =>
    intro x hle _ hd
    have heq := _root_.eq_of_dist_zero hd hle
    have : remI S n x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have h1 := mem_remI.mp hc
      have h2 := heq c.1 h1.1
      omega
    rw [this, ext_nil]; rfl
  | succ f ih =>
    intro x hle hok hd
    have hne : remI S n x ≠ [] := by
      intro h0
      have : _root_.dist (vertices S).length x (fun _ => n) = 0 := by
        unfold _root_.dist
        rw [_root_.sumR_congr _ (g := fun _ => 0) ?_, _root_.sumR_const, Nat.mul_zero]
        intro i hi
        show n - x i = 0
        apply Classical.byContradiction; intro hpos
        have hm : (i, n - 1 - x i) ∈ remI S n x := mem_remI.mpr ⟨hi, by simp only; omega⟩
        rw [h0] at hm; exact List.not_mem_nil hm
      omega
    rw [ext_sum _ hne, _root_.paths_succ, sumList_remI]
    apply _root_.sumR_congr
    intro i hi
    rw [sumList_map_congr (g := fun j => if j = n - 1 - x i then
      (if x i < n ∧ _root_.ok (chainCs S) (_root_.upd x i) = true then
        _root_.paths (chainCs S) (vertices S).length f (_root_.upd x i) (fun _ => n)
        else 0) else 0) ?_, sumList_range_single, ite_pos' (by omega)]
    intro j _
    by_cases hj : j + x i < n
    · have hc : (i, j) ∈ remI S n x := mem_remI.mpr ⟨hi, hj⟩
      rw [ite_pos' hj, isMinB_remI hok hc]
      by_cases htop : j + 1 + x i = n
      · have hj' : j = n - 1 - x i := by omega
        have hxi : x i < n := by omega
        rw [decide_eq_true htop, Bool.true_and, ite_pos' hj']
        by_cases hup : _root_.ok (chainCs S) (_root_.upd x i) = true
        · rw [ite_pos' hup, ite_pos' ⟨hxi, hup⟩, del_remI htop]
          refine ih _ ?_ hup ?_
          · intro i' hi'
            by_cases e : i' = i
            · subst e; rw [_root_.upd_self]; omega
            · rw [_root_.upd_ne e]; exact hle i' hi'
          · have := _root_.dist_upd (d := fun _ => n) hi hxi
            omega
        · simp [hup]
      · have hj' : j ≠ n - 1 - x i := by omega
        simp [htop, hj']
    · have hj' : ¬ (j = n - 1 - x i ∧ x i < n) := by omega
      rw [ite_neg' hj]
      by_cases e : j = n - 1 - x i
      · have : ¬ x i < n := fun h => hj' ⟨e, h⟩
        simp [e, this]
      · simp [e]

/-- **The word model computes `e(S, L_n)`.**  With `m = n_S` letters (the
vertices of `S`, numbered by their position in `vertices S`) and the
constraints `chainCs S` (`x b ≤ x a` whenever `V[a]` is a strict ancestor of
`V[b]`): `e(S, L_{k+1}) = e cs m (k+1)` (Lean's `L k` has `k + 1` vertices). -/
theorem linExtCount_L_word (S : Tree) (k : Nat) :
    linExtCount S (L k) = _root_.e (chainCs S) (vertices S).length (k + 1) := by
  have hV : (List.range (vertices S).length).map (vx S) = vertices S := map_getD_range [] _
  rw [linExtCount_L_eq]
  conv => lhs; rw [← hV]
  rw [gp_map_left, ext_map_on R2 (fun p : Nat × Nat => (vx S p.1, p.2)) _ _ rfl ?_]
  · have hR : (fun a b : Nat × Nat => R2 (vx S a.1, a.2) (vx S b.1, b.2)) = RI S := rfl
    have hfull : gp (List.range (vertices S).length) (List.range (k + 1)) =
        remI S (k + 1) (fun _ => 0) := by
      rw [remI]; symm
      apply List.filter_eq_self.mpr
      intro c hc
      have := (mem_gp.mp hc).2
      simp only [List.mem_range] at this
      simp; omega
    rw [hR, hfull]
    unfold _root_.e
    apply ext_remI_paths S (k + 1) (by omega)
    · intro i _; omega
    · exact _root_.ok_iff.mpr fun p _ => Nat.le_refl _
    · rw [_root_.dist_const, Nat.sub_zero]
  · intro a ha b hb e
    simp only [Prod.mk.injEq] at e
    have ha' := mem_gp.mp ha
    have hb' := mem_gp.mp hb
    simp only [List.mem_range] at ha' hb'
    exact Prod.ext (getD_inj [] _ (vertices_nodup S) _ _ ha'.1 hb'.1 e.1) e.2

/-- The depth `D_S = max_v |v|` of `S`. -/
def depthMax (S : Tree) : Nat := ((vertices S).map List.length).foldr max 0

theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, List.Mem.head _ => Nat.le_max_left _ _
  | _ :: _, List.Mem.tail _ h => Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

/-- The constraints of `chainCs S` are strictly graded by `h i = D_S - |V[i]|`. -/
theorem chainCs_graded (S : Tree) :
    (∀ p ∈ chainCs S, p.1 < (vertices S).length ∧ p.2 < (vertices S).length) ∧
    (∀ i, depthMax S - (vx S i).length ≤ depthMax S) ∧
    (∀ p ∈ chainCs S, depthMax S - (vx S p.2).length < depthMax S - (vx S p.1).length) := by
  refine ⟨fun p hp => ⟨(mem_chainCs.mp hp).1, (mem_chainCs.mp hp).2.1⟩,
    fun i => Nat.sub_le _ _, ?_⟩
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := mem_chainCs.mp hp
  have hne := vx_strict h1 h2 h3
  have hlen : (vx S p.1).length < (vx S p.2).length := by
    have := h4.length_le
    apply Nat.lt_of_le_of_ne this
    intro e; exact hne (h4.eq_of_length e)
  have hD : (vx S p.2).length ≤ depthMax S :=
    le_foldr_max (List.mem_map.mpr ⟨_, getD_mem [] _ _ h2, rfl⟩)
  omega

/-- **`γ(S) = n_S^{n_S}` for genuine maximal chains** (lower bound in integer
form, `growth.tex`, Thm. `teo:gamma`(i)+(ii); the upper bound is
`linExtCount_L_upper`): with `m = n_S` and `D = D_S` (maximal depth), for all
`k, N ≥ 1`, `m^(m k N) ≤ (m k + 1)^((m-1) N) · e(S, L_{k(N+D)})` (Lean's
`L (j - 1)` is the paper's `L_j`). -/
theorem linExtCount_L_growth (S : Tree) (k N : Nat) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (vertices S).length ^ ((vertices S).length * k * N) ≤
      ((vertices S).length * k + 1) ^ (((vertices S).length - 1) * N) *
        linExtCount S (L (k * (N + depthMax S) - 1)) := by
  obtain ⟨hcs, hD, hh⟩ := chainCs_graded S
  have hm : 1 ≤ (vertices S).length :=
    List.length_pos_of_mem (root_mem_vertices S)
  have hpos : 1 ≤ k * (N + depthMax S) := Nat.mul_pos hk (by omega)
  rw [linExtCount_L_word, Nat.sub_add_cancel hpos]
  exact _root_.growth_lower_pow hcs _ _ hD hh hm k N

/-- The paper's upper bound in **Prop. `prop:cadenasgen`(iv)** with the
multinomial coefficient: `e(S, L_n) (n!)^{n_S} ≤ (n_S n)!` (`n = k + 1`). -/
theorem linExtCount_L_upper_multinomial (S : Tree) (k : Nat) :
    linExtCount S (L k) * _root_.fact (k + 1) ^ (vertices S).length ≤
      _root_.fact ((vertices S).length * (k + 1)) := by
  rw [linExtCount_L_word]; exact _root_.e_upper_multinomial (k + 1)

end WordLink
/-! ## Checks -/

example : excCount 2 1 = 2 ∧ excCount 2 2 = 16 ∧ excCount 2 3 = 192 ∧ excCount 2 4 = 2816 := by
  native_decide

example : excCount 1 1 = 1 ∧ excCount 1 2 = 2 ∧ excCount 1 3 = 5 ∧ excCount 1 4 = 14 := by native_decide

example : excCount 3 2 = 288 ∧ linExtCount (St 3) (L 1) = 288 := by native_decide

example : linExtCount (St 2) (L 2) = 192 ∧ linExtCount (L 2) (St 2) = 192 := by native_decide

example : linExtCount (St 2) (St 2) = 1064 := by native_decide

example : hookProd (St 3) = 4 ∧ linExtCount (St 3) C = 6 := by native_decide

example : hookProd (L 3) = 24 ∧ linExtCount (L 3) C = 1 := by native_decide

example : chainCs (St 2) = [(0, 1), (0, 2)] := by native_decide

example : chainCs (node [C, L 1]) = [(0, 1), (0, 2), (0, 3), (2, 3)] := by native_decide

/-- The four-vertex tree root–leaf, root–(vertex–leaf): `e(S, L_2) = 91` both ways. -/
example : _root_.e (chainCs (node [C, L 1])) 4 2 = 91 ∧
    linExtCount (node [C, L 1]) (L 1) = 91 := by native_decide

example : (List.range 3).map (fun n => _root_.e (chainCs (St 2)) 3 (n + 1)) = [2, 16, 192] :=
  by native_decide

end Tree
end
