/-!
# Rows and columns of `X × Q` are positively correlated (Lean 4 core, no Mathlib)

Companion of `latex/extensiones/borradores/correlation2.tex`, which proves, for
finite posets `X`, `Q` with `n` and `m` elements,

  `e(X × Q) / (nm)! ≥ (e(X)/n!)^m · (e(Q)/m!)^n`,

through the discrete inequality `Ω_{X×Q}(K) · (m!)^n ≥ Ω_X(K)^m · e(Q)^n`.
The proof has four steps: (1) Ahlswede–Daykin makes the completion counts
`N_k` log-supermodular; (2) log-supermodularity (TP2) gives stochastic
dominance of the conditional laws; (3) hence the sequential quantile
(Rosenblatt) map `T` is monotone; (4) a monotone `T` sends arrays with
`Q`-monotone columns to arrays with `Q`-monotone columns. Self-contained, no
imports. Formalised here:

* **`cdf_dom`** (step 2): if `A t' · B t ≤ A t · B t'` for all `t < t'`, then
  `(∑_{t<s} B)(∑_{t<K} A) ≤ (∑_{t<s} A)(∑_{t<K} B)` for `s ≤ K`, i.e. the law
  with weights `A` has the larger distribution function;
* `mono_max`, `mono_min`: order-preserving maps are closed under pointwise
  `max`/`min` (the sublattice property used in step 1);
* `firstAux_anti`, `quant_le_of`, `quant_mono_level`, **`quant_mono_dist`**, **`seqT_mono`**
  (step 3): the quantile map is monotone in the level and in the law, and the
  sequential quantile map built from dominance-ordered conditional weights is
  coordinatewise monotone;
* **`transport_cols`** (step 4) and **`seqT_cols`** (steps 3 and 4: the
  coupled rows have `Q`-monotone columns whenever the level arrays do);
* certificates (kernel `decide`, no `native_decide`): `ext` is the number of
  linear extensions (orderings in which every element comes after the elements
  of its predecessor mask), `ext_eq_of_run` proves the layered dynamic
  programme `runT` sound for it (`ext_N`, `ext_K22`, `ext_N_N`, `ext_N_K22`,
  `ext_K22_K22` are the counts `5`, `4`, `357660436`, `187231256`,
  `101977088`), and `corr_N_N`, `corr_N_K22`, `corr_K22_K22`
  check the inequality for the pairs of the `N` poset and the `2+2` bipartite
  poset `K22`, none of which is a forest in either orientation (the cases not
  covered by the earlier forest argument).

Not formalised: the Ahlswede–Daykin theorem, the law of the quantile map, the
probability computation and the limit `K → ∞` (see the `.tex`).
-/

namespace ShuffleCorrelation2

/-! ## Step 2: TP2 implies stochastic dominance -/

/-- `sumTo f n = ∑_{t < n} f t`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem inner_le (A B : Nat → Nat) (h : ∀ t t', t < t' → A t' * B t ≤ A t * B t') :
    ∀ s t', s ≤ t' → A t' * sumTo B s ≤ sumTo A s * B t' := by
  intro s
  induction s with
  | zero => intro t' _; simp [sumTo]
  | succ s ih =>
    intro t' hs
    have h1 := ih t' (Nat.le_of_succ_le hs)
    have h2 := h s t' hs
    simp only [sumTo, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add h1 h2

/-- Step 2 of the proof: TP2 weights give ordered distribution functions. -/
theorem cdf_dom (A B : Nat → Nat) (h : ∀ t t', t < t' → A t' * B t ≤ A t * B t') :
    ∀ s K, s ≤ K → sumTo B s * sumTo A K ≤ sumTo A s * sumTo B K := by
  intro s K hK
  induction K with
  | zero =>
    have : s = 0 := Nat.le_zero.mp hK
    subst this; simp [sumTo]
  | succ K ih =>
    rcases Nat.lt_or_eq_of_le hK with hlt | heq
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      have h2 := inner_le A B h s K (Nat.le_of_lt_succ hlt)
      simp only [sumTo, Nat.mul_add]
      have h3 : sumTo B s * A K ≤ sumTo A s * B K := by
        rw [Nat.mul_comm (sumTo B s)]; exact h2
      exact Nat.add_le_add h1 h3
    · subst heq; exact Nat.le_of_eq (Nat.mul_comm _ _)

/-! ## Step 1 (pointwise part): order-preserving maps form a sublattice -/

/-- `f` is order-preserving for the relation `r` on `{0, …, n-1}`. -/
def Mono (r : Nat → Nat → Bool) (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < n → j < n → r i j = true → f i ≤ f j

theorem mono_max (r : Nat → Nat → Bool) (n : Nat) (f g : Nat → Nat)
    (hf : Mono r n f) (hg : Mono r n g) : Mono r n (fun i => max (f i) (g i)) := by
  intro i j hi hj hr
  have := hf i j hi hj hr; have := hg i j hi hj hr; simp only; omega

theorem mono_min (r : Nat → Nat → Bool) (n : Nat) (f g : Nat → Nat)
    (hf : Mono r n f) (hg : Mono r n g) : Mono r n (fun i => min (f i) (g i)) := by
  intro i j hi hj hr
  have := hf i j hi hj hr; have := hg i j hi hj hr; simp only; omega

/-! ## Step 3: the sequential quantile map is monotone

A law on `{0, …, K-1}` is given by weights `A`; a level in `(0,1]` by `r/d`.
`quant A K r d` is the least `t < K` with `r · ∑_{s<K} A ≤ d · ∑_{s≤t} A`
(and `K` if there is none). -/

def firstAux (p : Nat → Bool) : Nat → Nat → Nat
  | t, 0 => t
  | t, n + 1 => if p t then t else firstAux p (t + 1) n

theorem firstAux_le (p : Nat → Bool) : ∀ n t t0, t ≤ t0 → t0 < t + n → p t0 = true →
    firstAux p t n ≤ t0 := by
  intro n
  induction n with
  | zero => intro t t0 h1 h2 _; omega
  | succ n ih =>
    intro t t0 h1 h2 hp
    simp only [firstAux]
    split
    · exact h1
    · rename_i hpt
      rcases Nat.lt_or_eq_of_le h1 with hlt | heq
      · exact ih (t + 1) t0 hlt (by omega) hp
      · subst heq; simp [hp] at hpt

theorem le_firstAux (p : Nat → Bool) : ∀ n u, u ≤ firstAux p u n := by
  intro n
  induction n with
  | zero => intro u; simp [firstAux]
  | succ m ihm =>
    intro u; simp only [firstAux]; split
    · exact Nat.le_refl u
    · exact Nat.le_trans (Nat.le_succ u) (ihm (u + 1))

theorem firstAux_anti (p p' : Nat → Bool) :
    ∀ n t, (∀ u, t ≤ u → u < t + n → p u = true → p' u = true) →
      firstAux p' t n ≤ firstAux p t n := by
  intro n
  induction n with
  | zero => intro t _; simp [firstAux]
  | succ n ih =>
    intro t hpp
    have hrest : ∀ u, t + 1 ≤ u → u < t + 1 + n → p u = true → p' u = true :=
      fun u h1 h2 hp => hpp u (by omega) (by omega) hp
    simp only [firstAux]
    by_cases hp : p t = true
    · simp [hp, hpp t (Nat.le_refl t) (by omega) hp]
    · have hp0 : p t = false := by simpa using hp
      rw [hp0]
      by_cases hp' : p' t = true
      · simp only [hp', ite_true, Bool.false_eq_true, ite_false]
        exact Nat.le_trans (Nat.le_succ t) (le_firstAux p n (t + 1))
      · have hp0' : p' t = false := by simpa using hp'
        rw [hp0']; simp only [Bool.false_eq_true, ite_false]; exact ih (t + 1) hrest

def quant (A : Nat → Nat) (K r d : Nat) : Nat :=
  firstAux (fun t => decide (r * sumTo A K ≤ d * sumTo A (t + 1))) 0 K

theorem quant_le_of (A : Nat → Nat) (K r d t : Nat) (ht : t < K)
    (h : r * sumTo A K ≤ d * sumTo A (t + 1)) : quant A K r d ≤ t :=
  firstAux_le _ K 0 t (Nat.zero_le t) (by omega) (by simpa using h)

/-- The quantile is monotone in the level. -/
theorem quant_mono_level (A : Nat → Nat) (K r r' d : Nat) (hr : r ≤ r') :
    quant A K r d ≤ quant A K r' d := by
  unfold quant
  apply firstAux_anti
  intro t _ _ ht
  have ht' : r' * sumTo A K ≤ d * sumTo A (t + 1) := by simpa using ht
  have : r * sumTo A K ≤ r' * sumTo A K := Nat.mul_le_mul_right _ hr
  simpa using Nat.le_trans this ht'

/-- The quantile is monotone in the law: if `B` is stochastically larger than `A`
(cross-multiplied distribution functions, as produced by `cdf_dom`), then the
quantiles of `A` are at most those of `B`. -/
theorem quant_mono_dist (A B : Nat → Nat) (K r d : Nat) (hB : 0 < sumTo B K)
    (hdom : ∀ s, s ≤ K → sumTo B s * sumTo A K ≤ sumTo A s * sumTo B K) :
    quant A K r d ≤ quant B K r d := by
  unfold quant
  apply firstAux_anti
  intro t _ htK ht
  have hB' : r * sumTo B K ≤ d * sumTo B (t + 1) := by simpa using ht
  have hd := hdom (t + 1) (by omega)
  -- r S_A S_B ≤ d F_B S_A ≤ d F_A S_B, then cancel S_B
  have e1 : r * sumTo A K * sumTo B K ≤ d * sumTo B (t + 1) * sumTo A K := by
    rw [Nat.mul_assoc, Nat.mul_comm (sumTo A K), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hB'
  have e2 : d * sumTo B (t + 1) * sumTo A K ≤ d * sumTo A (t + 1) * sumTo B K := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans e1 e2) hB
  simpa using this

/-- The sequential quantile map. `W k a` are the weights of the `k`-th
coordinate given the prefix `a` (in the paper, `t ↦ N_k(a, t)`), and `r k / d`
the `k`-th level. `pre W K d r k` holds the first `k` values (zero beyond). -/
def pre (W : Nat → (Nat → Nat) → Nat → Nat) (K d : Nat) (r : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => fun i =>
      if i < k then pre W K d r k i
      else if i = k then quant (W k (pre W K d r k)) K (r k) d else 0

def seqT (W : Nat → (Nat → Nat) → Nat → Nat) (K d : Nat) (r : Nat → Nat) (k : Nat) : Nat :=
  pre W K d r (k + 1) k

/-- Step 3: if the conditional laws increase (in the sense of `cdf_dom`) with the
prefix, the sequential quantile map is monotone in the levels. -/
theorem seqT_mono (W : Nat → (Nat → Nat) → Nat → Nat) (K d : Nat)
    (hdom : ∀ k (a b : Nat → Nat), (∀ i, a i ≤ b i) → 0 < sumTo (W k b) K →
      ∀ s, s ≤ K → sumTo (W k b) s * sumTo (W k a) K ≤ sumTo (W k a) s * sumTo (W k b) K)
    (r r' : Nat → Nat) (hr : ∀ i, r i ≤ r' i)
    (hpos : ∀ k, 0 < sumTo (W k (pre W K d r' k)) K) :
    ∀ k, seqT W K d r k ≤ seqT W K d r' k := by
  have key : ∀ k i, pre W K d r k i ≤ pre W K d r' k i := by
    intro k
    induction k with
    | zero => intro i; simp [pre]
    | succ k ih =>
      intro i
      simp only [pre]
      by_cases h1 : i < k
      · simp [h1, ih i]
      · by_cases h2 : i = k
        · simp only [h2, Nat.lt_irrefl, ↓reduceIte]
          exact Nat.le_trans (quant_mono_level _ K (r k) (r' k) d (hr k))
            (quant_mono_dist _ _ K (r' k) d (hpos k)
              (hdom k _ _ ih (hpos k)))
        · simp [h1, h2]
  intro k; exact key (k + 1) k

/-! ## Step 4: monotone maps preserve monotone columns -/

/-- Rows `Y q` (`q` in `Q`), coordinates `i`: if every column `q ↦ Y q i` is
order-preserving on `Q` and `T` is coordinatewise monotone, every column of the
transformed array `q ↦ T (Y q) k` is order-preserving on `Q`. -/
theorem transport_cols (T : (Nat → Nat) → Nat → Nat)
    (hT : ∀ y y' : Nat → Nat, (∀ i, y i ≤ y' i) → ∀ k, T y k ≤ T y' k)
    (rQ : Nat → Nat → Bool) (m : Nat) (Y : Nat → Nat → Nat)
    (hY : ∀ i, Mono rQ m (fun q => Y q i)) :
    ∀ k, Mono rQ m (fun q => T (Y q) k) := by
  intro k q q' hq hq' hr
  exact hT (Y q) (Y q') (fun i => hY i q q' hq hq' hr) k

/-- Steps 3 and 4 together: the rows `seqT W K d (Y q)` of the coupling have
`Q`-monotone columns whenever the level arrays `Y` do. -/
theorem seqT_cols (W : Nat → (Nat → Nat) → Nat → Nat) (K d : Nat)
    (hdom : ∀ k (a b : Nat → Nat), (∀ i, a i ≤ b i) → 0 < sumTo (W k b) K →
      ∀ s, s ≤ K → sumTo (W k b) s * sumTo (W k a) K ≤ sumTo (W k a) s * sumTo (W k b) K)
    (rQ : Nat → Nat → Bool) (m : Nat) (Y : Nat → Nat → Nat)
    (hpos : ∀ q k, q < m → 0 < sumTo (W k (pre W K d (Y q) k)) K)
    (hY : ∀ i, Mono rQ m (fun q => Y q i)) :
    ∀ k, Mono rQ m (fun q => seqT W K d (Y q) k) := by
  intro k q q' hq hq' hr
  exact seqT_mono W K d hdom (Y q) (Y q') (fun i => hY i q q' hq hq' hr) (fun j => hpos q' j hq') k

/-! ## Certificates

A poset on `{0, …, N-1}` is given by masks `pr`: `pr[p]` is a set of elements
that must precede `p` (e.g. its lower covers, or its strict down-set); the
order is the one generated. `cnt pr N f S` counts the ways to add the remaining
elements one at a time to the set `S` (a bitmask), each after its predecessors,
and `ext pr N = cnt pr N N 0` is the number of linear extensions. -/

def addable (pr : List Nat) (S p : Nat) : Bool :=
  !S.testBit p && (pr.getD p 0 &&& S == pr.getD p 0)

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumL xs

def full (N : Nat) : Nat := 2 ^ N - 1

def cnt (pr : List Nat) (N : Nat) : Nat → Nat → Nat
  | 0, S => if S == full N then 1 else 0
  | f + 1, S => if S == full N then 1 else
      sumL ((List.range N).map fun p => if addable pr S p then cnt pr N f (S ||| 1 <<< p) else 0)

def ext (pr : List Nat) (N : Nat) : Nat := cnt pr N N 0

/-! The layered dynamic programme: `runT` builds, from the top layer down, tables
`(S, v)`; it fails (`none`) if a needed entry is missing. -/

def sumO : List (Option Nat) → Option Nat
  | [] => some 0
  | o :: os => match o, sumO os with
    | some a, some b => some (a + b)
    | _, _ => none

def look (t : List (Nat × Nat)) (S : Nat) : Option Nat :=
  match t.find? (fun e => e.1 == S) with
  | some e => some e.2
  | none => none

def val (pr : List Nat) (N : Nat) (t : List (Nat × Nat)) (S : Nat) : Option Nat :=
  if S == full N then some 1 else
    sumO ((List.range N).map fun p => if addable pr S p then look t (S ||| 1 <<< p) else some 0)

def mapO (g : Nat → Option Nat) : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | S :: Ss => match g S, mapO g Ss with
    | some v, some t => some ((S, v) :: t)
    | _, _ => none

def runT (pr : List Nat) (N : Nat) : List (List Nat) → Option (List (Nat × Nat))
  | [] => some [(full N, 1)]
  | L :: Ls => match runT pr N Ls with
    | some t => mapO (val pr N t) L
    | none => none

def Inv (pr : List Nat) (N f : Nat) (t : List (Nat × Nat)) : Prop :=
  ∀ S v, (S, v) ∈ t → cnt pr N f S = v

theorem look_sound {pr N f t S v} (h : Inv pr N f t) (hl : look t S = some v) :
    cnt pr N f S = v := by
  unfold look at hl
  split at hl
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hS := List.find?_some he
    simp only [beq_iff_eq] at hS
    cases hl
    have := h e.1 e.2 (by simpa using hmem)
    rw [← hS]; exact this
  · cases hl

theorem sumO_sound (g : Nat → Option Nat) (c : Nat → Nat) :
    ∀ (l : List Nat) v, (∀ x w, g x = some w → c x = w) →
      sumO (l.map g) = some v → sumL (l.map c) = v := by
  intro l
  induction l with
  | nil => intro v _ h; simp [sumO] at h; simp [sumL, h]
  | cons x xs ih =>
    intro v hg h
    simp only [List.map, sumO] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [List.map, sumL]
      rw [hg x a ha, ih b hg hb]
    · cases h

theorem val_sound {pr N f t S v} (h : Inv pr N f t) (hv : val pr N t S = some v) :
    cnt pr N (f + 1) S = v := by
  unfold val at hv
  simp only [cnt]
  by_cases hS : (S == full N) = true
  · simp only [hS, ite_true] at hv ⊢; cases hv; rfl
  · simp only [hS, Bool.false_eq_true, ite_false] at hv ⊢
    apply sumO_sound _ _ _ v _ hv
    intro p w hp
    by_cases ha : addable pr S p = true
    · simp only [ha, ite_true] at hp ⊢; exact look_sound h hp
    · simp only [ha, Bool.false_eq_true, ite_false] at hp ⊢; cases hp; rfl

theorem mapO_sound {pr N f t} (h : Inv pr N f t) :
    ∀ (L : List Nat) t', mapO (val pr N t) L = some t' → Inv pr N (f + 1) t' := by
  intro L
  induction L with
  | nil => intro t' ht; simp [mapO] at ht; subst ht; intro S v hm; simp at hm
  | cons S Ss ih =>
    intro t' ht
    simp only [mapO] at ht
    split at ht
    · rename_i v t0 hv ht0
      cases ht
      intro S' v' hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨h1, h2⟩ | hm
      · subst h1; subst h2; exact val_sound h hv
      · exact ih t0 ht0 S' v' hm
    · cases ht

theorem runT_sound (pr : List Nat) (N : Nat) :
    ∀ (Ls : List (List Nat)) t, runT pr N Ls = some t → Inv pr N Ls.length t := by
  intro Ls
  induction Ls with
  | nil =>
    intro t ht; simp only [runT, Option.some.injEq] at ht; subst ht
    intro S v hm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨h1, h2⟩ := hm; subst h1; subst h2; simp [cnt]
  | cons L Ls ih =>
    intro t ht
    simp only [runT] at ht
    split at ht
    · rename_i t0 h0; exact mapO_sound (ih t0 h0) L t ht
    · cases ht

/-- Soundness of the dynamic programme: whatever layers are supplied, if it
succeeds with `N` layers its value at the empty set is `ext pr N`. -/
theorem ext_eq_of_run (pr : List Nat) (N v : Nat) (Ls : List (List Nat))
    (hl : Ls.length = N) (h : ((runT pr N Ls).bind fun t => look t 0) = some v) :
    ext pr N = v := by
  cases hr : runT pr N Ls with
  | none => rw [hr] at h; cases h
  | some t =>
    rw [hr] at h
    have := runT_sound pr N Ls t hr
    rw [hl] at this
    exact look_sound this h

/-- Layers of reachable sets (bottom first), computed forward; correctness of
these lists is not needed, only that `runT` succeeds. -/
def succs (pr : List Nat) (N S : Nat) : List Nat :=
  ((List.range N).filter fun p => addable pr S p).map fun p => S ||| 1 <<< p

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => let r := dedup xs; if r.contains x then r else x :: r

def layers (pr : List Nat) (N : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | k + 1, L => L :: layers pr N k (dedup (L.flatMap (succs pr N)))

/-- Product of posets: element `(x, q)` is `x * m + q`. -/
def prodPr (px pq : List Nat) (n m : Nat) : List Nat :=
  (List.range (n * m)).map fun e =>
    let x := e / m
    let q := e % m
    (List.range n).foldl (fun acc y => if (px.getD x 0).testBit y then acc ||| 1 <<< (y * m + q) else acc) 0 |||
    (List.range m).foldl (fun acc r => if (pq.getD q 0).testBit r then acc ||| 1 <<< (x * m + r) else acc) 0

/-- `N`: `0 < 2`, `0 < 3`, `1 < 3` (lower covers). -/
def posetN : List Nat := [0, 0, 1, 3]
/-- `K22`: `0, 1 < 2, 3`. -/
def posetK22 : List Nat := [0, 0, 3, 3]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem ext_N : ext posetN 4 = 5 := by decide
theorem ext_K22 : ext posetK22 4 = 4 := by decide

theorem ext_N_N : ext (prodPr posetN posetN 4 4) 16 = 357660436 :=
  ext_eq_of_run _ 16 _ (layers (prodPr posetN posetN 4 4) 16 16 [0])
    (by decide +kernel) (by decide +kernel)

theorem ext_N_K22 : ext (prodPr posetN posetK22 4 4) 16 = 187231256 :=
  ext_eq_of_run _ 16 _ (layers (prodPr posetN posetK22 4 4) 16 16 [0])
    (by decide +kernel) (by decide +kernel)

theorem ext_K22_K22 : ext (prodPr posetK22 posetK22 4 4) 16 = 101977088 :=
  ext_eq_of_run _ 16 _ (layers (prodPr posetK22 posetK22 4 4) 16 16 [0])
    (by decide +kernel) (by decide +kernel)

/-- `(nm)! e(X)^m e(Q)^n ≤ e(X × Q) (n!)^m (m!)^n` for `X = Q = N`. -/
theorem corr_N_N :
    fact 16 * ext posetN 4 ^ 4 * ext posetN 4 ^ 4 ≤
      ext (prodPr posetN posetN 4 4) 16 * fact 4 ^ 4 * fact 4 ^ 4 := by
  rw [ext_N_N, ext_N]; decide

theorem corr_N_K22 :
    fact 16 * ext posetN 4 ^ 4 * ext posetK22 4 ^ 4 ≤
      ext (prodPr posetN posetK22 4 4) 16 * fact 4 ^ 4 * fact 4 ^ 4 := by
  rw [ext_N_K22, ext_N, ext_K22]; decide

theorem corr_K22_K22 :
    fact 16 * ext posetK22 4 ^ 4 * ext posetK22 4 ^ 4 ≤
      ext (prodPr posetK22 posetK22 4 4) 16 * fact 4 ^ 4 * fact 4 ^ 4 := by
  rw [ext_K22_K22, ext_K22]; decide

end ShuffleCorrelation2
