/-!
# Counting bounds for shuffles of trees (Lean 4 core, no Mathlib)

Formalisation of §"Conteo: cotas y sus límites" of `latex/extensiones/extensiones.tex`.
Self-contained (same conventions as `ShuffleTheorems.lean`: a tree is its vertex
poset, `node cs` a vertex with children `cs`, bare leaf edges omitted; `sh` is the
same recursion, copied verbatim). Vertices are root paths (`List Nat`), ordered by
prefix. Conventions that differ from the paper: `L k` has `k+1` vertices (the
paper's `L_{k+1}`), `C = node []` is the paper's `L_1`/`C`, and
`Om S k = Ω_{V(S)}(k+1)` (`Om S 0 = 1`, `Om S (k+1) = sh S (L k)`).

A finite (pre)ordered set is `FP α` (a list of elements and a Boolean relation);
`D P = |J(P)|` counts its order ideals, listed as sublists of `P.els`.

Correspondence with the paper:
* `prop:exacto` (counting form)  `sh_eq_D : sh S T = D (prodP S (VP T))`, i.e.
  `sh(S,T) = |J(V(S)^op × V(T))|`. (The curried form "monotone maps
  `V(T) → J(V(S))`" and the complexity remark are not formalised.)
* `lema:mono`  `lema_mono_induced` (induced ordered subset ⇒ `D(P') ≤ D(P)`;
  embedding form `D_le_of_embed`) and `lema_mono_fewer` (same elements, fewer
  comparabilities ⇒ `D(P) ≤ D(P'')`). Exactly the paper's statement, for finite
  preorders (the first part needs reflexivity and transitivity of `P`, the
  second nothing).
* `teo:cotas`
  - (lower1) `teo_cotas_lower1 : Om S T.size ≤ sh S T`, via any linear extension
    (`lower_of_linext`; the lexicographic order is one), and
    `teo_cotas_lower1_binom : binom (n_S+n_T) n_S ≤ Om S n_T`;
  - (lower2) `teo_cotas_lower2 : d T ^ w_S ≤ sh S T` with `d T = sh T C = D (VP T)`
    (`d_eq_D`), `w_S = (maxV S).length`; `two_pow_le_d`, `teo_cotas_two_pow :
    2^(w_S w_T) ≤ sh S T`;
  - (upper) `teo_cotas_upper : sh S T ≤ ∏_{c∈π_T} Om S |c|` for EVERY partition
    `π_T` of `V(T)` into chains (`IsChainPartition`), `teo_cotas_upper_binom`
    and `teo_cotas_upper'` for the second inequality
    `≤ ∏_{c∈π_S} ∏_{c'∈π_T} C(|c|+|c'|, |c|)`; `chainP` is a concrete partition
    (every vertex joins its first child's chain), `teo_cotas_upper_canonical`;
  - equality for linear `T`: `teo_cotas_eq_linear`; the paper's examples
    (claw, `L_1`: 5 vs 4, 4, 6) are `example`s.
* Remark on HM Prop. 3.3 (`brs` = branch lengths, `height`, `hmInt`, `hmFinal`):
  - lower: `hm_lower_le` (`C(h_S+h_T,h_S) ≤ C(n_S+n_T,n_S) ≤ sh`, using `n ≥ h`),
    strict when `h_S < n_S`: `hm_lower_strict`;
  - final upper: `hm_final_comparison` / `sh_le_hmFinal`, for the canonical
    partitions (one maximal vertex per chain, `chainP_le_brs`, `length_chainP`);
  - intermediate upper: no general statement; `example` (`native_decide`):
    `S = C`, `T = claw`, one-sided chain bound `6 >` HM intermediate `5 = sh`,
    symmetric chain bound `5`;
  - linear trees: `hm_eq_linear` (all HM bounds exact).
* `prop:imposible`  `no_formula` (abstract argument: equal statistics and a gap
  `r·sh(S,S) < sh(S',S')` ⇒ no `F` with `F ≤ sh ≤ r·F`, nor `G` with
  `sh ≤ G ≤ r·sh`, `F`, `G` natural-valued functions of `(n,h,w)` of both trees);
  the instance `S7`, `S7'` (`n=7, h=4, w=4`, `1 892 750` vs `113 776 542`, `r = 60`)
  is an `example` by `native_decide`.

No `sorry`; `native_decide` only in `example`s.
-/

namespace ShuffleBounds

/-! ## 1. Finite counting toolkit -/

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hn, hs => by
    have hn' := List.nodup_cons.mp hn
    have ha : a ∈ l₂ := hs a (List.mem_cons_self ..)
    have ih := length_le_of_subset (l₂ := l₂.erase a) hn'.2 (fun b hb => by
      have hba : b ≠ a := fun h => hn'.1 (h ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hs b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem ha] at ih
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp; omega

/-- A surjection from `l₂` onto a duplicate-free `l₁` forces `|l₁| ≤ |l₂|`. -/
theorem length_le_of_surj {α β : Type} [DecidableEq α] {l₁ : List α} {l₂ : List β}
    (f : β → α) (hn : l₁.Nodup) (h : ∀ a ∈ l₁, ∃ b ∈ l₂, f b = a) :
    l₁.length ≤ l₂.length := by
  have := length_le_of_subset (l₂ := l₂.map f) hn (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := h a ha; exact List.mem_map_of_mem hb)
  simpa using this

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := h.sublist List.filter_sublist

theorem length_filter_le_filter {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := length_filter_le_filter (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem length_filter_add {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: l => by
    have ih := length_filter_add p l
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, h => by
    have h' := List.nodup_cons.mp h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_inj hf h'.2⟩
    rintro ⟨b, hb, he⟩
    exact h'.1 (hf _ _ he ▸ hb)

/-! ### Sublists of a list -/

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem mem_subs {α : Type} : ∀ {l I : List α}, I ∈ subs l ↔ I.Sublist l
  | [], I => by simp [subs]
  | a :: l, I => by
    rw [List.sublist_cons_iff]
    simp only [subs, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨J, hJ, rfl⟩)
      · exact Or.inl (mem_subs.mp h)
      · exact Or.inr ⟨J, rfl, mem_subs.mp hJ⟩
    · rintro (h | ⟨J, rfl, hJ⟩)
      · exact Or.inl (mem_subs.mpr h)
      · exact Or.inr ⟨J, mem_subs.mpr hJ, rfl⟩

theorem nodup_subs {α : Type} : ∀ {l : List α}, l.Nodup → (subs l).Nodup
  | [], _ => by simp [subs]
  | a :: l, h => by
    have h' := List.nodup_cons.mp h
    have ih := nodup_subs h'.2
    simp only [subs]
    rw [List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => List.cons.inj h |>.2) ih
    · intro J hJ K hK he
      obtain ⟨K', _, rfl⟩ := List.mem_map.mp hK
      subst he
      exact h'.1 ((mem_subs.mp hJ).subset (List.mem_cons_self ..))

/-- Two sublists of a duplicate-free list with the same members are equal. -/
theorem sublist_ext {α : Type} : ∀ {l I J : List α}, l.Nodup → I.Sublist l → J.Sublist l →
    (∀ x, x ∈ I ↔ x ∈ J) → I = J
  | [], I, J, _, hI, hJ, _ => by
    rw [List.sublist_nil.mp hI, List.sublist_nil.mp hJ]
  | a :: l, I, J, hn, hI, hJ, he => by
    have hn' := List.nodup_cons.mp hn
    rw [List.sublist_cons_iff] at hI hJ
    have nI : ∀ {K : List α}, K.Sublist l → a ∉ K := fun hK h => hn'.1 (hK.subset h)
    rcases hI with hI | ⟨r, rfl, hr⟩ <;> rcases hJ with hJ | ⟨r', rfl, hr'⟩
    · exact sublist_ext hn'.2 hI hJ he
    · exact absurd ((he a).mpr (List.mem_cons_self ..)) (nI hI)
    · exact absurd ((he a).mp (List.mem_cons_self ..)) (nI hJ)
    · congr 1
      apply sublist_ext hn'.2 hr hr'
      intro x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h (nI hr), fun h => absurd h (nI hr')⟩
      · have := he x; simp [hx] at this; exact this

/-! ## 2. Finite posets and their order ideals -/

/-- A finite (pre)ordered set: its elements, listed, and a Boolean order relation.
The order axioms are assumed separately where needed. -/
structure FP (α : Type) where
  els : List α
  le : α → α → Bool

set_option linter.unusedSectionVars false

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- `I` is down-closed in `P`. -/
def IsIdeal (P : FP α) (I : List α) : Prop :=
  ∀ x ∈ I, ∀ y ∈ P.els, P.le y x = true → y ∈ I

instance (P : FP α) (I : List α) : Decidable (IsIdeal P I) := by
  unfold IsIdeal; infer_instance

/-- The order ideals of `P`, each listed as a sublist of `P.els`. -/
def ideals (P : FP α) : List (List α) := (subs P.els).filter fun I => decide (IsIdeal P I)

/-- `D(P) = |J(P)|`, the number of order ideals (down-sets) of `P`. -/
def D (P : FP α) : Nat := (ideals P).length

theorem mem_ideals {P : FP α} {I : List α} :
    I ∈ ideals P ↔ I.Sublist P.els ∧ IsIdeal P I := by
  simp [ideals, mem_subs]

theorem nodup_ideals {P : FP α} (h : P.els.Nodup) : (ideals P).Nodup :=
  nodup_filter _ (nodup_subs h)

def Refl (P : FP α) : Prop := ∀ x ∈ P.els, P.le x x = true
def Trans (P : FP α) : Prop :=
  ∀ x ∈ P.els, ∀ y ∈ P.els, ∀ z ∈ P.els, P.le x y = true → P.le y z = true → P.le x z = true

/-- Restriction of a subset to the elements of a list. -/
def restr (l I : List α) : List α := l.filter fun a => decide (a ∈ I)

theorem restr_sublist (l I : List α) : (restr l I).Sublist l := List.filter_sublist

theorem mem_restr {l I : List α} {a : α} : a ∈ restr l I ↔ a ∈ l ∧ a ∈ I := by
  simp [restr]

theorem filter_eq_of_mem {l J : List α} {p : α → Bool} (hn : l.Nodup) (hJ : J.Sublist l)
    (h : ∀ a ∈ l, p a = true ↔ a ∈ J) : l.filter p = J :=
  sublist_ext hn List.filter_sublist hJ fun x => by
    rw [List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => (h x h1).mp h2, fun hx => ⟨hJ.subset hx, (h x (hJ.subset hx)).mpr hx⟩⟩

/-- A sublist of a duplicate-free `l` is its own restriction-by-membership. -/
theorem restr_eq {l I J : List α} (hn : l.Nodup) (hJ : J.Sublist l)
    (h : ∀ a ∈ l, a ∈ I ↔ a ∈ J) : restr l I = J :=
  sublist_ext hn (restr_sublist l I) hJ fun x => by
    rw [mem_restr]
    exact ⟨fun ⟨h1, h2⟩ => (h x h1).mp h2, fun hx => ⟨hJ.subset hx, (h x (hJ.subset hx)).mpr hx⟩⟩

/-! ## 3. The monotonicity lemma (`lema:mono`) and its consequences -/

/-- **`lema:mono`, first statement**, in embedding form: if `f` maps `P'` into `P`
preserving and reflecting the order (so `P'` is, up to `f`, an induced ordered
subset of `P`) then `D(P') ≤ D(P)`. Proof of the paper: restriction of ideals
is surjective, since the down-closure in `P` of an ideal of `P'` restricts to it. -/
theorem D_le_of_embed (P' : FP β) (P : FP α) (f : β → α) (hn : P'.els.Nodup)
    (hr : Refl P) (ht : Trans P) (hf : ∀ a ∈ P'.els, f a ∈ P.els)
    (hle : ∀ a ∈ P'.els, ∀ b ∈ P'.els, P'.le a b = P.le (f a) (f b)) : D P' ≤ D P := by
  apply length_le_of_surj (fun I => P'.els.filter fun a => decide (f a ∈ I)) (nodup_ideals hn)
  intro I' hI'
  obtain ⟨hsub, hid⟩ := mem_ideals.mp hI'
  refine ⟨P.els.filter fun y => decide (∃ a ∈ I', P.le y (f a) = true), ?_, ?_⟩
  · refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
    intro x hx y hy hyx
    simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
    obtain ⟨hxP, a, ha, hxa⟩ := hx
    exact ⟨hy, a, ha, ht y hy x hxP (f a) (hf a (hsub.subset ha)) hyx hxa⟩
  · apply sublist_ext hn List.filter_sublist hsub
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨haP, _, b, hb, hab⟩
      exact hid b hb a haP (by rw [hle a haP b (hsub.subset hb)]; exact hab)
    · intro ha
      have haP := hsub.subset ha
      exact ⟨haP, hf a haP, a, ha, hr _ (hf a haP)⟩

/-- **`lema:mono`, first statement, literally**: an induced ordered subset
(`P'.els ⊆ P.els`, same order relation) has at most as many ideals. -/
theorem lema_mono_induced (P : FP α) (els' : List α) (hn : els'.Nodup)
    (hr : Refl P) (ht : Trans P) (hs : ∀ a ∈ els', a ∈ P.els) :
    D ⟨els', P.le⟩ ≤ D P :=
  D_le_of_embed ⟨els', P.le⟩ P id hn hr ht hs fun _ _ _ _ => rfl

/-- **`lema:mono`, second statement**: same elements, fewer comparabilities
(`P''.le ≤ P.le`) ⇒ `D(P) ≤ D(P'')`: every ideal of `P` is an ideal of `P''`. -/
theorem lema_mono_fewer (P P'' : FP α) (hels : P''.els = P.els)
    (h : ∀ x ∈ P.els, ∀ y ∈ P.els, P''.le x y = true → P.le x y = true) :
    D P ≤ D P'' := by
  unfold D ideals
  rw [hels]
  apply length_filter_le_filter
  intro I hI hid
  simp only [decide_eq_true_eq] at hid ⊢
  intro x hx y hy hyx
  have hIs := (mem_subs.mp hI).subset
  exact hid x hx y (hels ▸ hy) (h y (hels ▸ hy) x (hIs hx) hyx)

/-- `D` only sees the order relation on the elements. -/
theorem D_congr (P P' : FP α) (hels : P'.els = P.els)
    (h : ∀ x ∈ P.els, ∀ y ∈ P.els, P.le x y = P'.le x y) : D P = D P' :=
  Nat.le_antisymm (lema_mono_fewer P P' hels fun x hx y hy e => (h x hx y hy).symm ▸ e)
    (lema_mono_fewer P' P hels.symm fun x hx y hy e => by
      rw [← h x (hels ▸ hx) y (hels ▸ hy)]; exact e)

/-- An order isomorphism (given with its inverse) preserves `D`, one inequality. -/
theorem D_le_of_iso (P' : FP β) (P : FP α) (f : β → α) (g : α → β) (hn : P'.els.Nodup)
    (hf : ∀ a ∈ P'.els, f a ∈ P.els) (hg : ∀ x ∈ P.els, g x ∈ P'.els ∧ f (g x) = x)
    (hgf : ∀ a ∈ P'.els, g (f a) = a)
    (hle : ∀ a ∈ P'.els, ∀ b ∈ P'.els, P'.le a b = P.le (f a) (f b)) : D P' ≤ D P := by
  apply length_le_of_surj (fun I => P'.els.filter fun a => decide (f a ∈ I)) (nodup_ideals hn)
  intro I' hI'
  obtain ⟨hsub, hid⟩ := mem_ideals.mp hI'
  refine ⟨P.els.filter fun x => decide (g x ∈ I'), ?_, ?_⟩
  · refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
    intro x hx y hy hyx
    simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
    obtain ⟨hxP, hgx⟩ := hx
    refine ⟨hy, hid _ hgx _ (hg y hy).1 ?_⟩
    rw [hle _ (hg y hy).1 _ (hg x hxP).1, (hg y hy).2, (hg x hxP).2]; exact hyx
  · apply sublist_ext hn List.filter_sublist hsub
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨haP, _, h⟩; rwa [hgf a haP] at h
    · intro ha
      have haP := hsub.subset ha
      exact ⟨haP, hf a haP, by rwa [hgf a haP]⟩

theorem D_iso (P' : FP β) (P : FP α) (f : β → α) (g : α → β) (hn' : P'.els.Nodup)
    (hn : P.els.Nodup)
    (hf : ∀ a ∈ P'.els, f a ∈ P.els) (hg : ∀ x ∈ P.els, g x ∈ P'.els)
    (hfg : ∀ x ∈ P.els, f (g x) = x) (hgf : ∀ a ∈ P'.els, g (f a) = a)
    (hle : ∀ a ∈ P'.els, ∀ b ∈ P'.els, P'.le a b = P.le (f a) (f b)) : D P' = D P :=
  Nat.le_antisymm
    (D_le_of_iso P' P f g hn' hf (fun x hx => ⟨hg x hx, hfg x hx⟩) hgf hle)
    (D_le_of_iso P P' g f hn hg (fun a ha => ⟨hf a ha, hgf a ha⟩) hfg (fun x hx y hy => by
      rw [hle _ (hg x hx) _ (hg y hy), hfg x hx, hfg y hy]))

/-- Reordering the element list does not change `D`. -/
theorem D_perm (P P' : FP α) (hn : P.els.Nodup) (hn' : P'.els.Nodup)
    (hm : ∀ x, x ∈ P.els ↔ x ∈ P'.els) (hle : P.le = P'.le) : D P = D P' :=
  D_iso P P' id id hn hn' (fun a ha => (hm a).mp ha) (fun a ha => (hm a).mpr ha)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun a _ b _ => by rw [hle]; rfl)

/-! ### Disjoint unions: `D(P ⊔ Q) = D(P) · D(Q)` -/

def pairs (l₁ : List α) (l₂ : List β) : List (α × β) := l₁.flatMap fun a => l₂.map (a, ·)

theorem mem_pairs {l₁ : List α} {l₂ : List β} {p : α × β} :
    p ∈ pairs l₁ l₂ ↔ p.1 ∈ l₁ ∧ p.2 ∈ l₂ := by
  obtain ⟨a, b⟩ := p
  simp [pairs, List.mem_flatMap]

theorem length_pairs (l₁ : List α) (l₂ : List β) :
    (pairs l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [pairs]
  | cons a l ih => simp [pairs, List.flatMap_cons] at *; rw [ih, Nat.succ_mul]; omega

theorem nodup_pairs {l₁ : List α} {l₂ : List β} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    (pairs l₁ l₂).Nodup := by
  induction l₁ with
  | nil => simp [pairs]
  | cons a l ih =>
    have h' := List.nodup_cons.mp h₁
    simp only [pairs, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) h₂, ih h'.2, ?_⟩
    intro p hp q hq he
    subst he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact h'.1 (mem_pairs.mp hq).1

/-- Ideals of a disjoint union of two mutually incomparable parts. -/
theorem D_append (A B : List α) (le : α → α → Bool) (hn : (A ++ B).Nodup)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, le a b = false ∧ le b a = false) :
    D ⟨A ++ B, le⟩ = D ⟨A, le⟩ * D ⟨B, le⟩ := by
  obtain ⟨hnA, hnB, hdis⟩ := List.nodup_append.mp hn
  have notB : ∀ x ∈ A, x ∉ B := fun x hx hxB => hdis x hx x hxB rfl
  unfold D
  rw [← length_pairs]
  apply Nat.le_antisymm
  · apply length_le_of_surj (fun p => p.1 ++ p.2) (nodup_ideals hn)
    intro I hI
    obtain ⟨hs, hid⟩ := mem_ideals.mp hI
    refine ⟨(restr A I, restr B I), mem_pairs.mpr ⟨?_, ?_⟩, ?_⟩
    · refine mem_ideals.mpr ⟨restr_sublist _ _, fun x hx y hy hyx => ?_⟩
      have hx' := mem_restr.mp hx
      exact mem_restr.mpr ⟨hy, hid x hx'.2 y (List.mem_append_left _ hy) hyx⟩
    · refine mem_ideals.mpr ⟨restr_sublist _ _, fun x hx y hy hyx => ?_⟩
      have hx' := mem_restr.mp hx
      exact mem_restr.mpr ⟨hy, hid x hx'.2 y (List.mem_append_right _ hy) hyx⟩
    · apply sublist_ext hn ((restr_sublist _ _).append (restr_sublist _ _)) hs
      intro x
      simp only [List.mem_append, mem_restr]
      constructor
      · rintro (h | h) <;> exact h.2
      · intro hx
        rcases List.mem_append.mp (hs.subset hx) with h | h
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, hx⟩
  · apply length_le_of_surj (fun I => (restr A I, restr B I))
      (nodup_pairs (nodup_ideals hnA) (nodup_ideals hnB))
    rintro ⟨I₁, I₂⟩ hp
    obtain ⟨h₁, h₂⟩ := mem_pairs.mp hp
    obtain ⟨hs₁, hid₁⟩ := mem_ideals.mp h₁
    obtain ⟨hs₂, hid₂⟩ := mem_ideals.mp h₂
    refine ⟨I₁ ++ I₂, mem_ideals.mpr ⟨hs₁.append hs₂, ?_⟩, ?_⟩
    · intro x hx y hy hyx
      simp only [List.mem_append] at hx hy ⊢
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (hid₁ x hx y hy hyx)
      · have := (hAB x (hs₁.subset hx) y hy).2; simp_all
      · have := (hAB y hy x (hs₂.subset hx)).1; simp_all
      · exact Or.inr (hid₂ x hx y hy hyx)
    · simp only [Prod.mk.injEq]
      constructor
      · apply restr_eq hnA hs₁
        intro a ha
        simp only [List.mem_append]
        exact ⟨fun h => h.elim id fun h => absurd (hs₂.subset h) (notB a ha), Or.inl⟩
      · apply restr_eq hnB hs₂
        intro a ha
        simp only [List.mem_append]
        exact ⟨fun h => h.elim (fun h => absurd ha (notB a (hs₁.subset h))) id, Or.inr⟩

/-- Ideals of a disjoint union of a family of mutually incomparable blocks. -/
theorem D_flatMap {γ : Type} (l : List γ) (F : γ → List α) (le : α → α → Bool)
    (hn : (l.flatMap F).Nodup)
    (hx : ∀ m ∈ l, ∀ m' ∈ l, m ≠ m' → ∀ a ∈ F m, ∀ b ∈ F m', le a b = false) :
    D ⟨l.flatMap F, le⟩ = prodList (l.map fun m => D ⟨F m, le⟩) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [List.flatMap_cons, List.map_cons, prodList] at hn ⊢
    have hn' := List.nodup_append.mp hn
    rw [D_append _ _ _ hn, ih hn'.2.1 fun a ha b hb => hx a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)]
    intro a ha b hb
    obtain ⟨m', hm', hb'⟩ := List.mem_flatMap.mp hb
    have hne : m ≠ m' := by
      rintro rfl; exact hn'.2.2 b hb' b hb rfl
    exact ⟨hx m (List.mem_cons_self ..) m' (List.mem_cons_of_mem _ hm') hne a ha b hb',
      hx m' (List.mem_cons_of_mem _ hm') m (List.mem_cons_self ..) (Ne.symm hne) b hb' a ha⟩

/-- A one-element poset has two ideals. -/
theorem D_single (x : α) (le : α → α → Bool) : D ⟨[x], le⟩ = 2 := by
  simp [D, ideals, subs, IsIdeal]

theorem D_nil (le : α → α → Bool) : D ⟨[], le⟩ = 1 := by
  simp [D, ideals, subs, IsIdeal]

/-! ### Splitting at an element: `D(P) = D(P ∖ ↓x) + D(P ∖ ↑x)` -/

theorem D_split (P : FP α) (hn : P.els.Nodup) (hr : Refl P) (ht : Trans P)
    (x : α) (hx : x ∈ P.els) :
    D P = D ⟨P.els.filter fun y => !P.le y x, P.le⟩ + D ⟨P.els.filter fun y => !P.le x y, P.le⟩ := by
  have hsplit := length_filter_add (fun I => decide (x ∈ I)) (ideals P)
  unfold D at *
  rw [← hsplit]
  have hnI := nodup_ideals hn
  congr 1
  · -- ideals containing `x`  ↔  ideals of `P ∖ ↓x`
    have hn' : (P.els.filter fun y => !P.le y x).Nodup := nodup_filter _ hn
    apply Nat.le_antisymm
    · apply length_le_of_surj (fun J => P.els.filter fun y => P.le y x || decide (y ∈ J))
        (nodup_filter _ hnI)
      intro I hI
      rw [List.mem_filter] at hI
      obtain ⟨hI, hxI⟩ := hI
      obtain ⟨hs, hid⟩ := mem_ideals.mp hI
      simp only [decide_eq_true_eq] at hxI
      refine ⟨restr _ I, mem_ideals.mpr ⟨restr_sublist _ _, ?_⟩, ?_⟩
      · intro z hz y hy hyz
        have hz' := mem_restr.mp hz
        exact mem_restr.mpr ⟨hy, hid z hz'.2 y (List.mem_filter.mp hy).1 hyz⟩
      · apply filter_eq_of_mem hn hs
        intro y hy
        simp only [Bool.or_eq_true, decide_eq_true_eq, mem_restr, List.mem_filter,
          Bool.not_eq_true']
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact hid x hxI y hy h
          · exact h
        · intro h
          cases hb : P.le y x
          · exact Or.inr ⟨⟨hy, rfl⟩, h⟩
          · exact Or.inl rfl
    · apply length_le_of_surj (fun I => restr (P.els.filter fun y => !P.le y x) I)
        (nodup_ideals hn')
      intro J hJ
      obtain ⟨hs, hid⟩ := mem_ideals.mp hJ
      have hJx : ∀ y ∈ J, P.le y x = false := fun y hy => by
        simpa using (List.mem_filter.mp (hs.subset hy)).2
      refine ⟨P.els.filter fun y => P.le y x || decide (y ∈ J), List.mem_filter.mpr
        ⟨mem_ideals.mpr ⟨List.filter_sublist, ?_⟩, by simp [hx, hr x hx]⟩, ?_⟩
      · intro z hz y hy hyz
        simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hz ⊢
        refine ⟨hy, ?_⟩
        rcases hz.2 with h | h
        · exact Or.inl (ht y hy z hz.1 x hx hyz h)
        · cases hb : P.le y x
          · exact Or.inr (hid z h y (List.mem_filter.mpr ⟨hy, by simp [hb]⟩) hyz)
          · exact Or.inl rfl
      · apply restr_eq hn' hs
        intro y hy
        have hy' := List.mem_filter.mp hy
        simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
        simp at hy'
        constructor
        · rintro ⟨_, h | h⟩
          · simp_all
          · exact h
        · intro h; exact ⟨hy'.1, Or.inr h⟩
  · -- ideals avoiding `x`  ↔  ideals of `P ∖ ↑x`
    have hn' : (P.els.filter fun y => !P.le x y).Nodup := nodup_filter _ hn
    apply Nat.le_antisymm
    · apply length_le_of_surj (fun J => J) (nodup_filter _ hnI)
      intro I hI
      rw [List.mem_filter] at hI
      obtain ⟨hI, hxI⟩ := hI
      obtain ⟨hs, hid⟩ := mem_ideals.mp hI
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hxI
      have hIx : ∀ y ∈ I, P.le x y = false := fun y hy => by
        cases hb : P.le x y
        · rfl
        · exact absurd (hid y hy x hx hb) hxI
      refine ⟨restr _ I, mem_ideals.mpr ⟨restr_sublist _ _, ?_⟩, ?_⟩
      · intro z hz y hy hyz
        have hz' := mem_restr.mp hz
        exact mem_restr.mpr ⟨hy, hid z hz'.2 y (List.mem_filter.mp hy).1 hyz⟩
      · have hsub : I.Sublist (P.els.filter fun y => !P.le x y) := by
          have := hs.filter (fun y => !P.le x y)
          rwa [List.filter_eq_self.mpr (fun y hy => by simp [hIx y hy])] at this
        exact restr_eq hn' hsub fun _ _ => Iff.rfl
    · apply length_le_of_surj (fun I => restr (P.els.filter fun y => !P.le x y) I)
        (nodup_ideals hn')
      intro J hJ
      obtain ⟨hs, hid⟩ := mem_ideals.mp hJ
      have hJx : ∀ y ∈ J, P.le x y = false := fun y hy => by
        simpa using (List.mem_filter.mp (hs.subset hy)).2
      have hs' : J.Sublist P.els := hs.trans List.filter_sublist
      refine ⟨J, List.mem_filter.mpr ⟨mem_ideals.mpr ⟨hs', ?_⟩, ?_⟩, restr_eq hn' hs fun _ _ => Iff.rfl⟩
      · intro z hz y hy hyz
        cases hb : P.le x y
        · exact hid z hz y (List.mem_filter.mpr ⟨hy, by simp [hb]⟩) hyz
        · have := ht x hx y hy z (hs'.subset hz) hb hyz
          simp [hJx z hz] at this
      · have : x ∉ J := fun h => by have := hJx x h; rw [hr x hx] at this; exact Bool.noConfusion this
        simp [this]

/-! ## 4. Trees, vertices as root paths, and `V(S)^op × Q` -/

inductive Tree where
  | node : List Tree → Tree

open Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- `n_T`, the number of vertices. -/
def Tree.size : Tree → Nat
  | node cs => 1 + sumList (cs.map Tree.size)

theorem le_sumList_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ sumList l
  | _ :: _, List.Mem.head _ => by simp [sumList]
  | _ :: _, List.Mem.tail _ h => by
    have := le_sumList_of_mem h
    simp [sumList]; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map Tree.size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [Tree.size]; omega

/-- The recursion of Hoffbeck–Moerdijk Prop. 3.1 (thesis Prop. 4.4), as in
`ShuffleTheorems.lean`. -/
def sh : Tree → Tree → Nat
  | node ss, node ts =>
    prodList (ss.map fun s => sh s (node ts)) + prodList (ts.map fun t => sh (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [Tree.size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [Tree.size] at *; omega

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- `V(T)`: the vertices of a tree, as paths of child indices from the root
(root `[]`); the order is the prefix order. -/
def verts : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map verts)

theorem head_of_mem_withIdx : ∀ {i : Nat} {Vs : List (List Vertex)} {v : Vertex},
    v ∈ withIdx i Vs → ∃ k w, v = k :: w ∧ i ≤ k
  | i, V :: Vs, v, h => by
    simp only [withIdx, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, _, rfl⟩ | h
    · exact ⟨i, w, rfl, Nat.le_refl _⟩
    · obtain ⟨k, w, rfl, hk⟩ := head_of_mem_withIdx h
      exact ⟨k, w, rfl, by omega⟩

theorem ne_nil_of_mem_withIdx {i : Nat} {Vs : List (List Vertex)} {v : Vertex}
    (h : v ∈ withIdx i Vs) : v ≠ [] := by
  obtain ⟨k, w, rfl, _⟩ := head_of_mem_withIdx h
  simp

theorem nodup_withIdx : ∀ (i : Nat) (Vs : List (List Vertex)), (∀ V ∈ Vs, V.Nodup) →
    (withIdx i Vs).Nodup
  | _, [], _ => by simp [withIdx]
  | i, V :: Vs, h => by
    simp only [withIdx]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ e => (List.cons.inj e).2) (h V (List.mem_cons_self ..)),
      nodup_withIdx (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW)), ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, w', e, hk⟩ := head_of_mem_withIdx hb
    cases e; omega

theorem nodup_verts : ∀ T : Tree, (verts T).Nodup
  | node cs => by
    simp only [verts]
    refine List.nodup_cons.mpr ⟨fun h => ne_nil_of_mem_withIdx h rfl, nodup_withIdx 0 _ ?_⟩
    intro V hV
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    have := size_lt_of_mem hc
    exact nodup_verts c
termination_by T => T.size

theorem length_withIdx : ∀ (i : Nat) (Vs : List (List Vertex)),
    (withIdx i Vs).length = sumList (Vs.map List.length)
  | _, [] => rfl
  | i, V :: Vs => by simp [withIdx, sumList, length_withIdx (i + 1) Vs]

/-- `|V(T)| = n_T`. -/
theorem length_verts : ∀ T : Tree, (verts T).length = T.size
  | node cs => by
    simp only [verts, List.length_cons, length_withIdx, Tree.size, List.map_map]
    have : (cs.map (List.length ∘ verts)) = cs.map Tree.size :=
      List.map_congr_left fun c hc => by
        have := size_lt_of_mem hc
        exact length_verts c
    rw [this]; omega
termination_by T => T.size

theorem root_mem_verts (T : Tree) : [] ∈ verts T := by
  cases T; simp [verts]

/-- The prefix order on paths. -/
def pre (v w : Vertex) : Bool := decide (v <+: w)

/-- `V(T)` with its tree order. -/
def VP (T : Tree) : FP Vertex := ⟨verts T, pre⟩

/-- The order of `V(S)^op × Q`. -/
def pleq (le : β → β → Bool) (p p' : Vertex × β) : Bool := pre p'.1 p.1 && le p.2 p'.2

/-- `V(S)^op × Q`; `sh(S,T) = D(V(S)^op × V(T))` is `sh_eq_D` below. -/
def prodP (S : Tree) (Q : FP β) : FP (Vertex × β) := ⟨pairs (verts S) Q.els, pleq Q.le⟩

theorem prodP_nodup (S : Tree) {Q : FP β} (h : Q.els.Nodup) : (prodP S Q).els.Nodup :=
  nodup_pairs (nodup_verts S) h

theorem prodP_refl (S : Tree) {Q : FP β} (h : Refl Q) : Refl (prodP S Q) := by
  rintro ⟨v, q⟩ hp
  simp [prodP, pleq, pre, h q (mem_pairs.mp hp).2]

theorem prodP_trans (S : Tree) {Q : FP β} (h : Trans Q) : Trans (prodP S Q) := by
  rintro ⟨v, q⟩ hp ⟨v', q'⟩ hp' ⟨v'', q''⟩ hp'' h1 h2
  simp only [prodP, pleq, pre, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨h2.1.trans h1.1, h q (mem_pairs.mp hp).2 q' (mem_pairs.mp hp').2 q''
    (mem_pairs.mp hp'').2 h1.2 h2.2⟩

theorem VP_refl (T : Tree) : Refl (VP T) := fun x _ => by simp [VP, pre]
theorem VP_trans (T : Tree) : Trans (VP T) := fun x _ y _ z _ h1 h2 => by
  simp only [VP, pre, decide_eq_true_eq] at *; exact h1.trans h2

theorem pairs_append_left (A B : List α) (l : List β) :
    pairs (A ++ B) l = pairs A l ++ pairs B l := by
  simp [pairs, List.flatMap_append]

theorem pre_sep {i k : Nat} {v w : Vertex} (h : i ≠ k) :
    pre (i :: v) (k :: w) = false := by
  simp [pre, List.cons_prefix_cons, h]

/-- The `S`-side blocks: `(V(s₁) ⊔ ⋯ ⊔ V(sₘ))^op × Q` splits as a product. -/
theorem D_withIdx_S (Q : FP β) (hQ : Q.els.Nodup) : ∀ (i : Nat) (ss : List Tree),
    D ⟨pairs (withIdx i (ss.map verts)) Q.els, pleq Q.le⟩ =
      prodList (ss.map fun s => D (prodP s Q))
  | _, [] => by simp [withIdx, pairs, D_nil, prodList]
  | i, s :: ss => by
    simp only [List.map_cons, withIdx, pairs_append_left, prodList]
    have hn : (pairs ((verts s).map (i :: ·) ++ withIdx (i + 1) (ss.map verts)) Q.els).Nodup := by
      apply nodup_pairs _ hQ
      have := nodup_withIdx i ((verts s) :: ss.map verts) (by
        intro V hV
        rcases List.mem_cons.mp hV with rfl | hV
        · exact nodup_verts s
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hV; exact nodup_verts c)
      simpa [withIdx] using this
    rw [pairs_append_left] at hn
    rw [D_append _ _ _ hn, D_withIdx_S Q hQ (i + 1) ss]
    · congr 1
      symm
      apply D_iso (prodP s Q) _ (fun p => (i :: p.1, p.2)) (fun p => (p.1.tail, p.2))
        (prodP_nodup s hQ) (List.nodup_append.mp hn).1
      · rintro ⟨v, q⟩ hp
        obtain ⟨h1, h2⟩ := mem_pairs.mp hp
        exact mem_pairs.mpr ⟨List.mem_map_of_mem h1, h2⟩
      · rintro ⟨v, q⟩ hp
        obtain ⟨h1, h2⟩ := mem_pairs.mp hp
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1
        exact mem_pairs.mpr ⟨hw, h2⟩
      · rintro ⟨v, q⟩ hp
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp (mem_pairs.mp hp).1
        rfl
      · intros; rfl
      · rintro ⟨v, q⟩ _ ⟨v', q'⟩ _
        simp [prodP, pleq, pre, List.cons_prefix_cons]
    · rintro ⟨v, q⟩ ha ⟨w, q'⟩ hb
      obtain ⟨v', _, rfl⟩ := List.mem_map.mp (mem_pairs.mp ha).1
      obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx (mem_pairs.mp hb).1
      have hne : i ≠ k := by omega
      simp [pleq, pre_sep hne, pre_sep (Ne.symm hne)]

theorem pairs_nil_right (l : List α) : pairs l ([] : List β) = [] := by
  induction l <;> simp_all [pairs]

theorem mem_verts_node {ss : List Tree} {v : Vertex} :
    v ∈ verts (node ss) ↔ v = [] ∨ v ∈ withIdx 0 (ss.map verts) := by
  simp [verts]

/-- `Q` with one element removed. -/
def FP.erase (Q : FP β) (q0 : β) : FP β := ⟨Q.els.filter fun q => decide (q ≠ q0), Q.le⟩

/-- **The recursion in `S`** for `D(V(S)^op × Q)` when `Q` has a least element `q₀`:
split at `(root, q₀)` (`D_split`); removing `↑(root,q₀) = {root} × Q` leaves the
disjoint union of the `V(sᵢ)^op × Q`, removing `↓(root,q₀) = V(S) × {q₀}` leaves
`V(S)^op × (Q ∖ q₀)`. -/
theorem D_rec_S (ss : List Tree) (Q : FP β) (hn : Q.els.Nodup) (hr : Refl Q) (ht : Trans Q)
    (q0 : β) (hq0 : q0 ∈ Q.els) (hmin : ∀ q ∈ Q.els, Q.le q0 q = true)
    (huniq : ∀ q ∈ Q.els, Q.le q q0 = true → q = q0) :
    D (prodP (node ss) Q) =
      prodList (ss.map fun s => D (prodP s Q)) + D (prodP (node ss) (Q.erase q0)) := by
  rw [D_split (prodP (node ss) Q) (prodP_nodup _ hn) (prodP_refl _ hr) (prodP_trans _ ht)
    ([], q0) (mem_pairs.mpr ⟨root_mem_verts _, hq0⟩), Nat.add_comm]
  congr 1
  · rw [← D_withIdx_S Q hn 0 ss]
    apply D_perm _ _ (nodup_filter _ (prodP_nodup _ hn))
    · apply nodup_pairs _ hn
      have := nodup_verts (node ss)
      simp only [verts] at this
      exact (List.nodup_cons.mp this).2
    · rintro ⟨v, q⟩
      simp only [prodP, List.mem_filter, mem_pairs, pleq, pre, mem_verts_node, Bool.not_eq_true',
        Bool.and_eq_false_imp, decide_eq_true_eq, List.prefix_nil]
      constructor
      · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
        · subst h1; simp [hmin q h2] at h3
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨Or.inr h1, h2⟩, fun e => absurd e (ne_nil_of_mem_withIdx h1)⟩
    · rfl
  · apply D_perm _ _ (nodup_filter _ (prodP_nodup _ hn)) (prodP_nodup _ (nodup_filter _ hn))
    · rintro ⟨v, q⟩
      simp only [prodP, FP.erase, List.mem_filter, mem_pairs, pleq, pre, List.nil_prefix,
        decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun e => by subst e; rw [hr q h2] at h3; exact Bool.noConfusion h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        cases hb : Q.le q q0
        · rfl
        · exact absurd (huniq q h2 hb) h3
    · rfl

/-- The `Q`-side disjoint unions: `V(S)^op × (A ⊔ B)` splits as a product. -/
theorem D_prodP_append (S : Tree) (A B : List β) (le : β → β → Bool) (hn : (A ++ B).Nodup)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, le a b = false ∧ le b a = false) :
    D (prodP S ⟨A ++ B, le⟩) = D (prodP S ⟨A, le⟩) * D (prodP S ⟨B, le⟩) := by
  obtain ⟨hnA, hnB, hdis⟩ := List.nodup_append.mp hn
  have hn2 : (pairs (verts S) A ++ pairs (verts S) B).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_pairs (nodup_verts S) hnA, nodup_pairs (nodup_verts S) hnB, ?_⟩
    intro p hp p' hp' e
    subst e
    exact hdis _ (mem_pairs.mp hp).2 _ (mem_pairs.mp hp').2 rfl
  rw [D_perm (prodP S ⟨A ++ B, le⟩) ⟨pairs (verts S) A ++ pairs (verts S) B, pleq le⟩
    (prodP_nodup S hn) hn2 ?_ rfl]
  · apply D_append _ _ _ hn2
    rintro ⟨v, a⟩ ha ⟨w, b⟩ hb
    have h := hAB a (mem_pairs.mp ha).2 b (mem_pairs.mp hb).2
    simp [pleq, h.1, h.2]
  · rintro ⟨v, q⟩
    simp only [prodP, mem_pairs, List.mem_append]
    exact and_or_left

/-- The `T`-side blocks: `V(S)^op × (V(t₁) ⊔ ⋯ ⊔ V(tₙ))` splits as a product. -/
theorem D_withIdx_Q (S : Tree) : ∀ (i : Nat) (ts : List Tree),
    D (prodP S ⟨withIdx i (ts.map verts), pre⟩) = prodList (ts.map fun t => D (prodP S (VP t)))
  | _, [] => by simp [withIdx, prodP, pairs_nil_right, D_nil, prodList]
  | i, t :: ts => by
    simp only [List.map_cons, withIdx, prodList]
    have hn : ((verts t).map (i :: ·) ++ withIdx (i + 1) (ts.map verts)).Nodup := by
      have := nodup_withIdx i ((verts t) :: ts.map verts) (by
        intro V hV
        rcases List.mem_cons.mp hV with rfl | hV
        · exact nodup_verts t
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hV; exact nodup_verts c)
      simpa [withIdx] using this
    rw [D_prodP_append _ _ _ _ hn, D_withIdx_Q S (i + 1) ts]
    · congr 1
      symm
      apply D_iso (prodP S (VP t)) _ (fun p => (p.1, i :: p.2)) (fun p => (p.1, p.2.tail))
        (prodP_nodup S (nodup_verts t)) (prodP_nodup S (List.nodup_append.mp hn).1)
      · rintro ⟨v, q⟩ hp
        obtain ⟨h1, h2⟩ := mem_pairs.mp hp
        exact mem_pairs.mpr ⟨h1, List.mem_map_of_mem h2⟩
      · rintro ⟨v, q⟩ hp
        obtain ⟨h1, h2⟩ := mem_pairs.mp hp
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
        exact mem_pairs.mpr ⟨h1, hw⟩
      · rintro ⟨v, q⟩ hp
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp (mem_pairs.mp hp).2
        rfl
      · intros; rfl
      · rintro ⟨v, q⟩ _ ⟨v', q'⟩ _
        simp [prodP, VP, pleq, pre, List.cons_prefix_cons]
    · intro a ha b hb
      obtain ⟨v', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hb
      have hne : i ≠ k := by omega
      exact ⟨pre_sep hne, pre_sep (Ne.symm hne)⟩

theorem prodList_map_congr {γ : Type} {l : List γ} {f g : γ → Nat}
    (h : ∀ a ∈ l, f a = g a) : prodList (l.map f) = prodList (l.map g) := by
  rw [List.map_congr_left h]

/-- **`prop:exacto`** (counting form): `sh(S,T) = D(V(S)^op × V(T)) = |J(V(S)^op × V(T))|`.
(Equivalently, by currying, the number of monotone maps `V(T) → J(V(S))`.) -/
theorem sh_eq_D : ∀ S T : Tree, sh S T = D (prodP S (VP T))
  | node ss, node ts => by
    rw [sh, D_rec_S ss (VP (node ts)) (nodup_verts _) (VP_refl _) (VP_trans _) []
      (root_mem_verts _) (fun q _ => by simp [VP, pre]) (fun q _ h => by simpa [VP, pre] using h)]
    have hE : (VP (node ts)).erase [] = ⟨withIdx 0 (ts.map verts), pre⟩ := by
      simp only [VP, FP.erase, verts, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false, FP.mk.injEq, and_true]
      exact List.filter_eq_self.mpr fun v hv => by simpa using ne_nil_of_mem_withIdx hv
    rw [hE, D_withIdx_Q]
    congr 1 <;> apply prodList_map_congr
    · intro s hs; have := size_lt_of_mem hs; exact sh_eq_D s (node ts)
    · intro t ht; have := size_lt_of_mem ht; exact sh_eq_D (node ss) t
termination_by S T => S.size + T.size

/-! ## 5. Linear trees, binomials, symmetry (from `ShuffleCount.lean`) -/

/-- The linear tree `L_{n+1}` of the paper, with `n + 1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero : ∀ n k, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_eq_zero n k (by omega), binom_eq_zero n (k + 1) (by omega)]

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom]
    rw [binom_self n, binom_eq_zero n (n + 1) (by omega)]

theorem binom_one (n : Nat) : binom (n + 1) 1 = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom] at *; omega

theorem binom_pred (n : Nat) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom]; rw [ih, binom_self, binom_eq_zero n (n + 1) (by omega)]

theorem sh_eq (ss ts : List Tree) :
    sh (node ss) (node ts) =
      prodList (ss.map fun s => sh s (node ts)) + prodList (ts.map fun t => sh (node ss) t) := by
  rw [sh]

theorem sh_comm : ∀ S T : Tree, sh S T = sh T S
  | node ss, node ts => by
    rw [sh_eq, sh_eq, Nat.add_comm]
    congr 1 <;> apply prodList_map_congr
    · intro t ht; have := size_lt_of_mem ht; exact sh_comm _ _
    · intro s hs; have := size_lt_of_mem hs; exact sh_comm _ _
termination_by S T => S.size + T.size

theorem sh_stump_L (m : Nat) : sh (node []) (L m) = m + 2 := by
  induction m with
  | zero => show sh (node []) (node []) = 2; rw [sh_eq]; rfl
  | succ m ih =>
    show sh (node []) (node [L m]) = m + 3
    rw [sh_eq]
    simp only [List.map, prodList, Nat.mul_one]
    rw [ih]; omega

/-- `sh(L_n, L_m)` is a binomial coefficient (`ShuffleCount.sh_L_L`). -/
theorem sh_L_L (n : Nat) : ∀ m, sh (L n) (L m) = binom (n + m + 2) (n + 1) := by
  induction n with
  | zero =>
    intro m
    show sh (node []) (L m) = binom (0 + m + 2) 1
    rw [sh_stump_L, show (0 + m + 2) = (m + 1) + 1 from by omega, binom_one]
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      show sh (node [L n]) (node []) = binom (n + 1 + 0 + 2) (n + 2)
      rw [sh_comm, show node [L n] = L (n + 1) from rfl, sh_stump_L,
          show (n + 1 + 0 + 2) = (n + 2) + 1 from by omega, binom_pred]
    | succ m ihm =>
      show sh (node [L n]) (node [L m]) = binom (n + 1 + (m + 1) + 2) (n + 2)
      rw [sh_eq]
      simp only [List.map, prodList, Nat.mul_one]
      show sh (L n) (L (m + 1)) + sh (L (n + 1)) (L m) = _
      rw [ih (m + 1), ihm]
      rw [show n + 1 + (m + 1) + 2 = (n + m + 3) + 1 from by omega,
          show n + (m + 1) + 2 = n + m + 3 from by omega,
          show n + 1 + m + 2 = n + m + 3 from by omega]
      rfl

theorem binom_symm (a b : Nat) : binom (a + b) a = binom (a + b) b := by
  cases a with
  | zero => simp [binom, binom_self]
  | succ a =>
    cases b with
    | zero => simp [binom, binom_self, binom_eq_zero a (a + 1) (by omega)]
    | succ b =>
      have h1 := sh_L_L a b
      have h2 := sh_L_L b a
      rw [sh_comm] at h1
      rw [show a + 1 + (b + 1) = a + b + 2 from by omega, ← h1, h2,
        show b + a + 2 = a + b + 2 from by omega]

theorem size_pos (T : Tree) : 1 ≤ T.size := by cases T; simp [Tree.size]

theorem size_L (n : Nat) : (L n).size = n + 1 := by
  induction n with
  | zero => simp [L, Tree.size, sumList]
  | succ n ih => simp [L, Tree.size, sumList, ih]; omega

/-! ## 6. Chains: `Ω_{V(S)}` -/

/-- `Om S k = Ω_{V(S)}(k+1) = D(V(S)^op × [k])` with `[k]` a chain of `k` elements:
`1` for `k = 0`, and `sh(S, L)` with `L` the linear tree with `k` vertices. -/
def Om (S : Tree) : Nat → Nat
  | 0 => 1
  | k + 1 => sh S (L k)

theorem Om_succ (ss : List Tree) (n : Nat) :
    Om (node ss) (n + 1) = prodList (ss.map fun s => Om s (n + 1)) + Om (node ss) n := by
  cases n with
  | zero => simp only [Om, L]; rw [sh_eq]; simp [prodList]
  | succ k =>
    simp only [Om, L]; rw [sh_eq]; simp only [List.map, prodList, Nat.mul_one]

/-- `Q` is a chain (a finite total order). -/
structure IsChain (Q : FP β) : Prop where
  nodup : Q.els.Nodup
  refl : Refl Q
  trans : Trans Q
  anti : ∀ a ∈ Q.els, ∀ b ∈ Q.els, Q.le a b = true → Q.le b a = true → a = b
  total : ∀ a ∈ Q.els, ∀ b ∈ Q.els, Q.le a b = true ∨ Q.le b a = true

theorem exists_min (le : β → β → Bool) :
    ∀ l : List β, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, le a b = true ∨ le b a = true) →
    (∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, le x y = true → le y z = true → le x z = true) →
    ∃ m ∈ l, ∀ q ∈ l, le m q = true
  | [], h, _, _ => absurd rfl h
  | [a], _, ht, _ => ⟨a, by simp, fun q hq => by
      rw [List.mem_singleton] at hq; subst hq
      have := ht q (by simp) q (by simp); simp_all⟩
  | a :: b :: l, _, ht, htr => by
    obtain ⟨m, hm, hmin⟩ := exists_min le (b :: l) (by simp)
      (fun x hx y hy => ht x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun x hx y hy z hz => htr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z
        (List.mem_cons_of_mem _ hz))
    have haa : le a a = true := by have := ht a (by simp) a (by simp); simp_all
    cases hb : le a m
    · have hma : le m a = true := by
        have := ht a (by simp) m (List.mem_cons_of_mem _ hm); simp_all
      refine ⟨m, List.mem_cons_of_mem _ hm, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hma
      · exact hmin q hq
    · refine ⟨a, by simp, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact haa
      · exact htr a (by simp) m (List.mem_cons_of_mem _ hm) q (List.mem_cons_of_mem _ hq) hb
          (hmin q hq)

theorem length_filter_ne {q0 : β} : ∀ {l : List β}, l.Nodup → q0 ∈ l →
    (l.filter fun q => decide (q ≠ q0)).length + 1 = l.length
  | [], _, h => absurd h (by simp)
  | a :: l, hn, h => by
    have hn' := List.nodup_cons.mp hn
    by_cases ha : a = q0
    · subst ha
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, List.length_cons]
      rw [List.filter_eq_self.mpr fun b hb => by
        simp only [decide_eq_true_eq]; rintro rfl; exact hn'.1 hb]
    · have h' : q0 ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ite_true,
        List.length_cons]
      have := length_filter_ne hn'.2 h'
      simp only [ne_eq] at this
      omega

theorem IsChain.erase {Q : FP β} (h : IsChain Q) (q0 : β) : IsChain (Q.erase q0) where
  nodup := nodup_filter _ h.nodup
  refl := fun x hx => h.refl x (List.mem_filter.mp hx).1
  trans := fun x hx y hy z hz => h.trans x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
    z (List.mem_filter.mp hz).1
  anti := fun a ha b hb => h.anti a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  total := fun a ha b hb => h.total a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1

theorem D_chain_step (n : Nat)
    (ih : ∀ (S : Tree) (Q : FP β), IsChain Q → Q.els.length = n → D (prodP S Q) = Om S n) :
    ∀ (S : Tree) (Q : FP β), IsChain Q → Q.els.length = n + 1 → D (prodP S Q) = Om S (n + 1)
  | node ss, Q, hc, hl => by
    have hne : Q.els ≠ [] := by intro h; rw [h] at hl; simp at hl
    obtain ⟨q0, hq0, hmin⟩ := exists_min Q.le Q.els hne hc.total hc.trans
    rw [D_rec_S ss Q hc.nodup hc.refl hc.trans q0 hq0 hmin
      (fun q hq h => hc.anti q hq q0 hq0 h (hmin q hq)), Om_succ]
    congr 1
    · apply prodList_map_congr
      intro s hs
      have := size_lt_of_mem hs
      exact D_chain_step n ih s Q hc hl
    · apply ih _ _ (hc.erase q0)
      have := length_filter_ne hc.nodup hq0
      simp only [FP.erase]; omega
termination_by S => S.size

/-- `D(V(S)^op × C) = Ω_{V(S)}(|C|+1)` for every chain `C`. -/
theorem D_chain : ∀ (n : Nat) (S : Tree) (Q : FP β), IsChain Q → Q.els.length = n →
    D (prodP S Q) = Om S n
  | 0, S, ⟨els, le⟩, _, hl => by
    simp only [List.length_eq_zero_iff] at hl
    subst hl
    simp [prodP, pairs_nil_right, D_nil, Om]
  | n + 1, S, Q, hc, hl => D_chain_step n (D_chain n) S Q hc hl

/-! ## 7. `teo:cotas`, lower bound (lower1): a linear extension -/

/-- A linear extension of the prefix order: lexicographic order of paths. -/
def lex : Vertex → Vertex → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: v, b :: w => decide (a < b) || (decide (a = b) && lex v w)

theorem lex_refl : ∀ v, lex v v = true
  | [] => rfl
  | a :: v => by simp [lex, lex_refl v]

theorem lex_trans : ∀ u v w, lex u v = true → lex v w = true → lex u w = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lex] at h
  | _ :: _, _ :: _, [], _, h => by simp [lex] at h
  | a :: u, b :: v, c :: w, h1, h2 => by
    simp only [lex, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at *
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, lex_trans u v w h1 h2⟩

theorem lex_anti : ∀ v w, lex v w = true → lex w v = true → v = w
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [lex] at h
  | _ :: _, [], h, _ => by simp [lex] at h
  | a :: v, b :: w, h1, h2 => by
    simp only [lex, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at *
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨h2, _⟩ <;> omega
    · rcases h2 with h2 | ⟨_, h2⟩
      · omega
      · rw [lex_anti v w h1 h2]

theorem lex_total : ∀ v w, lex v w = true ∨ lex w v = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: v, b :: w => by
    simp only [lex, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    by_cases hab : a = b
    · subst hab
      rcases lex_total v w with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · omega

theorem lex_of_prefix : ∀ v w : Vertex, v <+: w → lex v w = true
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: v, b :: w, h => by
    rw [List.cons_prefix_cons] at h
    obtain ⟨rfl, h⟩ := h
    simp [lex, lex_of_prefix v w h]

theorem prefix_anti {v w : Vertex} (h1 : v <+: w) (h2 : w <+: v) : v = w :=
  h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

/-- **`teo:cotas` (lower1), first inequality, for any linear extension**: if `le'`
is a total order on `V(T)` extending the tree order, then
`sh(S,T) ≥ D(V(S)^op × (V(T), le')) = Ω_{V(S)}(n_T + 1)`. -/
theorem lower_of_linext (S T : Tree) (le' : Vertex → Vertex → Bool)
    (hc : IsChain ⟨verts T, le'⟩)
    (hext : ∀ v ∈ verts T, ∀ w ∈ verts T, pre v w = true → le' v w = true) :
    Om S T.size ≤ sh S T := by
  rw [sh_eq_D, ← D_chain T.size S ⟨verts T, le'⟩ hc (length_verts T)]
  apply lema_mono_fewer (prodP S ⟨verts T, le'⟩) (prodP S (VP T)) rfl
  rintro ⟨v, q⟩ hp ⟨v', q'⟩ hp' h
  simp only [prodP, VP, pleq, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, hext q (mem_pairs.mp hp).2 q' (mem_pairs.mp hp').2 h.2⟩

theorem lex_chain (T : Tree) : IsChain ⟨verts T, lex⟩ where
  nodup := nodup_verts T
  refl := fun v _ => lex_refl v
  trans := fun u _ v _ w _ => lex_trans u v w
  anti := fun v _ w _ => lex_anti v w
  total := fun v _ w _ => lex_total v w

/-- **`teo:cotas` (lower1), first inequality**: `sh(S,T) ≥ Ω_{V(S)}(n_T+1)`. -/
theorem teo_cotas_lower1 (S T : Tree) : Om S T.size ≤ sh S T :=
  lower_of_linext S T lex (lex_chain T) fun v _ w _ h =>
    lex_of_prefix v w (by simpa [pre] using h)

theorem Om_L (m l : Nat) : Om (L m) l = binom (m + 1 + l) (m + 1) := by
  cases l with
  | zero => simp [Om, binom_self]
  | succ k => simp only [Om]; rw [sh_L_L]; congr 1; omega

/-- **`teo:cotas` (lower1), second inequality**: `Ω_{V(S)}(n_T+1) ≥ C(n_S+n_T, n_S)`. -/
theorem teo_cotas_lower1_binom (S T : Tree) :
    binom (S.size + T.size) S.size ≤ Om S T.size := by
  obtain ⟨m, hm⟩ : ∃ m, T.size = m + 1 := ⟨T.size - 1, by have := size_pos T; omega⟩
  obtain ⟨k, hk⟩ : ∃ k, S.size = k + 1 := ⟨S.size - 1, by have := size_pos S; omega⟩
  rw [hm]
  show _ ≤ sh S (L m)
  rw [sh_comm]
  have h := teo_cotas_lower1 (L m) S
  rw [Om_L, hk] at h
  rw [hk, Nat.add_comm, ← binom_symm]
  exact h

/-! ## 8. `teo:cotas`, upper bound: chain partitions -/

def sameBlock (π : List (List β)) (a b : β) : Bool := π.any fun c => decide (a ∈ c) && decide (b ∈ c)

theorem D_prodP_congr (S : Tree) (A : List β) (le le' : β → β → Bool)
    (h : ∀ a ∈ A, ∀ b ∈ A, le a b = le' a b) : D (prodP S ⟨A, le⟩) = D (prodP S ⟨A, le'⟩) :=
  D_congr _ _ rfl fun p hp p' hp' => by
    simp [prodP, pleq, h _ (mem_pairs.mp hp).2 _ (mem_pairs.mp hp').2]

/-- Declaring the chains of a partition incomparable gives a disjoint union of chains. -/
theorem D_partition (S : Tree) (le : β → β → Bool) : ∀ (π : List (List β)), π.flatten.Nodup →
    (∀ c ∈ π, IsChain ⟨c, le⟩) →
    D (prodP S ⟨π.flatten, fun a b => le a b && sameBlock π a b⟩) =
      prodList (π.map fun c => Om S c.length)
  | [], _, _ => by simp [prodP, pairs_nil_right, D_nil, prodList]
  | c :: π, hn, hc => by
    simp only [List.flatten_cons, List.map_cons, prodList] at hn ⊢
    obtain ⟨hnc, hnπ, hdis⟩ := List.nodup_append.mp hn
    have notc : ∀ b ∈ π.flatten, b ∉ c := fun b hb hbc => hdis b hbc b hb rfl
    have hsb : ∀ a ∈ c, ∀ b ∈ π.flatten,
        sameBlock (c :: π) a b = false ∧ sameBlock (c :: π) b a = false := by
      intro a ha b hb
      have ha' : ∀ c' ∈ π, a ∉ c' := fun c' hc' h => notc a (List.mem_flatten.mpr ⟨c', hc', h⟩) ha
      have e1 : sameBlock π a b = false := List.any_eq_false.mpr fun c' hc' => by simp [ha' c' hc']
      have e2 : sameBlock π b a = false := List.any_eq_false.mpr fun c' hc' => by simp [ha' c' hc']
      show ((decide (a ∈ c) && decide (b ∈ c)) || sameBlock π a b) = false ∧
        ((decide (b ∈ c) && decide (a ∈ c)) || sameBlock π b a) = false
      rw [e1, e2]; simp [notc b hb]
    rw [D_prodP_append _ _ _ _ hn]
    · congr 1
      · rw [D_prodP_congr S c _ le, D_chain c.length S ⟨c, le⟩ (hc c (List.mem_cons_self ..)) rfl]
        intro a ha b hb
        simp [sameBlock, ha, hb]
      · rw [D_prodP_congr S π.flatten _ (fun a b => le a b && sameBlock π a b)]
        · exact D_partition S le π hnπ fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
        · intro a ha b hb
          show (le a b && ((decide (a ∈ c) && decide (b ∈ c)) || sameBlock π a b)) = _
          simp [notc a ha]
    · intro a ha b hb
      have h := hsb a ha b hb
      simp [h.1, h.2]

/-- The upper bound for an arbitrary finite ordered set `Q` with a chain partition `π`. -/
theorem D_le_partition (S : Tree) (Q : FP β) (hn : Q.els.Nodup) (π : List (List β))
    (hπn : π.flatten.Nodup) (hπm : ∀ q, q ∈ π.flatten ↔ q ∈ Q.els)
    (hπc : ∀ c ∈ π, IsChain ⟨c, Q.le⟩) :
    D (prodP S Q) ≤ prodList (π.map fun c => Om S c.length) := by
  rw [← D_partition S Q.le π hπn hπc,
    ← D_perm (prodP S ⟨Q.els, fun a b => Q.le a b && sameBlock π a b⟩)
      (prodP S ⟨π.flatten, fun a b => Q.le a b && sameBlock π a b⟩) (prodP_nodup S hn)
      (prodP_nodup S hπn) (fun p => by simp [prodP, mem_pairs, hπm]) rfl]
  apply lema_mono_fewer
  · rfl
  · rintro ⟨v, q⟩ _ ⟨v', q'⟩ _ h
    simp only [prodP, pleq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1⟩

/-- A partition of `V(T)` into chains (blocks listed as lists of paths). -/
structure IsChainPartition (T : Tree) (π : List (List Vertex)) : Prop where
  nodup : π.flatten.Nodup
  mem : ∀ v, v ∈ π.flatten ↔ v ∈ verts T
  chain : ∀ c ∈ π, ∀ v ∈ c, ∀ w ∈ c, v <+: w ∨ w <+: v

theorem nodup_of_mem_flatten {π : List (List β)} (hn : π.flatten.Nodup) :
    ∀ c ∈ π, c.Nodup := by
  induction π with
  | nil => simp
  | cons c' π ih =>
    simp only [List.flatten_cons] at hn
    obtain ⟨h1, h2, _⟩ := List.nodup_append.mp hn
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact ih h2 c hc

theorem IsChainPartition.isChain {T : Tree} {π : List (List Vertex)} (h : IsChainPartition T π) :
    ∀ c ∈ π, IsChain ⟨c, pre⟩ := fun c hc =>
  { nodup := nodup_of_mem_flatten h.nodup c hc
    refl := fun v _ => by simp [pre]
    trans := fun u _ v _ w _ h1 h2 => by
      simp only [pre, decide_eq_true_eq] at *; exact h1.trans h2
    anti := fun v _ w _ h1 h2 => by
      simp only [pre, decide_eq_true_eq] at *; exact prefix_anti h1 h2
    total := fun v hv w hw => by simpa [pre] using h.chain c hc v hv w hw }

/-- **`teo:cotas` (upper), first inequality**: for every partition `π_T` of `V(T)`
into chains, `sh(S,T) ≤ ∏_{c ∈ π_T} Ω_{V(S)}(|c|+1)`. -/
theorem teo_cotas_upper (S T : Tree) (π : List (List Vertex)) (h : IsChainPartition T π) :
    sh S T ≤ prodList (π.map fun c => Om S c.length) := by
  rw [sh_eq_D]
  exact D_le_partition S (VP T) (nodup_verts T) π h.nodup h.mem h.isChain

theorem prodList_map_one {γ : Type} (l : List γ) : prodList (l.map fun _ => 1) = 1 := by
  induction l <;> simp_all [prodList]

theorem prodList_le {γ : Type} {f g : γ → Nat} :
    ∀ {l : List γ}, (∀ x ∈ l, f x ≤ g x) → prodList (l.map f) ≤ prodList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, prodList]
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (prodList_le fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prodList_map_mul {γ : Type} (f g : γ → Nat) :
    ∀ l : List γ, prodList (l.map fun x => f x * g x) = prodList (l.map f) * prodList (l.map g)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, prodList, prodList_map_mul f g l]
    simp only [Nat.mul_assoc, Nat.mul_left_comm (g x)]

theorem prodList_swap {γ δ : Type} (f : γ → δ → Nat) (l₂ : List δ) :
    ∀ l₁ : List γ, prodList (l₁.map fun a => prodList (l₂.map fun b => f a b)) =
      prodList (l₂.map fun b => prodList (l₁.map fun a => f a b))
  | [] => by simp only [List.map_nil, prodList]; exact (prodList_map_one l₂).symm
  | a :: l₁ => by
    simp only [List.map_cons, prodList, prodList_swap f l₂ l₁]
    rw [← prodList_map_mul]

theorem prodList_const {γ : Type} (c : Nat) (l : List γ) :
    prodList (l.map fun _ => c) = c ^ l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, prodList, ih, List.length_cons, Nat.pow_succ]; exact Nat.mul_comm _ _

/-- `Ω_{V(S)}(k+1) ≤ ∏_{c ∈ π_S} C(k + |c|, k)` (the same argument applied to `S`). -/
theorem Om_le_binom (S : Tree) (πS : List (List Vertex)) (hS : IsChainPartition S πS) :
    ∀ k, Om S k ≤ prodList (πS.map fun c => binom (k + c.length) k)
  | 0 => by
    simp only [Om, Nat.zero_add]
    rw [prodList_map_congr (g := fun _ => 1) fun c _ => by cases c.length <;> rfl,
      prodList_map_one]
    exact Nat.le_refl _
  | m + 1 => by
    show sh S (L m) ≤ _
    rw [sh_comm]
    have := teo_cotas_upper (L m) S πS hS
    rwa [prodList_map_congr (g := fun c => binom (m + 1 + c.length) (m + 1))
      fun c _ => Om_L m c.length] at this

/-- **`teo:cotas` (upper), second inequality**:
`∏_{c' ∈ π_T} Ω_{V(S)}(|c'|+1) ≤ ∏_{c ∈ π_S} ∏_{c' ∈ π_T} C(|c|+|c'|, |c|)`. -/
theorem teo_cotas_upper_binom (S : Tree) (πS πT : List (List Vertex))
    (hS : IsChainPartition S πS) :
    prodList (πT.map fun c' => Om S c'.length) ≤
      prodList (πS.map fun c => prodList (πT.map fun c' => binom (c.length + c'.length) c.length)) := by
  rw [prodList_swap]
  apply prodList_le
  intro c' _
  refine Nat.le_trans (Om_le_binom S πS hS c'.length) (Nat.le_of_eq ?_)
  apply prodList_map_congr
  intro c _
  rw [binom_symm, Nat.add_comm]

/-- `teo:cotas` (upper), both inequalities chained. -/
theorem teo_cotas_upper' (S T : Tree) (πS πT : List (List Vertex))
    (hS : IsChainPartition S πS) (hT : IsChainPartition T πT) :
    sh S T ≤ prodList (πS.map fun c => prodList (πT.map fun c' => binom (c.length + c'.length) c.length)) :=
  Nat.le_trans (teo_cotas_upper S T πT hT) (teo_cotas_upper_binom S πS πT hS)

/-! ## 9. `teo:cotas`, lower bound (lower2) and `2^{w_S w_T}` -/

/-- The maximal vertices of `T`; `w_T = (maxV T).length`. -/
def maxV (T : Tree) : List Vertex :=
  (verts T).filter fun v => (verts T).all fun w => !pre v w || decide (w = v)

theorem mem_maxV {T : Tree} {m : Vertex} :
    m ∈ maxV T ↔ m ∈ verts T ∧ ∀ w ∈ verts T, pre m w = true → w = m := by
  simp only [maxV, List.mem_filter, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w hw hp => ?_⟩
    rcases h2 w hw with h | h
    · rw [hp] at h; exact Bool.noConfusion h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w hw => ?_⟩
    cases hp : pre m w
    · exact Or.inl rfl
    · exact Or.inr (h2 w hw hp)

/-- `d(T) = |J(V(T))| = sh(T, L_1)`, `L_1` the one-vertex tree. -/
def d (T : Tree) : Nat := sh T (node [])

theorem verts_stump : verts (node []) = [[]] := by simp [verts, withIdx]

/-- `d(T)` is indeed the number of ideals of `V(T)`. -/
theorem d_eq_D (T : Tree) : d T = D (VP T) := by
  rw [d, sh_comm, sh_eq_D]
  apply D_iso (prodP (node []) (VP T)) (VP T) Prod.snd (fun w => ([], w))
    (prodP_nodup _ (nodup_verts T)) (nodup_verts T)
  · intro p hp; exact (mem_pairs.mp hp).2
  · intro w hw; exact mem_pairs.mpr ⟨by simp [verts_stump], hw⟩
  · intro w _; rfl
  · rintro ⟨v, w⟩ hp
    have := (mem_pairs.mp hp).1
    simp [verts_stump] at this
    simp [this]
  · rintro ⟨v, w⟩ hp ⟨v', w'⟩ hp'
    have h1 := (mem_pairs.mp hp).1
    have h2 := (mem_pairs.mp hp').1
    simp [verts_stump] at h1 h2
    subst h1 h2
    simp [prodP, VP, pleq, pre]

theorem maxV_incomp {T : Tree} {m m' : Vertex} (hm : m ∈ maxV T) (hm' : m' ∈ maxV T)
    (hne : m ≠ m') : pre m m' = false := by
  cases h : pre m m'
  · rfl
  · exact absurd ((mem_maxV.mp hm).2 m' (mem_maxV.mp hm').1 h).symm hne

/-- **`teo:cotas` (lower2)**: `sh(S,T) ≥ d(T)^{w_S}`: the induced ordered subset
`max V(S) × V(T)` is a disjoint union of `w_S` copies of `V(T)`. -/
theorem teo_cotas_lower2 (S T : Tree) : d T ^ (maxV S).length ≤ sh S T := by
  rw [sh_eq_D]
  refine Nat.le_trans (Nat.le_of_eq ?_) (lema_mono_induced (prodP S (VP T))
    (pairs (maxV S) (verts T)) (nodup_pairs (nodup_filter _ (nodup_verts S)) (nodup_verts T))
    (prodP_refl S (VP_refl T)) (prodP_trans S (VP_trans T))
    (fun p hp => mem_pairs.mpr ⟨(mem_maxV.mp (mem_pairs.mp hp).1).1, (mem_pairs.mp hp).2⟩))
  show _ = D ⟨(maxV S).flatMap (fun m => (verts T).map (m, ·)), pleq pre⟩
  rw [D_flatMap]
  · rw [prodList_map_congr (g := fun _ => d T), prodList_const]
    intro m _
    rw [d, sh_comm, sh_eq_D]
    apply D_iso ⟨(verts T).map (m, ·), pleq pre⟩ (prodP (node []) (VP T))
      (fun p => ([], p.2)) (fun p => (m, p.2))
      (nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) (nodup_verts T))
      (prodP_nodup _ (nodup_verts T))
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      exact mem_pairs.mpr ⟨by simp [verts_stump], hw⟩
    · intro p hp
      exact List.mem_map.mpr ⟨p.2, (mem_pairs.mp hp).2, rfl⟩
    · rintro ⟨v, w⟩ hp
      have := (mem_pairs.mp hp).1
      simp [verts_stump] at this
      simp [this]
    · intro p hp
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
      rfl
    · intro p hp p' hp'
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hp'
      simp [pleq, pre, prodP, VP]
  · exact nodup_pairs (nodup_filter _ (nodup_verts S)) (nodup_verts T)
  · intro m hm m' hm' hne a ha b hb
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w', _, rfl⟩ := List.mem_map.mp hb
    simp [pleq, maxV_incomp hm' hm (Ne.symm hne)]

/-- `d(T) ≥ 2^{w_T}`: subsets of `max V(T)` generate distinct ideals. -/
theorem two_pow_le_d (T : Tree) : 2 ^ (maxV T).length ≤ d T := by
  rw [d, sh_comm, sh_eq_D]
  have hnm : ((maxV T).map fun m => (([] : Vertex), m)).Nodup :=
    nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) (nodup_filter _ (nodup_verts T))
  refine Nat.le_trans (Nat.le_of_eq ?_) (lema_mono_induced (prodP (node []) (VP T))
    ((maxV T).map fun m => ([], m)) hnm (prodP_refl _ (VP_refl T)) (prodP_trans _ (VP_trans T))
    (fun p hp => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      exact mem_pairs.mpr ⟨by simp [verts_stump], (mem_maxV.mp hm).1⟩))
  have e : ((maxV T).map fun m => (([] : Vertex), m)) = (maxV T).flatMap fun m => [([], m)] := by
    induction (maxV T) <;> simp_all
  show _ = D ⟨(maxV T).map fun m => (([] : Vertex), m), pleq pre⟩
  rw [e, D_flatMap]
  · rw [prodList_map_congr (g := fun _ => 2) fun m _ => D_single _ _, prodList_const]
  · rw [← e]; exact hnm
  · intro m hm m' hm' hne a ha b hb
    simp only [List.mem_singleton] at ha hb
    subst ha hb
    simp [pleq, maxV_incomp hm hm' hne]

/-- **`teo:cotas`**: `sh(S,T) ≥ 2^{w_S w_T}`. -/
theorem teo_cotas_two_pow (S T : Tree) : 2 ^ ((maxV S).length * (maxV T).length) ≤ sh S T := by
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (two_pow_le_d T) _) (teo_cotas_lower2 S T)

/-! ## 10. Equality for linear `T`, and a canonical chain partition -/

theorem verts_L_chain : ∀ k, ∀ v ∈ verts (L k), ∀ w ∈ verts (L k), v <+: w ∨ w <+: v
  | 0 => by simp [L, verts_stump]
  | k + 1 => by
    intro v hv w hw
    simp only [L, verts, withIdx, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_map] at hv hw
    rcases hv with rfl | ⟨v', hv', rfl⟩
    · exact Or.inl List.nil_prefix
    rcases hw with rfl | ⟨w', hw', rfl⟩
    · exact Or.inr List.nil_prefix
    simp only [List.cons_prefix_cons, true_and]
    exact verts_L_chain k v' hv' w' hw'

/-- **`teo:cotas`, equality cases**: for linear `T = L` (with `k+1` vertices) the
linear-extension lower bound and the chain-partition upper bound (one chain) are
both equal to `sh(S, L)`. -/
theorem teo_cotas_eq_linear (S : Tree) (k : Nat) :
    Om S (L k).size = sh S (L k) ∧ IsChainPartition (L k) [verts (L k)] ∧
      prodList ([verts (L k)].map fun c => Om S c.length) = sh S (L k) := by
  refine ⟨by rw [size_L]; rfl, ⟨by simpa using nodup_verts (L k), by simp, ?_⟩, ?_⟩
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact verts_L_chain k
  · simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, length_verts, size_L]; rfl

def attachRoot : List (List Vertex) → List (List Vertex)
  | [] => [[[]]]
  | c :: cs => ([] :: c) :: cs

def tagIdx : Nat → List (List (List Vertex)) → List (List Vertex)
  | _, [] => []
  | i, X :: Xs => X.map (fun c => c.map (i :: ·)) ++ tagIdx (i + 1) Xs

/-- The partition of `V(T)` into chains in which every vertex joins the chain of
its first child; each chain ends at a maximal vertex. -/
def chainP : Tree → List (List Vertex)
  | node cs => attachRoot (tagIdx 0 (cs.map chainP))

theorem flatten_tagIdx : ∀ (i : Nat) (Xs : List (List (List Vertex))),
    (tagIdx i Xs).flatten = withIdx i (Xs.map List.flatten)
  | _, [] => rfl
  | i, X :: Xs => by
    simp only [tagIdx, List.flatten_append, withIdx, List.map_cons, flatten_tagIdx (i + 1) Xs,
      List.map_flatten]

theorem flatten_chainP : ∀ T : Tree, (chainP T).flatten = verts T
  | node cs => by
    have : (cs.map chainP).map List.flatten = cs.map verts := by
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      have := size_lt_of_mem hc
      exact flatten_chainP c
    cases h : tagIdx 0 (cs.map chainP) with
    | nil =>
      have h' := flatten_tagIdx 0 (cs.map chainP)
      rw [h, this] at h'
      simp only [chainP, h, attachRoot, verts, ← h']; rfl
    | cons c rest =>
      have h' := flatten_tagIdx 0 (cs.map chainP)
      rw [h, this] at h'
      simp only [chainP, h, attachRoot, verts, ← h', List.flatten_cons, List.cons_append]
termination_by T => T.size

theorem mem_tagIdx : ∀ {i : Nat} {Xs : List (List (List Vertex))} {c : List Vertex},
    c ∈ tagIdx i Xs → ∃ k, ∃ X ∈ Xs, ∃ c' ∈ X, c = c'.map (k :: ·)
  | _, [], _, h => by simp [tagIdx] at h
  | i, X :: Xs, c, h => by
    simp only [tagIdx, List.mem_append, List.mem_map] at h
    rcases h with ⟨c', hc', rfl⟩ | h
    · exact ⟨i, X, List.mem_cons_self .., c', hc', rfl⟩
    · obtain ⟨k, Y, hY, c', hc', rfl⟩ := mem_tagIdx h
      exact ⟨k, Y, List.mem_cons_of_mem _ hY, c', hc', rfl⟩

theorem chainP_chain : ∀ (T : Tree), ∀ c ∈ chainP T, ∀ v ∈ c, ∀ w ∈ c, v <+: w ∨ w <+: v
  | node cs => by
    have hX : ∀ c ∈ tagIdx 0 (cs.map chainP), ∀ v ∈ c, ∀ w ∈ c, v <+: w ∨ w <+: v := by
      intro c hc v hv w hw
      obtain ⟨k, X, hX, c', hc', rfl⟩ := mem_tagIdx hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hX
      obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      have := size_lt_of_mem ht
      simp only [List.cons_prefix_cons, true_and]
      exact chainP_chain t c' hc' v' hv' w' hw'
    simp only [chainP]
    generalize tagIdx 0 (cs.map chainP) = X at hX
    cases X with
    | nil => simp [attachRoot]
    | cons c0 rest =>
      intro c hc v hv w hw
      simp only [attachRoot, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [List.mem_cons] at hv hw
        rcases hv with rfl | hv
        · exact Or.inl List.nil_prefix
        rcases hw with rfl | hw
        · exact Or.inr List.nil_prefix
        exact hX c0 (List.mem_cons_self ..) v hv w hw
      · exact hX c (List.mem_cons_of_mem _ hc) v hv w hw
termination_by T => T.size

theorem chainP_partition (T : Tree) : IsChainPartition T (chainP T) where
  nodup := by rw [flatten_chainP]; exact nodup_verts T
  mem := fun v => by rw [flatten_chainP]
  chain := chainP_chain T

/-- `teo:cotas` (upper), with the canonical chain partitions: an unconditional bound. -/
theorem teo_cotas_upper_canonical (S T : Tree) :
    sh S T ≤ prodList ((chainP T).map fun c => Om S c.length) ∧
    sh S T ≤ prodList ((chainP S).map fun c =>
      prodList ((chainP T).map fun c' => binom (c.length + c'.length) c.length)) :=
  ⟨teo_cotas_upper S T _ (chainP_partition T),
   teo_cotas_upper' S T _ _ (chainP_partition S) (chainP_partition T)⟩

/-! ## 11. Comparison with Hoffbeck–Moerdijk, Prop. 3.3 -/

/-- Lengths `|α|` (in vertices) of the branches (root-to-maximal-vertex paths). -/
def attachB : List Nat → List Nat
  | [] => [1]
  | b :: bs => (b :: bs).map (· + 1)

def brs : Tree → List Nat
  | node cs => attachB (cs.map brs).flatten

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

/-- `h_T`, the height: number of vertices of a longest branch. -/
def height : Tree → Nat
  | node cs => 1 + maxList (cs.map height)

theorem maxList_le_sumList : ∀ {l l' : List Nat}, l.length = l'.length →
    (∀ i (h : i < l.length) (h' : i < l'.length), l[i] ≤ l'[i]) → maxList l ≤ sumList l'
  | [], [], _, _ => Nat.le_refl _
  | x :: l, y :: l', hl, h => by
    have h0 := h 0 (by simp) (by simp)
    have ih := maxList_le_sumList (l := l) (l' := l') (by simpa using hl)
      fun i hi hi' => h (i + 1) (by simp; omega) (by simp; omega)
    simp only [maxList, sumList, List.getElem_cons_zero] at *
    omega

theorem height_le_size : ∀ T : Tree, height T ≤ T.size
  | node cs => by
    simp only [height, Tree.size]
    have : maxList (cs.map height) ≤ sumList (cs.map Tree.size) := by
      apply maxList_le_sumList (by simp)
      intro i h h'
      simp only [List.getElem_map]
      have := size_lt_of_mem (List.getElem_mem (l := cs) (by simpa using h))
      exact height_le_size _
    omega
termination_by T => T.size

theorem binom_succ_le (n k : Nat) : binom n k ≤ binom (n + 1) k := by
  cases k with
  | zero => simp [binom]
  | succ k => simp only [binom]; omega

/-- `C(a+b, a)` is monotone in `a` and in `b`. -/
theorem binom_mono {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    binom (a + b) a ≤ binom (a' + b') a' := by
  have stepb : ∀ a b, binom (a + b) a ≤ binom (a + (b + 1)) a := fun a b => by
    rw [show a + (b + 1) = (a + b) + 1 from by omega]; exact binom_succ_le _ _
  have stepa : ∀ a b, binom (a + b) a ≤ binom ((a + 1) + b) (a + 1) := fun a b => by
    rw [binom_symm, binom_symm (a + 1), show a + 1 + b = (a + b) + 1 from by omega]
    exact binom_succ_le _ _
  obtain ⟨i, rfl⟩ : ∃ i, a' = a + i := ⟨a' - a, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b' = b + j := ⟨b' - b, by omega⟩
  have hb : ∀ j, binom (a + b) a ≤ binom (a + (b + j)) a := by
    intro j; induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (by rw [← Nat.add_assoc b]; exact stepb a (b + j))
  have ha : ∀ i, binom (a + (b + j)) a ≤ binom ((a + i) + (b + j)) (a + i) := by
    intro i; induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans ih (by rw [← Nat.add_assoc a]; exact stepa (a + i) (b + j))
  exact Nat.le_trans (hb j) (ha i)

/-- **HM lower bound vs (lower1)**: `C(h_S+h_T, h_S) ≤ C(n_S+n_T, n_S) ≤ sh(S,T)`
(because `n ≥ h`). -/
theorem hm_lower_le (S T : Tree) :
    binom (height S + height T) (height S) ≤ binom (S.size + T.size) S.size ∧
    binom (S.size + T.size) S.size ≤ sh S T :=
  ⟨binom_mono (height_le_size S) (height_le_size T),
   Nat.le_trans (teo_cotas_lower1_binom S T) (teo_cotas_lower1 S T)⟩

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_pos : ∀ n k, k ≤ n → 0 < binom n k
  | _, 0, _ => by simp [binom]
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom]; have := binom_pos n k (by omega); omega

/-- Strictness: if `n_S > h_S` (i.e. `S` is not linear), the binomial lower bound
`C(n_S+n_T, n_S)` is strictly better than HM's `C(h_S+h_T, h_S)`. -/
theorem hm_lower_strict (S T : Tree) (h : height S < S.size) :
    binom (height S + height T) (height S) < binom (S.size + T.size) S.size := by
  have h1 : binom (height S + height T) (height S) ≤ binom (height S + T.size) (height S) :=
    binom_mono (Nat.le_refl _) (height_le_size T)
  obtain ⟨m, hm⟩ : ∃ m, T.size = m + 1 := ⟨T.size - 1, by have := size_pos T; omega⟩
  have h2 : binom (height S + T.size) (height S) < binom (height S + 1 + T.size) (height S + 1) := by
    rw [hm, binom_symm, binom_symm (height S + 1),
      show height S + 1 + (m + 1) = (height S + (m + 1)) + 1 from by omega]
    simp only [binom]
    have := binom_pos (height S + (m + 1)) m (by omega)
    omega
  have h3 : binom (height S + 1 + T.size) (height S + 1) ≤ binom (S.size + T.size) S.size :=
    binom_mono (by omega) (Nat.le_refl _)
  omega

/-- HM's final upper bound `∏_{α,β} C(|α|+|β|, |β|)`. -/
def hmFinal (S T : Tree) : Nat :=
  prodList ((brs S).map fun a => prodList ((brs T).map fun b => binom (a + b) b))

/-- HM's intermediate upper bound
`∏_{α,β} C(|α|-1+|β|, |β|) + ∏_{α,β} C(|α|+|β|-1, |α|)`. -/
def hmInt (S T : Tree) : Nat :=
  prodList ((brs S).map fun a => prodList ((brs T).map fun b => binom (a - 1 + b) b)) +
  prodList ((brs S).map fun a => prodList ((brs T).map fun b => binom (a + b - 1) a))

/-- Pointwise `≤` of two lists of the same length. -/
inductive LeL : List Nat → List Nat → Prop
  | nil : LeL [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → LeL as bs → LeL (a :: as) (b :: bs)

theorem LeL.append : ∀ {l₁ l₂ m₁ m₂ : List Nat}, LeL l₁ m₁ → LeL l₂ m₂ → LeL (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab h₁, h₂ => .cons hab (LeL.append h₁ h₂)

theorem LeL.succ_right : ∀ {l m : List Nat}, LeL l m → LeL l (m.map (· + 1))
  | _, _, .nil => .nil
  | _, _, .cons hab h => .cons (Nat.le_succ_of_le hab) h.succ_right

theorem prodList_le_LeL {f g : Nat → Nat} (hfg : ∀ a b, a ≤ b → f a ≤ g b) :
    ∀ {l m : List Nat}, LeL l m → prodList (l.map f) ≤ prodList (m.map g)
  | _, _, .nil => Nat.le_refl _
  | _, _, .cons hab h => Nat.mul_le_mul (hfg _ _ hab) (prodList_le_LeL hfg h)

def attachL : List Nat → List Nat
  | [] => [1]
  | a :: as => (a + 1) :: as

theorem lengths_tagIdx : ∀ (i : Nat) (Xs : List (List (List Vertex))),
    (tagIdx i Xs).map List.length = (Xs.map fun X => X.map List.length).flatten
  | _, [] => rfl
  | i, X :: Xs => by
    simp [tagIdx, lengths_tagIdx (i + 1) Xs, Function.comp_def]

theorem lengths_attachRoot (X : List (List Vertex)) :
    (attachRoot X).map List.length = attachL (X.map List.length) := by
  cases X <;> rfl

/-- Every chain of `chainP T` is at most as long as the corresponding branch
(chain `k` ends at maximal vertex `k`, which ends branch `k`). -/
theorem chainP_le_brs : ∀ T : Tree, LeL ((chainP T).map List.length) (brs T)
  | node cs => by
    simp only [chainP, brs, lengths_attachRoot, lengths_tagIdx, List.map_map]
    have hf : LeL ((cs.map ((List.map List.length) ∘ chainP)).flatten) (cs.map brs).flatten := by
      have : ∀ cs' : List Tree, (∀ c ∈ cs', c.size < (node cs).size) →
          LeL ((cs'.map ((List.map List.length) ∘ chainP)).flatten) (cs'.map brs).flatten := by
        intro cs' hcs'
        induction cs' with
        | nil => exact .nil
        | cons c cs' ih =>
          simp only [List.map_cons, List.flatten_cons]
          have := hcs' c (List.mem_cons_self ..)
          exact (chainP_le_brs c).append (ih fun c' hc' => hcs' c' (List.mem_cons_of_mem _ hc'))
      exact this cs fun c hc => size_lt_of_mem hc
    generalize (cs.map ((List.map List.length) ∘ chainP)).flatten = A at hf
    generalize (cs.map brs).flatten = B at hf
    cases hf with
    | nil => exact .cons (Nat.le_refl _) .nil
    | cons hab h => exact .cons (Nat.succ_le_succ hab) h.succ_right
termination_by T => T.size

/-- **(upper), second bound, vs HM's final upper bound**: with the canonical chain
partitions (each chain contains exactly one maximal vertex),
`∏_{c∈π_S}∏_{c'∈π_T} C(|c|+|c'|, |c|) ≤ ∏_{α,β} C(|α|+|β|, |β|)`. -/
theorem hm_final_comparison (S T : Tree) :
    prodList ((chainP S).map fun c =>
      prodList ((chainP T).map fun c' => binom (c.length + c'.length) c.length)) ≤ hmFinal S T := by
  have e : ((chainP S).map fun c =>
      prodList ((chainP T).map fun c' => binom (c.length + c'.length) c.length)) =
      ((chainP S).map List.length).map (fun a =>
        prodList (((chainP T).map List.length).map fun b => binom (a + b) a)) := by
    simp [List.map_map, Function.comp_def]
  rw [e, hmFinal]
  apply prodList_le_LeL _ (chainP_le_brs S)
  intro a a' ha
  apply prodList_le_LeL _ (chainP_le_brs T)
  intro b b' hb
  rw [← binom_symm]
  exact binom_mono ha hb

/-- `sh(S,T) ≤ (chain bound) ≤ (binomial chain bound) ≤ HM final bound`. -/
theorem sh_le_hmFinal (S T : Tree) : sh S T ≤ hmFinal S T :=
  Nat.le_trans (teo_cotas_upper_canonical S T).2 (hm_final_comparison S T)

theorem brs_L : ∀ k, brs (L k) = [k + 1]
  | 0 => by simp [L, brs, attachB]
  | k + 1 => by
    simp only [L]; rw [brs]; simp [brs_L k, attachB]

theorem height_L : ∀ k, height (L k) = k + 1
  | 0 => by simp [L, height, maxList]
  | k + 1 => by
    simp only [L]; rw [height]; simp [height_L k, maxList]; omega

/-- For linear trees all the bounds are exact: HM's lower, intermediate and final
bounds, and (by `teo_cotas_eq_linear`) ours. -/
theorem hm_eq_linear (a b : Nat) :
    binom (height (L a) + height (L b)) (height (L a)) = sh (L a) (L b) ∧
    hmInt (L a) (L b) = sh (L a) (L b) ∧ hmFinal (L a) (L b) = sh (L a) (L b) := by
  simp only [height_L, hmInt, hmFinal, brs_L, List.map_cons, List.map_nil, prodList,
    Nat.mul_one, sh_L_L]
  refine ⟨?_, ?_, ?_⟩
  · congr 1; omega
  · rw [show a + 1 - 1 + (b + 1) = a + (b + 1) from by omega,
      show a + 1 + (b + 1) - 1 = a + (b + 1) from by omega,
      show a + b + 2 = a + (b + 1) + 1 from by omega, ← binom_symm a (b + 1), binom_succ_succ]
  · rw [show a + b + 2 = a + 1 + (b + 1) from by omega, binom_symm]

/-- The canonical partition has exactly one chain per branch (`w` chains). -/
theorem LeL.length_eq : ∀ {l m : List Nat}, LeL l m → l.length = m.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length_eq]

theorem length_chainP (T : Tree) : (chainP T).length = (brs T).length := by
  rw [← (chainP_le_brs T).length_eq, List.length_map]

/-! ### The one-sided chain bound can be worse than HM's intermediate bound -/

def C : Tree := node []
def claw : Tree := node [node [], node []]

/-- `S = C` (one vertex), `T` = the claw: the chain bound `∏_{c∈π_T} Ω_{V(S)}(|c|+1) = 6`
exceeds HM's intermediate bound `5 = sh`; the symmetric chain bound
`∏_{c∈π_S} Ω_{V(T)}(|c|+1) = 5` does not, so the minimum of the two is `5`. -/
example : prodList ((chainP claw).map fun c => Om C c.length) = 6 ∧ hmInt C claw = 5 ∧
    prodList ((chainP C).map fun c => Om claw c.length) = 5 ∧ sh C claw = 5 ∧
    hmFinal C claw = 9 := by native_decide

/-- The canonical chain partition of the claw has chains of sizes 2 and 1. -/
example : (chainP claw).map List.length = [2, 1] := by native_decide

/-- The examples of `teo:cotas`: `S` the claw, `T = L_1` (one vertex). -/
example : sh claw C = 5 ∧ binom (claw.size + C.size) claw.size = 4 ∧
    d C ^ (maxV claw).length = 4 ∧
    prodList ((chainP claw).map fun c =>
      prodList ((chainP C).map fun c' => binom (c.length + c'.length) c.length)) = 6 := by
  native_decide

/-! ## 12. `prop:imposible` -/

/-- The six coarse statistics `n, h, w` of a tree. -/
def stats (T : Tree) : Nat × Nat × Nat := (T.size, height T, (maxV T).length)

/-- If two trees have the same statistics but `r · sh(S,S) < sh(S',S')`, no function of
the statistics of `(S,T)` approximates `sh(S,T)` within a factor `r`, from below or above. -/
theorem no_formula (S S' : Tree) (hs : stats S = stats S') (r : Nat)
    (hgap : r * sh S S < sh S' S') :
    (¬ ∃ F : Nat × Nat × Nat → Nat × Nat × Nat → Nat,
        ∀ A B, F (stats A) (stats B) ≤ sh A B ∧ sh A B ≤ r * F (stats A) (stats B)) ∧
    (¬ ∃ G : Nat × Nat × Nat → Nat × Nat × Nat → Nat,
        ∀ A B, sh A B ≤ G (stats A) (stats B) ∧ G (stats A) (stats B) ≤ r * sh A B) := by
  constructor
  · rintro ⟨F, hF⟩
    have h1 := (hF S S).1
    have h2 := (hF S' S').2
    rw [← hs] at h2
    have := Nat.mul_le_mul_left r h1
    omega
  · rintro ⟨G, hG⟩
    have h1 := (hG S S).2
    have h2 := (hG S' S').1
    rw [← hs] at h2
    omega

/-- `S`: a chain of three vertices crowned by four maximal vertices. -/
def S7 : Tree := node [node [node [node [], node [], node [], node []]]]
/-- `S'`: a root with three maximal children and a chain of three vertices. -/
def S7' : Tree := node [node [], node [], node [], node [node [node []]]]

/-- **`prop:imposible`**: `n = 7, h = 4, w = 4` for both, `sh(S,S) = 1 892 750`,
`sh(S',S') = 113 776 542 > 60 · sh(S,S)`; hence no function of the statistics is
within a factor 60 of `sh`. -/
example : stats S7 = (7, 4, 4) ∧ stats S7' = (7, 4, 4) ∧ sh S7 S7 = 1892750 ∧
    sh S7' S7' = 113776542 := by native_decide

example : (¬ ∃ F : Nat × Nat × Nat → Nat × Nat × Nat → Nat,
        ∀ A B, F (stats A) (stats B) ≤ sh A B ∧ sh A B ≤ 60 * F (stats A) (stats B)) ∧
    (¬ ∃ G : Nat × Nat × Nat → Nat × Nat × Nat → Nat,
        ∀ A B, sh A B ≤ G (stats A) (stats B) ∧ G (stats A) (stats B) ≤ 60 * sh A B) :=
  no_formula S7 S7' (by native_decide) 60 (by native_decide)

end ShuffleBounds
