import ShuffleKLatticeTrees

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# The exchange order on k-fold shuffles: covers, bounds, reversal, word families
(Lean 4 core, no Mathlib)

Standalone. Everything up to "Part 3" is copied literally from
`ShuffleKLatticeTrees.lean` (definitions and proofs: `IsSh`, `Step`, `exLe`,
`Inv`, `word`, `InvW`, `system`, `exLe_iff_inv_subset`, `inv_injective`,
`word_injective`, `lazy_isLUB`, `exchange_isLattice`, …). Part 3 is new and
formalises, for every list `ts` of stump-free trees (`hsf : ∀ t ∈ ts, t.SF`),
the parts of `latex/extensiones/extensiones.tex`, sec. kgraduado, that were not
in `ShuffleKLatticeTrees.lean`:

* Prop. korden (ii): `step_isCover` (every ascending exchange is a cover), via
  `step_unique` (two exchanges from the same shuffle with nested `Inv` agree).
* Prop. korden (iii) and Cor. kqprop (iii): `rmin`/`rmax` (cross the first/last
  non-trivial tree at every state), `rmin_le`, `le_rmax`, `inv_empty_iff`
  (`R_min` is the only shuffle with `Inv = ∅`), `inv_rmax_iff` (`Inv(R_max) = 𝒢`),
  `inv_full_iff`, `lazy_nil_eq_rmin`, `rmax_eq_rev_rmin`.
* Prop. korden (iv): `revSh`, `revOf`, `exLe_rev_iff`, `reverse_antiIso`.
* Thm. kreticulo (iii), meet by reversal: `meetRev`, `meetRev_isGLB`.
* Prop. kfamilias: `word_agree` ((i)), `word_chainShuffle`, `word_consistent`,
  `exists_of_consistent`, `consistent_iff_word`, `existsUnique_of_consistent` ((ii)).

No `sorry`, no `native_decide`; the examples at the end are checked by `rfl`.
-/

/-!
# The exchange order on k-fold shuffles of stump-free trees is a lattice
(Lean 4 core, no Mathlib)

Companion to `latex/extensiones/borradores/klattice.tex` and
`klattice_lean.tex`. Standalone: Part 1 (the abstract `GreedySystem` and its
theorems) and the type definitions `PT`, `Sh`, `Letter`, `PT.size`,
`PT.sizeL`, `prodLists` (and, in the faithfulness section, `State`, `PT.sub`,
`PT.isLeaf`, `push`, `cur`, `gen`, `fuelOf`, `init`, `allSh`, `kidAt`,
`headTree`, `arityOf`, `rootEx`, `up`, `upL`) are copied literally from
`ShuffleKLattice.lean`.

**Main theorem.** `exchange_isLattice ts hsf a b`: for every list `ts` of
stump-free trees (`hsf : ∀ t ∈ ts, t.SF`) and all k-fold shuffles `a b` of
`ts`, `a` and `b` have a join and a meet for `exLe ts`, the reflexive-transitive
closure of the ascending exchanges. It is obtained by instantiating Part 1
(`system ts : GreedySystem (ShOf ts) Tri`), every hypothesis of which is proved
here for actual shuffles; no step uses `native_decide` or examples. Also:
`exLe_iff_inv_subset` / `exLe_iff_invW_subset` (Thm. kreticulo (i), Cor.
kmultinomial), `lazy_isLUB` (Thm. kreticulo (ii)), `lazy_inv_self`
(`G(Inv R) = R`), `inv_injective`, `word_injective`.

**The model.** Everything is stated *relative to the current subtrees*: a
list `ts : List PT` plays the role of `(S_1[e_1], …, S_k[e_k])` at a state `e`
(`tr ts i`, with `η` out of range), and crossing the root of `ts[i]` through its
input `a` gives `descend ts i a`. At the top level (`e` = the root edges) the
current subtrees are the trees themselves and relative paths are absolute.

* `IsSh ts R` (k-fold shuffles): `R = η` if all trees are `η`; otherwise
  `R = node i cs` with `tr ts i = node ds`, `|cs| = |ds|` and `cs[a]` a shuffle
  of `descend ts i a`. This is the root decomposition used in the paper
  (proof of Prop. reck): the root of a shuffle is a copy of the root `r_i` of
  some non-trivial `S_i`, and above its input `a` sits a shuffle of
  `S^(i,a)`. `mem_allSh_iff` proves that `IsSh ts R ↔ R ∈ allSh ts`, the
  executable generator of `ShuffleKLattice.lean` (Part 2), written with
  absolute states. The bijection between these terms and the paper's trees
  with k-tuple edges (Def. of k-fold shuffle) is the same one as there:
  `node i cs` is the vertex `(e_1, …, v_i, …, e_k)` with `v_i` the root of
  `S_i[e_i]`, the state `e` being recorded by the path from the root.
* `Step R R'` (ascending exchange, Def. kintercambio): `root` is the exchange
  at the root, `lowerSh i j m n G → upperSh i j m n G` with `i < j`, `m ≥ 1`:
  a copy of `v ∈ S_i` with inputs `a < m`, each carrying a copy of the same
  `w ∈ S_j` with inputs `b < n` and `G a b` above, becomes a copy of `w`
  carrying copies of `v`, with `G a b` above the input `(a, b)`; `cong` performs
  an exchange inside the shuffle above one input (exchange at a non-root
  vertex). `isSh_step`: exchanges map shuffles to shuffles. `step_iff_up`:
  on shuffles, `Step R R'` iff `R' ∈ up R`, the executable exchange function
  of `ShuffleKLattice.lean`. The order is
  `exLe ts := Le (fun x y : ShOf ts => Step x.1 y.1)` on
  `ShOf ts = {R // IsSh ts R}`.
* `Inv ts R` (branch inversions): a triple `(λ, u, u')` is a branch `λ` (one
  leaf path per tree, as a function `Nat → List Nat`) and two letters
  `(tree, vertex path)`. `Inv` is defined recursively (`Root`: the inversions
  `(λ, u, v_i)` created by the root; `lift`: those above an input, with paths
  prefixed). `inv_iff_invW` proves it equals `InvW`, the paper's definition:
  `λ` a branch, `t(u) < t(u')` and `u'` before `u` in the word `W_λ(R)`.
* `greedyF` is the lazy shuffle `G(X)` of Def. kperezoso for
  `X = ⋃_{R ∈ L} Inv(R)`: `Blocked ts L i` iff some `(λ, v_i, u') ∈ X`;
  `choice` picks the least non-trivial non-blocked index.

**Proof outline** (see `klattice_lean.tex` for where it departs from the paper).
`step_inv` (Prop. korden (i)); `greedyF_isSh`, `greedyF_cover` (Lemma
kperezoso (i)); `inv_decomp`, `inv_of_restr`, `restr_of_inv` (restriction of
a shuffle to the state above an input, `restr`); `blocked_restr` (Step 1 of
Lemma kclave, by induction along the shuffle instead of Prop. kfamilias (i));
`descent` (Lemma kclave, by induction on the fuel/size); `exists_enum`
(finiteness); potential `rankSh R` = number of shuffles whose `Inv` is
contained in `Inv R`.
-/

namespace KLattice

/-! ## Part 3 (new in `ShuffleKOrder.lean`): covers, minimum, maximum, reversal, meet -/

/-! ### Every ascending exchange is a cover (Prop. korden (ii)) -/

theorem step_cases {R R' : Sh} (h : Step R R') :
    (∃ i j m n G, i < j ∧ 0 < m ∧ R = lowerSh i j m n G ∧ R' = upperSh i j m n G) ∨
    (∃ i b cs c c', cs[b]? = some c ∧ Step c c' ∧ R = .node i cs ∧
      R' = .node i (cs.set b c')) := by
  cases h with
  | root i j m n G h1 h2 => exact .inl ⟨i, j, m, n, G, h1, h2, rfl, rfl⟩
  | cong i b cs c c' h1 h2 => exact .inr ⟨i, b, cs, c, c', h1, h2, rfl, rfl⟩

/-- A root exchange is determined by the shuffle it starts from. -/
theorem upper_eq_of_lower {i j m n i' j' m' n' : Nat} {G G' : Nat → Nat → Sh} (hm : 0 < m)
    (h : lowerSh i j m n G = lowerSh i' j' m' n' G') :
    upperSh i j m n G = upperSh i' j' m' n' G' := by
  simp only [lowerSh, Sh.node.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hm' : m = m' := by simpa using congrArg List.length h
  subst hm'
  have h0 := congrArg (fun l => l[0]?) h
  simp only [getElem?_range_map_of _ hm, Option.some.injEq, Sh.node.injEq] at h0
  obtain ⟨rfl, h0⟩ := h0
  have hn : n = n' := by simpa using congrArg List.length h0
  subst hn
  have hG : ∀ a b, a < m → b < n → G a b = G' a b := by
    intro a b ha hb
    have h1 := congrArg (fun l => l[a]?) h
    simp only [getElem?_range_map_of _ ha, Option.some.injEq, Sh.node.injEq] at h1
    have h2 := congrArg (fun l => l[b]?) h1.2
    simpa [getElem?_range_map_of _ hb] using h2
  simp only [upperSh]
  congr 1
  apply List.map_congr_left
  intro b hb
  congr 1
  apply List.map_congr_left
  intro a ha
  exact hG a b (List.mem_range.mp ha) (List.mem_range.mp hb)

theorem isSh_lower {ts : List PT} {i j m n : Nat} {G : Nat → Nat → Sh}
    (h : IsSh ts (lowerSh i j m n G)) (hm : 0 < m) (hij : i ≠ j) :
    ∃ di dj, tr ts i = .node di ∧ m = di.length ∧ tr ts j = .node dj ∧ n = dj.length := by
  obtain ⟨di, hi, hlen, hch⟩ := h.node_inv
  simp only [List.length_map, List.length_range] at hlen
  have h0 := hch 0 _ (getElem?_range_map_of _ hm)
  obtain ⟨dj, hj, hlen', _⟩ := h0.node_inv
  rw [tr_descend_ne (Ne.symm hij)] at hj
  simp only [List.length_map, List.length_range] at hlen'
  exact ⟨di, dj, hi, hlen, hj, hlen'⟩

theorem not_inv_lift {ts : List PT} {i b : Nat} {cs : List Sh} {c : Sh} {g : Tri}
    (hc : cs[b]? = some c) (h : ¬ Inv (descend ts i b) c g) :
    ¬ Inv ts (.node i cs) (liftT i b g) := by
  intro h'
  rcases inv_node_iff.mp h' with hr | ⟨a, d, g', hd, he, hg'⟩
  · exact liftL_ne_root i b _ hr.1
  · obtain ⟨rfl, rfl⟩ := liftT_inj he
    rw [hc] at hd; cases hd
    exact h hg'

/-- Two ascending exchanges from the same shuffle `R`, `R → R₁` and `R → R₂`,
with `Inv(R₂) ⊆ Inv(R₁)`, are the same exchange. -/
theorem step_unique {R R₁ : Sh} (hs : Step R R₁) : ∀ ts R₂, SFL ts → IsSh ts R → Step R R₂ →
    (∀ g, Inv ts R₂ g → Inv ts R₁ g) → R₂ = R₁ := by
  induction hs with
  | root i j m n G hij hm =>
    intro ts R₂ hsf hR hs2 hsub
    rcases step_cases hs2 with ⟨i', j', m', n', G', _, _, he, rfl⟩ |
      ⟨i', b, cs, c, c', hc, hcc, he, rfl⟩
    · exact (upper_eq_of_lower hm he).symm
    · obtain rfl : i = i' := by simp only [lowerSh, Sh.node.injEq] at he; exact he.1
      have hR' := hR
      rw [he] at hR'
      obtain ⟨_, _, _, hch⟩ := hR'.node_inv
      have hcS := hch b c hc
      obtain ⟨_, g, hg1, hg2⟩ :=
        step_inv hcc (descend ts i b) (SFL_descend hsf i b) hcS (isSh_step hcc _ hcS)
      have h1 : Inv ts (.node i (cs.set b c')) (liftT i b g) := .lift (getElem?_set_of hc) hg1
      obtain ⟨di, dj, hi, hm', hj, hn⟩ := isSh_lower hR hm (Nat.ne_of_lt hij)
      rcases inv_root_up (Nat.ne_of_lt hij) hi hm' hj hn (hsub _ h1) with h2 | ⟨h2, _⟩
      · rw [he] at h2; exact (not_inv_lift hc hg2 h2).elim
      · exact (liftL_ne_root i b _ h2).elim
  | cong i b cs c c₁ hc _ ih =>
    intro ts R₂ hsf hR hs2 hsub
    obtain ⟨di, hi, _, hch⟩ := hR.node_inv
    rcases step_cases hs2 with ⟨i', j', m', n', G', hij', _, he, rfl⟩ |
      ⟨i', b', cs', d, d', hd, hdd, he, rfl⟩
    · obtain rfl : i = i' := by simp only [lowerSh, Sh.node.injEq] at he; exact he.1
      obtain ⟨lam, hlam⟩ := exists_branch hsf
      have h1 : Inv ts (upperSh i j' m' n' G') (lam, (i, []), (j', [])) :=
        .root ⟨rfl, hlam, hij', inChain_root (branch_ne_nil hlam hi)⟩
      exact absurd (hsub _ h1) (fun h => inv_node_fst_ne h rfl)
    · simp only [Sh.node.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hdS := hch b' d hd
      obtain ⟨_, g, hg1, hg2⟩ :=
        step_inv hdd _ (SFL_descend hsf i b') hdS (isSh_step hdd _ hdS)
      have h1 := hsub _ (Inv.lift (getElem?_set_of hd) hg1)
      by_cases e : b' = b
      · subst e
        rw [hc] at hd; cases hd
        congr 1
        rw [ih (descend ts i b') d' (SFL_descend hsf i b') (hch b' c hc) hdd ?_]
        intro g' hg'
        have := hsub _ (Inv.lift (getElem?_set_of hc) hg')
        rcases inv_node_iff.mp this with hr | ⟨a, e, g'', he2, he3, hg''⟩
        · exact absurd hr.1 (liftL_ne_root i b' _)
        · obtain ⟨rfl, rfl⟩ := liftT_inj he3
          rw [getElem?_set_of hc] at he2; cases he2; exact hg''
      · exact (not_inv_lift (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hd) hg2 h1).elim

/-- The first step of a chain. -/
theorem Le.head_cases {α : Type} {step : α → α → Prop} {a c : α} (h : Le step a c) :
    a = c ∨ ∃ d, step a d ∧ Le step d c := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | ⟨d, hd, hdc⟩
    · exact .inr ⟨_, hs, .refl _⟩
    · exact .inr ⟨d, hd, .tail hdc hs⟩

section order
variable (ts : List PT)

/-- Prop. korden (ii): every ascending exchange `a → b` is a cover of the
exchange order: `a < b` and no shuffle lies strictly between them. -/
theorem step_isCover (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) (hs : Step a.1 b.1) :
    exLe ts a b ∧ a ≠ b ∧ ∀ c, exLe ts a c → exLe ts c b → c = a ∨ c = b := by
  refine ⟨.tail (.refl a) hs, ?_, ?_⟩
  · intro e
    obtain ⟨g, hg1, hg2⟩ := (step_inv hs ts (SFL_of_mem hsf) a.2 b.2).2
    rw [e] at hg2; exact hg2 hg1
  · intro c hac hcb
    rcases Le.head_cases hac with rfl | ⟨d, hd, hdc⟩
    · exact .inl rfl
    · have hsub := (exLe_iff_inv_subset ts hsf d b).mp (Le.trans hdc hcb)
      have hdb : d = b := Subtype.ext (step_unique hs ts d.1 (SFL_of_mem hsf) a.2 hd hsub)
      subst hdb
      exact .inr ((system ts (SFL_of_mem hsf)).le_antisymm hcb hdc)

end order

/-! ### The minimum `R_min` and the maximum `R_max` (Prop. korden (iii)) -/

def PT.isNode : PT → Bool
  | .leaf => false
  | .node _ => true

theorem isNode_false {t : PT} (h : t.isNode = false) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node _ => cases h

theorem isNode_true {t : PT} (h : t ≠ .leaf) : t.isNode = true := by
  cases t with
  | leaf => exact absurd rfl h
  | node _ => rfl

theorem tr_of_ge {ts : List PT} {l : Nat} (h : ts.length ≤ l) : tr ts l = .leaf := by
  simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- The first non-trivial current tree. -/
def firstNT (ts : List PT) : Option Nat := firstFrom (fun i => (tr ts i).isNode) 0 ts.length

/-- Last `i < n` with `p i`. -/
def lastBelow (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if p n then some n else lastBelow p n

/-- The last non-trivial current tree. -/
def lastNT (ts : List PT) : Option Nat := lastBelow (fun i => (tr ts i).isNode) ts.length

theorem lastBelow_some (p : Nat → Bool) : ∀ n l, lastBelow p n = some l →
    l < n ∧ p l = true ∧ ∀ i, l < i → i < n → p i = false := by
  intro n
  induction n with
  | zero => intro l h; cases h
  | succ n ih =>
    intro l h
    simp only [lastBelow] at h
    by_cases hn : p n = true
    · simp only [hn, ite_true] at h; cases h
      exact ⟨by omega, hn, fun i h1 h2 => absurd h2 (by omega)⟩
    · simp only [hn] at h
      obtain ⟨h1, h2, h3⟩ := ih l h
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      by_cases e : i = n
      · subst e; simpa using hn
      · exact h3 i hi1 (by omega)

theorem lastBelow_none (p : Nat → Bool) : ∀ n, lastBelow p n = none → ∀ i, i < n → p i = false := by
  intro n
  induction n with
  | zero => intro _ i h; omega
  | succ n ih =>
    intro h i hi
    simp only [lastBelow] at h
    by_cases hn : p n = true
    · simp only [hn, ite_true] at h; cases h
    · simp only [hn] at h
      by_cases e : i = n
      · subst e; simpa using hn
      · exact ih h i (by omega)

theorem firstNT_some {ts : List PT} {l : Nat} (h : firstNT ts = some l) :
    tr ts l ≠ .leaf ∧ ∀ i, i < l → tr ts i = .leaf := by
  obtain ⟨_, _, h3, h4⟩ := firstFrom_some _ _ _ _ h
  refine ⟨fun e => (by rw [e] at h3; cases h3), fun i hi => isNode_false (h4 i (Nat.zero_le _) hi)⟩

theorem all_leaf_of_isNode {ts : List PT} (h : ∀ i, i < ts.length → (tr ts i).isNode = false) :
    ∀ l, tr ts l = .leaf := by
  intro l
  by_cases hl : l < ts.length
  · exact isNode_false (h l hl)
  · exact tr_of_ge (by omega)

theorem firstNT_none {ts : List PT} (h : firstNT ts = none) : ∀ l, tr ts l = .leaf :=
  all_leaf_of_isNode fun i hi => firstFrom_none _ _ _ h i (Nat.zero_le _) (by omega)

theorem lastNT_some {ts : List PT} {l : Nat} (h : lastNT ts = some l) :
    tr ts l ≠ .leaf ∧ ∀ i, l < i → tr ts i = .leaf := by
  obtain ⟨_, h2, h3⟩ := lastBelow_some _ _ _ h
  refine ⟨fun e => (by rw [e] at h2; cases h2), fun i hi => ?_⟩
  by_cases hi' : i < ts.length
  · exact isNode_false (h3 i hi hi')
  · exact tr_of_ge (by omega)

theorem lastNT_none {ts : List PT} (h : lastNT ts = none) : ∀ l, tr ts l = .leaf :=
  all_leaf_of_isNode fun i hi => lastBelow_none _ _ h i hi

/-- The shuffle that, at every state, crosses the index chosen by `sel`. -/
def byChoice (sel : List PT → Option Nat) : Nat → List PT → Sh
  | 0, _ => .leaf
  | f + 1, ts =>
    match sel ts with
    | none => .leaf
    | some l => .node l ((List.range (tr ts l).arity).map fun b => byChoice sel f (descend ts l b))

theorem byChoice_some {sel : List PT → Option Nat} {f : Nat} {ts : List PT} {l : Nat}
    (h : sel ts = some l) : byChoice sel (f + 1) ts =
      .node l ((List.range (tr ts l).arity).map fun b => byChoice sel f (descend ts l b)) := by
  simp only [byChoice, h]

theorem byChoice_none {sel : List PT → Option Nat} {f : Nat} {ts : List PT}
    (h : sel ts = none) : byChoice sel (f + 1) ts = .leaf := by
  simp only [byChoice, h]

theorem byChoice_isSh {sel : List PT → Option Nat}
    (hnone : ∀ ts, sel ts = none → ∀ l, tr ts l = .leaf)
    (hsome : ∀ ts l, sel ts = some l → tr ts l ≠ .leaf) :
    ∀ f ts, PT.sizeL ts < f → IsSh ts (byChoice sel f ts) := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf
    cases hc : sel ts with
    | none => rw [byChoice_none hc]; exact .leaf (hnone ts hc)
    | some l =>
      rw [byChoice_some hc]
      have hn := hsome ts l hc
      cases hl : tr ts l with
      | leaf => exact absurd hl hn
      | node dl =>
        refine .node hl (by simp [PT.arity]) ?_
        intro b c hbc
        obtain ⟨hb, rfl⟩ := getElem?_range_map hbc
        exact ih _ (by have := sizeL_descend (a := b) hl; omega)

/-- `R_min`: at every state, cross the first non-trivial tree
(Cor. kqprop (iii)). -/
def rmin (ts : List PT) : Sh := byChoice firstNT (PT.sizeL ts + 1) ts

/-- `R_max`: at every state, cross the last non-trivial tree. -/
def rmax (ts : List PT) : Sh := byChoice lastNT (PT.sizeL ts + 1) ts

theorem rmin_isSh (ts : List PT) : IsSh ts (rmin ts) :=
  byChoice_isSh (fun _ h => firstNT_none h) (fun _ _ h => (firstNT_some h).1) _ ts
    (Nat.lt_succ_self _)

theorem rmax_isSh (ts : List PT) : IsSh ts (rmax ts) :=
  byChoice_isSh (fun _ h => lastNT_none h) (fun _ _ h => (lastNT_some h).1) _ ts
    (Nat.lt_succ_self _)

/-- A letter on a branch belongs to a non-trivial current tree. -/
theorem inChain_ne_leaf {ts : List PT} {lam : Br} {u : Letter} (hb : IsBranch ts lam)
    (hu : InChain lam u) : tr ts u.1 ≠ .leaf := by
  intro e
  obtain ⟨r, hr, he⟩ := hu
  have := hb u.1
  rw [e] at this
  rw [this.leaf_inv] at he
  exact hr (List.append_eq_nil_iff.mp he.symm).2

/-- `R_min` has no branch inversions. -/
theorem not_inv_rmin : ∀ f ts g, ¬ Inv ts (byChoice firstNT f ts) g := by
  intro f
  induction f with
  | zero => intro ts g h; exact not_inv_leaf h
  | succ f ih =>
    intro ts g h
    cases hc : firstNT ts with
    | none => rw [byChoice_none hc] at h; exact not_inv_leaf h
    | some l =>
      rw [byChoice_some hc] at h
      rcases inv_node_iff.mp h with hr | ⟨a, c, g', hc', rfl, hg'⟩
      · obtain ⟨_, hbr, hlt, hu⟩ := hr
        exact inChain_ne_leaf hbr hu ((firstNT_some hc).2 _ hlt)
      · obtain ⟨_, rfl⟩ := getElem?_range_map hc'
        exact ih _ _ hg'

/-- The set `𝒢` of all candidate inversions: `(λ, u, u')` with `λ` a branch,
`u`, `u'` letters on it and `t(u) < t(u')`. -/
def Gall (ts : List PT) (g : Tri) : Prop :=
  IsBranch ts g.1 ∧ g.2.1.1 < g.2.2.1 ∧ InChain g.1 g.2.1 ∧ InChain g.1 g.2.2

theorem inv_gall {ts : List PT} {R : Sh} (h : IsSh ts R) : ∀ g, Inv ts R g → Gall ts g := by
  induction h with
  | leaf => intro g hg; exact absurd hg not_inv_leaf
  | @node ts i ds cs hi hlen _ ih =>
    intro g hg
    rcases inv_node_iff.mp hg with hr | ⟨a, c, g', hc, rfl, hg'⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨h2, by rw [h1]; exact h3, h4, ?_⟩
      rw [h1]; exact inChain_root (branch_ne_nil h2 hi)
    · obtain ⟨h1, h2, h3, h4⟩ := ih a c hc g' hg'
      have ha : a < ds.length := hlen ▸ lt_of_getElem? hc
      refine ⟨branch_ascend h1 hi ha, ?_, inChain_lift h3 i a, inChain_lift h4 i a⟩
      simp only [liftT, liftL_fst]; exact h2

/-- Every candidate inversion is an inversion of `R_max`. -/
theorem gall_inv_rmax : ∀ f ts, PT.sizeL ts < f → ∀ g, Gall ts g →
    Inv ts (byChoice lastNT f ts) g := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf ⟨lam, u, u'⟩ ⟨hb, hlt, hu, hu'⟩
    simp only at hb hlt hu hu'
    have hnt := inChain_ne_leaf hb hu'
    cases hc : lastNT ts with
    | none => exact absurd (lastNT_none hc _) hnt
    | some L =>
      rw [byChoice_some hc]
      obtain ⟨hL, hLmax⟩ := lastNT_some hc
      have hu'L : u'.1 ≤ L := by
        apply Classical.byContradiction
        intro hgt
        exact hnt (hLmax _ (by omega))
      cases hl : tr ts L with
      | leaf => exact absurd hl hL
      | node dl =>
        by_cases hroot : u' = (L, [])
        · exact .root ⟨hroot, hb, by rw [hroot] at hlt; exact hlt, hu⟩
        · obtain ⟨a, p, hp, ha, hbr⟩ := branch_descend hb hl
          obtain ⟨u0', he', hu0'⟩ := inChain_unlift hu' hp hroot
          have hne : u ≠ (L, []) := by
            intro e; rw [e] at hlt; simp only at hlt; omega
          obtain ⟨u0, he, hu0⟩ := inChain_unlift hu hp hne
          have hg : liftT L a (upd lam L p, u0, u0') = (lam, u, u') := by
            simp only [liftT, upd_same, upd_upd, he, he', upd_eq_self hp]
          rw [← hg]
          refine .lift (getElem?_range_map_of _ ha) ?_
          apply ih _ (by have := sizeL_descend (a := a) hl; omega)
          refine ⟨hbr, ?_, hu0, hu0'⟩
          rw [← he, ← he', liftL_fst, liftL_fst] at hlt
          exact hlt

section minmax
variable (ts : List PT)

/-- `Inv(R_max) = 𝒢`. -/
theorem inv_rmax_iff (g : Tri) : Inv ts (rmax ts) g ↔ Gall ts g :=
  ⟨inv_gall (rmax_isSh ts) g, gall_inv_rmax _ ts (Nat.lt_succ_self _) g⟩

theorem not_inv_rmin' (g : Tri) : ¬ Inv ts (rmin ts) g := not_inv_rmin _ ts g

/-- Prop. korden (iii): `R_min` is the minimum of the exchange order. -/
theorem rmin_le (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) : exLe ts ⟨rmin ts, rmin_isSh ts⟩ R :=
  (exLe_iff_inv_subset ts hsf _ R).mpr fun g h => absurd h (not_inv_rmin' ts g)

/-- Prop. korden (iii): `R_max` is the maximum of the exchange order. -/
theorem le_rmax (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) : exLe ts R ⟨rmax ts, rmax_isSh ts⟩ :=
  (exLe_iff_inv_subset ts hsf R _).mpr fun g h => (inv_rmax_iff ts g).mpr (inv_gall R.2 g h)

/-- Cor. kqprop (iii), order version: `R_min` is the only shuffle without inversions. -/
theorem inv_empty_iff (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) :
    (∀ g, ¬ Inv ts R.1 g) ↔ R.1 = rmin ts := by
  constructor
  · intro h
    have := inv_injective ts hsf R ⟨rmin ts, rmin_isSh ts⟩
      fun g => ⟨fun h' => absurd h' (h g), fun h' => absurd h' (not_inv_rmin' ts g)⟩
    rw [this]
  · intro h g; rw [h]; exact not_inv_rmin' ts g

/-- `R_max` is the only shuffle whose inversion set is all of `𝒢`. -/
theorem inv_full_iff (hsf : ∀ t ∈ ts, t.SF) (R : ShOf ts) :
    (∀ g, Gall ts g → Inv ts R.1 g) ↔ R.1 = rmax ts := by
  constructor
  · intro h
    have := inv_injective ts hsf R ⟨rmax ts, rmax_isSh ts⟩
      fun g => ⟨fun h' => (inv_rmax_iff ts g).mpr (inv_gall R.2 g h'),
        fun h' => h g ((inv_rmax_iff ts g).mp h')⟩
    rw [this]
  · intro h g hg; rw [h]; exact (inv_rmax_iff ts g).mpr hg

/-- The lazy shuffle of the empty family is `R_min` (Thm. kreticulo (ii), `T = ∅`). -/
theorem lazy_nil_eq_rmin (hsf : ∀ t ∈ ts, t.SF) :
    ((system ts (SFL_of_mem hsf)).greedy []).1 = rmin ts := by
  have := (system ts (SFL_of_mem hsf)).le_antisymm
    ((system ts (SFL_of_mem hsf)).greedy_nil_le ⟨rmin ts, rmin_isSh ts⟩)
    (rmin_le ts hsf _)
  rw [this]

end minmax

/-! ### Reversing the list of trees (Prop. korden (iv), Thm. kreticulo (iii)) -/

mutual
/-- Reverse the tree indices `i ↦ k - 1 - i` (the bijection of Prop. kinversion). -/
def revSh (k : Nat) : Sh → Sh
  | .leaf => .leaf
  | .node i cs => .node (k - 1 - i) (revShL k cs)
def revShL (k : Nat) : List Sh → List Sh
  | [] => []
  | c :: cs => revSh k c :: revShL k cs
end

theorem revShL_eq (k : Nat) (cs : List Sh) : revShL k cs = cs.map (revSh k) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [revShL, ih]

theorem revSh_node (k i : Nat) (cs : List Sh) :
    revSh k (.node i cs) = .node (k - 1 - i) (cs.map (revSh k)) := by
  simp [revSh, revShL_eq]

/-- `ts'` is `ts` reversed, as lists of current trees with `k` slots:
`tr ts' l = tr ts (k - 1 - l)` for `l < k`, and both are `η` from `k` on. -/
def RevRel (k : Nat) (ts ts' : List PT) : Prop :=
  (∀ l, k ≤ l → tr ts l = .leaf) ∧ (∀ l, k ≤ l → tr ts' l = .leaf) ∧
    ∀ l, l < k → tr ts' l = tr ts (k - 1 - l)

theorem revRel_symm {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') : RevRel k ts' ts := by
  refine ⟨h.2.1, h.1, fun l hl => ?_⟩
  rw [h.2.2 (k - 1 - l) (by omega)]
  congr 1; omega

theorem revRel_lt {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') {i : Nat}
    (hi : tr ts i ≠ .leaf) : i < k :=
  Classical.byContradiction fun hk => hi (h.1 i (by omega))

theorem revRel_descend {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') {i : Nat} (hi : i < k)
    (a : Nat) : RevRel k (descend ts i a) (descend ts' (k - 1 - i) a) := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · rw [tr_descend_ne (by omega)]; exact h.1 l hl
  · rw [tr_descend_ne (by omega)]; exact h.2.1 l hl
  · rw [tr_descend, tr_descend]
    by_cases e : l = k - 1 - i
    · have e' : k - 1 - l = i := by omega
      subst e
      have : k - 1 - (k - 1 - i) = i := by omega
      rw [this, h.2.2 _ (by omega), this]
      simp
    · have e' : ¬ k - 1 - l = i := by omega
      simp only [e, e', ite_false]
      exact h.2.2 l hl

theorem revRel_reverse (ts : List PT) : RevRel ts.length ts ts.reverse := by
  refine ⟨fun l hl => tr_of_ge hl, fun l hl => tr_of_ge (by simpa using hl), fun l hl => ?_⟩
  simp only [tr, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse hl]

theorem sfl_rev {k : Nat} {ts ts' : List PT} (h : RevRel k ts ts') (hsf : SFL ts) : SFL ts' := by
  intro l
  by_cases hl : l < k
  · rw [h.2.2 l hl]; exact hsf _
  · rw [h.2.1 l (by omega)]; exact .leaf

theorem isSh_rev {ts : List PT} {R : Sh} (hR : IsSh ts R) :
    ∀ {k ts'}, RevRel k ts ts' → IsSh ts' (revSh k R) := by
  induction hR with
  | @leaf ts hl =>
    intro k ts' h
    refine .leaf fun l => ?_
    by_cases hlk : l < k
    · rw [h.2.2 l hlk]; exact hl _
    · exact h.2.1 l (by omega)
  | @node ts i ds cs hi hlen _ ih =>
    intro k ts' h
    have hik := revRel_lt h (by rw [hi]; intro e; cases e)
    rw [revSh_node]
    refine .node (ds := ds) ?_ (by rw [List.length_map]; exact hlen) ?_
    · rw [h.2.2 _ (by omega)]
      have : k - 1 - (k - 1 - i) = i := by omega
      rw [this]; exact hi
    · intro a c' hc'
      obtain ⟨c, hc, rfl⟩ := getElem?_map_eq hc'
      exact ih a c hc (revRel_descend h hik a)

theorem revSh_revSh {ts : List PT} {R : Sh} (hR : IsSh ts R) :
    ∀ {k}, (∀ l, k ≤ l → tr ts l = .leaf) → revSh k (revSh k R) = R := by
  induction hR with
  | leaf => intro k _; rfl
  | @node ts i ds cs hi _ _ ih =>
    intro k h
    have hik : i < k := Classical.byContradiction fun hk => by
      rw [h i (by omega)] at hi; cases hi
    rw [revSh_node, revSh_node, List.map_map]
    have : k - 1 - (k - 1 - i) = i := by omega
    rw [this]
    congr 1
    apply List.ext_getElem?
    intro a
    rw [List.getElem?_map]
    cases hc : cs[a]? with
    | none => rfl
    | some c =>
      show some (revSh k (revSh k c)) = some c
      rw [ih a c hc (fun l hl => by rw [tr_descend_ne (by omega)]; exact h l hl)]

/-- Reversal turns ascending exchanges into ascending exchanges in the opposite
direction. -/
theorem rev_step {R R' : Sh} (hs : Step R R') : ∀ k ts ts', RevRel k ts ts' → SFL ts →
    IsSh ts R → IsSh ts R' → Step (revSh k R') (revSh k R) := by
  induction hs with
  | root i j m n G hij hm =>
    intro k ts ts' h hsf hR _
    obtain ⟨di, dj, _, _, hj, hn⟩ := isSh_lower hR hm (Nat.ne_of_lt hij)
    have hjk := revRel_lt h (by rw [hj]; intro e; cases e)
    have hn0 : 0 < n := by
      have := hsf j
      rw [hj] at this
      cases this with
      | node hne _ =>
        cases dj with
        | nil => exact absurd rfl hne
        | cons _ _ => simp at hn; omega
    have e1 : revSh k (upperSh i j m n G) =
        lowerSh (k - 1 - j) (k - 1 - i) n m (fun b a => revSh k (G a b)) := by
      simp only [upperSh, lowerSh, revSh_node, List.map_map, Function.comp_def]
    have e2 : revSh k (lowerSh i j m n G) =
        upperSh (k - 1 - j) (k - 1 - i) n m (fun b a => revSh k (G a b)) := by
      simp only [upperSh, lowerSh, revSh_node, List.map_map, Function.comp_def]
    rw [e1, e2]
    exact .root _ _ _ _ _ (by omega) hn0
  | cong i b cs c c' hc _ ih =>
    intro k ts ts' h hsf hR hR'
    obtain ⟨di, hi, _, hch⟩ := hR.node_inv
    obtain ⟨_, _, _, hch'⟩ := hR'.node_inv
    have hik := revRel_lt h (by rw [hi]; intro e; cases e)
    have ih' := ih k _ _ (revRel_descend h hik b) (SFL_descend hsf i b) (hch b c hc)
      (hch' b c' (getElem?_set_of hc))
    have hcm : (cs.map (revSh k))[b]? = some (revSh k c) := by rw [List.getElem?_map, hc]; rfl
    have := Step.cong (k - 1 - i) b ((cs.map (revSh k)).set b (revSh k c')) (revSh k c')
      (revSh k c) (getElem?_set_of hcm) ih'
    rw [List.set_set, set_self_of hcm] at this
    rw [revSh_node, revSh_node, List.map_set]
    exact this

section reversal
variable {k : Nat} {ts ts' : List PT}

/-- The reversal map `Sh(S_1, …, S_k) → Sh(S_k, …, S_1)`. -/
def revOf (h : RevRel k ts ts') (a : ShOf ts) : ShOf ts' := ⟨revSh k a.1, isSh_rev a.2 h⟩

theorem revOf_revOf (h : RevRel k ts ts') (a : ShOf ts) :
    revOf (revRel_symm h) (revOf h a) = a :=
  Subtype.ext (revSh_revSh a.2 h.1)

theorem exLe_rev (h : RevRel k ts ts') (hsf : SFL ts) {a b : ShOf ts} (hab : exLe ts a b) :
    exLe ts' (revOf h b) (revOf h a) := by
  induction hab with
  | refl => exact .refl _
  | @tail b c _ hs ih =>
    have hst : Step (revOf h c).1 (revOf h b).1 := rev_step hs k ts ts' h hsf b.2 c.2
    exact Le.trans (.tail (.refl _) hst) ih

/-- Prop. korden (iv), general form: reversal is an order anti-isomorphism. -/
theorem exLe_rev_iff (h : RevRel k ts ts') (hsf : SFL ts) (a b : ShOf ts) :
    exLe ts a b ↔ exLe ts' (revOf h b) (revOf h a) := by
  constructor
  · exact exLe_rev h hsf
  · intro h'
    have := exLe_rev (revRel_symm h) (sfl_rev h hsf) h'
    rwa [revOf_revOf, revOf_revOf] at this

end reversal

section reverseMain
variable (ts : List PT)

/-- Prop. korden (iv): reversing the list of trees, `R ↦ revOf (revRel_reverse ts) R`,
is a bijection `Sh(S_1, …, S_k) → Sh(S_k, …, S_1)` (with inverse the reversal
back) that reverses the exchange order. -/
theorem reverse_antiIso (hsf : ∀ t ∈ ts, t.SF) :
    (∀ a : ShOf ts, revOf (revRel_symm (revRel_reverse ts)) (revOf (revRel_reverse ts) a) = a) ∧
    (∀ b : ShOf ts.reverse,
      revOf (revRel_reverse ts) (revOf (revRel_symm (revRel_reverse ts)) b) = b) ∧
    ∀ a b : ShOf ts, exLe ts a b ↔
      exLe ts.reverse (revOf (revRel_reverse ts) b) (revOf (revRel_reverse ts) a) :=
  ⟨revOf_revOf _, revOf_revOf (revRel_symm (revRel_reverse ts)),
    exLe_rev_iff _ (SFL_of_mem hsf)⟩

theorem sf_reverse (hsf : ∀ t ∈ ts, t.SF) : ∀ t ∈ ts.reverse, t.SF :=
  fun t ht => hsf t (List.mem_reverse.mp ht)

/-- The meet by reversal: the image under reversal of the join (lazy shuffle)
in `Sh(S_k, …, S_1)` of the images of `a` and `b`. -/
noncomputable def meetRev (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) : ShOf ts :=
  revOf (revRel_symm (revRel_reverse ts))
    ((system ts.reverse (SFL_of_mem (sf_reverse ts hsf))).greedy
      [revOf (revRel_reverse ts) a, revOf (revRel_reverse ts) b])

/-- Thm. kreticulo (iii), second description: `meetRev a b` is the meet of `a` and `b`. -/
theorem meetRev_isGLB (hsf : ∀ t ∈ ts, t.SF) (a b : ShOf ts) :
    exLe ts (meetRev ts hsf a b) a ∧ exLe ts (meetRev ts hsf a b) b ∧
    ∀ x, exLe ts x a → exLe ts x b → exLe ts x (meetRev ts hsf a b) := by
  have h := revRel_reverse ts
  have hs := SFL_of_mem hsf
  have hs' := SFL_of_mem (sf_reverse ts hsf)
  have hJ := (system ts.reverse hs').greedy_isLUB [revOf h a, revOf h b]
  have back : ∀ x y : ShOf ts.reverse, exLe ts.reverse x y →
      exLe ts (revOf (revRel_symm h) y) (revOf (revRel_symm h) x) :=
    fun x y hxy => exLe_rev (revRel_symm h) hs' hxy
  refine ⟨?_, ?_, ?_⟩
  · have := back _ _ (hJ.1 (revOf h a) (by simp))
    rwa [revOf_revOf] at this
  · have := back _ _ (hJ.1 (revOf h b) (by simp))
    rwa [revOf_revOf] at this
  · intro x hxa hxb
    have := back _ _ (hJ.2 (revOf h x) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact exLe_rev h hs hxa
      · exact exLe_rev h hs hxb))
    rwa [revOf_revOf] at this

/-- Prop. korden (iii), last sentence: `R_max` is the image of the minimum of
`Sh(S_k, …, S_1)` under reversal. -/
theorem rmax_eq_rev_rmin (hsf : ∀ t ∈ ts, t.SF) :
    rmax ts = revSh ts.length (rmin ts.reverse) := by
  have h := revRel_symm (revRel_reverse ts)
  let M : ShOf ts := revOf h ⟨rmin ts.reverse, rmin_isSh _⟩
  have hM : ∀ R : ShOf ts, exLe ts R M := by
    intro R
    have := exLe_rev h (SFL_of_mem (sf_reverse ts hsf))
      (rmin_le ts.reverse (sf_reverse ts hsf) (revOf (revRel_reverse ts) R))
    rwa [revOf_revOf] at this
  have := (system ts (SFL_of_mem hsf)).le_antisymm (le_rmax ts hsf M) (hM _)
  exact (congrArg Subtype.val this).symm

end reverseMain

/-! ### Consistent families of branch words (Prop. kfamilias) -/

/-- `x = (l, p)` is a separation letter of the branches `λ`, `μ` in `S_l`: the
paths `λ_l` and `μ_l` agree up to `p` and leave the vertex `p` by different inputs. -/
def IsSep (lam mu : Br) (x : Letter) : Prop :=
  ∃ a b r s, a ≠ b ∧ lam x.1 = x.2 ++ a :: r ∧ mu x.1 = x.2 ++ b :: s

/-- The condition of Prop. kfamilias (i): `w` and `w'` coincide up to the first
separation letter of `λ`, `μ` occurring in them, inclusive (the same in both). -/
def Agree (lam mu : Br) (w w' : List Letter) : Prop :=
  ∃ v x r r', w = v ++ x :: r ∧ w' = v ++ x :: r' ∧ IsSep lam mu x ∧ ∀ y ∈ v, ¬ IsSep lam mu y

/-- `w` is a shuffle of the chains `C_1(λ), …, C_k(λ)`: every letter of every
chain occurs exactly once, and the letters of each chain occur in their order
(from the root). -/
def ChainShuffle (lam : Br) (w : List Letter) : Prop :=
  w.Nodup ∧ (∀ u, u ∈ w ↔ InChain lam u) ∧
  ∀ l p q, q ≠ [] → InChain lam (l, p ++ q) → Before w (l, p) (l, p ++ q)

/-- A consistent family of branch words (Prop. kfamilias (ii)). -/
def Consistent (ts : List PT) (F : Br → List Letter) : Prop :=
  (∀ lam, IsBranch ts lam → ChainShuffle lam (F lam)) ∧
  ∀ lam mu, IsBranch ts lam → IsBranch ts mu → lam ≠ mu → Agree lam mu (F lam) (F mu)

theorem branch_eq_of_leaf {ts : List PT} (hl : ∀ l, tr ts l = .leaf) {lam : Br}
    (hb : IsBranch ts lam) : lam = fun _ => [] := by
  funext l
  have := hb l
  rw [hl] at this
  exact this.leaf_inv

theorem upd_ne_upd {lam mu : Br} {i a : Nat} {p q : List Nat} (hl : lam i = a :: p)
    (hm : mu i = a :: q) (hne : lam ≠ mu) : upd lam i p ≠ upd mu i q := by
  intro e
  apply hne
  funext l
  by_cases h : l = i
  · subst h
    have := congrFun e l
    rw [upd_same, upd_same] at this
    rw [hl, hm, this]
  · have := congrFun e l
    rwa [upd_ne _ _ h, upd_ne _ _ h] at this

/-- Separation letters and lifting through the root of the `i`-th tree. -/
theorem isSep_lift_iff {lam mu : Br} {i a : Nat} {p q : List Nat} (hl : lam i = a :: p)
    (hm : mu i = a :: q) (y : Letter) :
    IsSep lam mu (liftL i a y) ↔ IsSep (upd lam i p) (upd mu i q) y := by
  obtain ⟨l, yp⟩ := y
  by_cases h : l = i
  · subst h
    simp only [IsSep, liftL, ite_true, upd_same, hl, hm, List.cons_append, List.cons.injEq,
      true_and]
  · simp only [IsSep, liftL, h, ite_false, upd_ne _ _ h]

theorem not_isSep_root {lam mu : Br} {i a : Nat} {p q : List Nat} (hl : lam i = a :: p)
    (hm : mu i = a :: q) : ¬ IsSep lam mu (i, []) := by
  intro ⟨a', b', r, s, hab, h1, h2⟩
  simp only [List.nil_append] at h1 h2
  rw [hl] at h1; rw [hm] at h2
  simp only [List.cons.injEq] at h1 h2
  exact hab (h1.1.symm.trans h2.1)

/-- Prop. kfamilias (i). -/
theorem word_agree {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ lam mu, IsBranch ts lam → IsBranch ts mu → lam ≠ mu →
      Agree lam mu (word R lam) (word R mu) := by
  induction h with
  | @leaf ts hl =>
    intro lam mu hb hb' hne
    exact absurd ((branch_eq_of_leaf hl hb).trans (branch_eq_of_leaf hl hb').symm) hne
  | @node ts i ds cs hi hlen _ ih =>
    intro lam mu hb hb' hne
    obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hi
    obtain ⟨b, q, hq, hb2, hbq⟩ := branch_descend hb' hi
    have hca := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
    have hcb := List.getElem?_eq_getElem (hlen ▸ hb2 : b < cs.length)
    rw [word_node hp hca, word_node hq hcb]
    by_cases e : a = b
    · subst e
      obtain ⟨v, x, r, r', h1, h2, hx, hv⟩ := ih a _ hca _ _ hbp hbq (upd_ne_upd hp hq hne)
      refine ⟨(i, []) :: v.map (liftL i a), liftL i a x, r.map (liftL i a), r'.map (liftL i a),
        by rw [h1]; simp, by rw [h2]; simp, (isSep_lift_iff hp hq x).mpr hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact not_isSep_root hp hq
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
        rw [isSep_lift_iff hp hq]; exact hv y0 hy0
    · refine ⟨[], (i, []), _, _, rfl, rfl, ⟨a, b, p, q, e, hp, hq⟩, fun y hy => by cases hy⟩

theorem before_mem {w : List Letter} {x y : Letter} (h : Before w x y) : x ∈ w ∧ y ∈ w := by
  induction h with
  | head hy => exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
  | tail _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem not_before_head {w : List Letter} {x y : Letter} (hn : (y :: w).Nodup) :
    ¬ Before (y :: w) x y := by
  intro h
  have hy := (List.nodup_cons.mp hn).1
  cases h with
  | head h' => exact hy h'
  | tail h' => exact hy (before_mem h').2

theorem before_cons_ne {w : List Letter} {x y z : Letter} (h : Before (z :: w) x y) (hx : x ≠ z) :
    Before w x y := by
  cases h with
  | head => exact absurd rfl hx
  | tail h' => exact h'

theorem nodup_map_of_inj {f : Letter → Letter} (hf : ∀ x y, f x = f y → x = y) :
    ∀ w : List Letter, w.Nodup → (w.map f).Nodup := by
  intro w
  induction w with
  | nil => intro _; exact List.nodup_nil
  | cons x w ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact h1 (hf _ _ he ▸ hy)

theorem nodup_of_map {f : Letter → Letter} : ∀ w : List Letter, (w.map f).Nodup → w.Nodup := by
  intro w
  induction w with
  | nil => intro _; exact List.nodup_nil
  | cons x w ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => h1 (List.mem_map_of_mem hm), ih h2⟩

/-- `W_λ(R)` is a shuffle of the chains of `λ`. -/
theorem word_chainShuffle {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ lam, IsBranch ts lam → ChainShuffle lam (word R lam) := by
  have hmw := mem_word h
  induction h with
  | @leaf ts hl =>
    intro lam hb
    refine ⟨List.nodup_nil, fun u => hmw lam u hb, fun l p q _ hc => ?_⟩
    exact absurd (hl l) (inChain_ne_leaf hb hc)
  | @node ts i ds cs hi hlen hch ih =>
    intro lam hb
    refine ⟨?_, fun u => hmw lam u hb, ?_⟩
    · obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hi
      have hca := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
      rw [word_node hp hca]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inj (fun _ _ e => liftL_inj e) _
        (ih a _ hca (mem_word (hch a _ hca)) _ hbp).1⟩
      obtain ⟨y, _, he⟩ := List.mem_map.mp hm
      exact liftL_ne_root i a y he
    · intro l p0 q hq hc
      obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hi
      have hca := List.getElem?_eq_getElem (hlen ▸ ha : a < cs.length)
      have ihc := ih a _ hca (mem_word (hch a _ hca)) _ hbp
      rw [word_node hp hca]
      by_cases hl : l = i
      · subst hl
        cases p0 with
        | nil =>
          refine .head ?_
          have hm := (hmw lam _ hb).mpr hc
          rw [word_node hp hca] at hm
          rcases List.mem_cons.mp hm with e | hm
          · simp only [List.nil_append, Prod.mk.injEq, true_and] at e; exact absurd e hq
          · exact hm
        | cons b p1 =>
          obtain ⟨r, hr, he⟩ := hc
          simp only [hp, List.cons_append, List.append_assoc, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          have hc' : InChain (upd lam l p) (l, p1 ++ q) := ⟨r, hr, by
            simp only [upd_same, List.append_assoc]; exact he⟩
          have := before_map (liftL l a) _ _ _ (ihc.2.2 l p1 q hq hc')
          simp only [liftL, ite_true] at this
          exact .tail this
      · have hc' : InChain (upd lam i p) (l, p0 ++ q) := by
          obtain ⟨r, hr, he⟩ := hc
          exact ⟨r, hr, by simp only [upd_ne _ _ hl]; exact he⟩
        have := before_map (liftL i a) _ _ _ (ihc.2.2 l p0 q hq hc')
        rw [liftL_of_ne hl, liftL_of_ne hl] at this
        exact .tail this

/-- Prop. kfamilias (i), as a statement on the whole family: the words of a shuffle
form a consistent family. -/
theorem word_consistent {ts : List PT} {R : Sh} (h : IsSh ts R) :
    Consistent ts (word R) :=
  ⟨word_chainShuffle h, word_agree h⟩

/-- Undo `liftL i a`. -/
def unliftL (i : Nat) (u : Letter) : Letter := if u.1 = i then (u.1, u.2.tail) else u

theorem unliftL_liftL (i a : Nat) (u : Letter) : unliftL i (liftL i a u) = u := by
  obtain ⟨l, p⟩ := u
  by_cases h : l = i
  · subst h; simp [liftL, unliftL]
  · simp [liftL, unliftL, h]

theorem inChain_lift_iff {lam : Br} {i a : Nat} (u : Letter) :
    InChain (upd lam i (a :: lam i)) (liftL i a u) ↔ InChain lam u := by
  constructor
  · intro h
    have hne := liftL_ne_root i a u
    obtain ⟨u0, he, h0⟩ := inChain_unlift h (upd_same _ _ _) hne
    rw [liftL_inj he] at h0
    rwa [upd_upd, upd_eq_self rfl] at h0
  · intro h; exact inChain_lift h i a

/-- The lifted branch `λ ↦ λ[i ← a :: λ_i]`. -/
theorem upBr_inj {lam mu : Br} {i a : Nat}
    (h : upd lam i (a :: lam i) = upd mu i (a :: mu i)) : lam = mu := by
  funext l
  have := congrFun h l
  by_cases hl : l = i
  · subst hl; rw [upd_same, upd_same] at this; exact (List.cons.inj this).2
  · rwa [upd_ne _ _ hl, upd_ne _ _ hl] at this

/-- Prop. kfamilias (ii), existence: every consistent family of branch words is the
family of words of some shuffle. -/
theorem exists_of_consistent : ∀ f ts, PT.sizeL ts < f → SFL ts → ∀ F, Consistent ts F →
    ∃ R, IsSh ts R ∧ ∀ lam, IsBranch ts lam → word R lam = F lam := by
  intro f
  induction f with
  | zero => intro ts h; omega
  | succ f ih =>
    intro ts hf hsf F ⟨hcs, hag⟩
    obtain ⟨lam0, hlam0⟩ := exists_branch hsf
    by_cases hall : ∀ l, tr ts l = .leaf
    · refine ⟨.leaf, .leaf hall, fun lam hb => ?_⟩
      simp only [word]
      cases hw : F lam with
      | nil => rfl
      | cons u w =>
        have := ((hcs lam hb).2.1 u).mp (by rw [hw]; exact List.mem_cons_self ..)
        exact absurd (hall _) (inChain_ne_leaf hb this)
    · -- the first letter of every word is the root of some non-trivial tree
      obtain ⟨l0, hl0⟩ : ∃ l, tr ts l ≠ .leaf :=
        Classical.byContradiction fun h => hall fun l =>
          Classical.byContradiction fun h' => h ⟨l, h'⟩
      have hfirst : ∀ lam, IsBranch ts lam → ∃ i w, F lam = (i, []) :: w := by
        intro lam hb
        have hne : (l0, []) ∈ F lam := ((hcs lam hb).2.1 _).mpr (by
          cases hl : tr ts l0 with
          | leaf => exact absurd hl hl0
          | node ds => exact inChain_root (branch_ne_nil hb hl))
        cases hw : F lam with
        | nil => rw [hw] at hne; cases hne
        | cons u w =>
          obtain ⟨i, p⟩ := u
          cases p with
          | nil => exact ⟨i, w, rfl⟩
          | cons c p =>
            have hin : InChain lam (i, [] ++ c :: p) :=
              ((hcs lam hb).2.1 _).mp (by rw [hw]; exact List.mem_cons_self ..)
            have := (hcs lam hb).2.2 i [] (c :: p) (List.cons_ne_nil _ _) hin
            rw [hw] at this
            have hnd := (hcs lam hb).1
            rw [hw] at hnd
            exact absurd this (not_before_head hnd)
      have hsame : ∀ lam mu, IsBranch ts lam → IsBranch ts mu → (F lam).head? = (F mu).head? := by
        intro lam mu hb hb'
        by_cases e : lam = mu
        · rw [e]
        · obtain ⟨v, x, r, r', h1, h2, _, _⟩ := hag lam mu hb hb' e
          rw [h1, h2]; cases v <;> rfl
      obtain ⟨i, w0, hw0⟩ := hfirst lam0 hlam0
      have hhead : ∀ lam, IsBranch ts lam → ∃ w, F lam = (i, []) :: w := by
        intro lam hb
        obtain ⟨i', w, hw⟩ := hfirst lam hb
        have := hsame lam lam0 hb hlam0
        rw [hw, hw0] at this
        simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq, and_true] at this
        exact ⟨w, by rw [hw, this]⟩
      have hin0 : InChain lam0 (i, []) := ((hcs lam0 hlam0).2.1 _).mp (by
        rw [hw0]; exact List.mem_cons_self ..)
      have hi := inChain_ne_leaf hlam0 hin0
      cases hti : tr ts i with
      | leaf => exact absurd hti hi
      | node di =>
        -- the family above the input `a` of the root of `S_i`
        let Fa : Nat → Br → List Letter := fun a mu =>
          ((F (upd mu i (a :: mu i))).tail).map (unliftL i)
        have hlift : ∀ a lam p, IsBranch ts lam → lam i = a :: p →
            F lam = (i, []) :: (Fa a (upd lam i p)).map (liftL i a) := by
          intro a lam p hb hp
          obtain ⟨w, hw⟩ := hhead lam hb
          have hl : upd (upd lam i p) i (a :: upd lam i p i) = lam := upd_lift_back hp
          show F lam = (i, []) :: (((F (upd (upd lam i p) i (a :: upd lam i p i))).tail).map
            (unliftL i)).map (liftL i a)
          rw [hl, hw, List.tail_cons, List.map_map]
          congr 1
          have hnd := (hcs lam hb).1
          rw [hw] at hnd
          have key : ∀ u ∈ w, (liftL i a ∘ unliftL i) u = id u := by
            intro u hu
            have hne : u ≠ (i, []) := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hu)
            have hc := ((hcs lam hb).2.1 u).mp (by rw [hw]; exact List.mem_cons_of_mem _ hu)
            obtain ⟨u0, rfl, _⟩ := inChain_unlift hc hp hne
            simp only [Function.comp, unliftL_liftL, id]
          rw [List.map_congr_left key, List.map_id]
        have hm : ∀ a, a < di.length → ∃ Ra, IsSh (descend ts i a) Ra ∧
            ∀ mu, IsBranch (descend ts i a) mu → word Ra mu = Fa a mu := by
          intro a ha
          refine ih _ (by have := sizeL_descend (a := a) hti; omega) (SFL_descend hsf i a) (Fa a) ?_
          have hup : ∀ mu, IsBranch (descend ts i a) mu → IsBranch ts (upd mu i (a :: mu i)) :=
            fun mu hb => branch_ascend hb hti ha
          have hF : ∀ mu, IsBranch (descend ts i a) mu →
              F (upd mu i (a :: mu i)) = (i, []) :: (Fa a mu).map (liftL i a) := by
            intro mu hb
            have := hlift a _ (mu i) (hup mu hb) (upd_same _ _ _)
            rwa [upd_upd, upd_eq_self rfl] at this
          refine ⟨fun mu hb => ?_, fun mu nu hb hb' hne => ?_⟩
          · obtain ⟨hnd, hmem, hord⟩ := hcs _ (hup mu hb)
            rw [hF mu hb] at hnd hmem hord
            refine ⟨nodup_of_map _ (List.nodup_cons.mp hnd).2, fun u => ?_, fun l p q hq hc => ?_⟩
            · rw [← inChain_lift_iff (i := i) (a := a), ← hmem, List.mem_cons]
              constructor
              · intro h; exact .inr (List.mem_map_of_mem h)
              · rintro (h | h)
                · exact absurd h (liftL_ne_root i a u)
                · obtain ⟨u0, hu0, he⟩ := List.mem_map.mp h; rw [← liftL_inj he]; exact hu0
            · have hc' := (inChain_lift_iff (lam := mu) (i := i) (a := a) _).mpr hc
              have key : ∃ p', liftL i a (l, p) = (l, p') ∧ liftL i a (l, p ++ q) = (l, p' ++ q) := by
                by_cases hl : l = i
                · subst hl; exact ⟨a :: p, by simp [liftL], by simp [liftL]⟩
                · exact ⟨p, liftL_of_ne hl, liftL_of_ne hl⟩
              obtain ⟨p', e1, e2⟩ := key
              rw [e2] at hc'
              have hb1 := hord l p' q hq hc'
              rw [← e1, ← e2] at hb1
              have hb2 := before_cons_ne hb1 (liftL_ne_root i a _)
              obtain ⟨x0, y0, hx, hy, hb3⟩ := before_map_inv _ _ _ _ hb2
              rw [liftL_inj hx, liftL_inj hy]; exact hb3
          · have hne' : upd mu i (a :: mu i) ≠ upd nu i (a :: nu i) := fun e => hne (upBr_inj e)
            obtain ⟨v, x, r, r', h1, h2, hx, hv⟩ := hag _ _ (hup mu hb) (hup nu hb') hne'
            rw [hF mu hb] at h1; rw [hF nu hb'] at h2
            have hroot : ¬ IsSep (upd mu i (a :: mu i)) (upd nu i (a :: nu i)) (i, []) :=
              not_isSep_root (upd_same _ _ _) (upd_same _ _ _)
            have hsep : ∀ y, IsSep (upd mu i (a :: mu i)) (upd nu i (a :: nu i)) (liftL i a y) ↔
                IsSep mu nu y := by
              intro y
              have := isSep_lift_iff (upd_same mu i (a :: mu i)) (upd_same nu i (a :: nu i)) y
              rwa [upd_upd, upd_eq_self rfl, upd_upd, upd_eq_self rfl] at this
            cases v with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at h1
              exact absurd (h1.1 ▸ hx) hroot
            | cons y v =>
              simp only [List.cons_append, List.cons.injEq] at h1 h2
              obtain ⟨-, h1⟩ := h1
              obtain ⟨-, h2⟩ := h2
              have hxm : x ∈ (Fa a mu).map (liftL i a) := by rw [h1]; simp
              obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hxm
              refine ⟨v.map (unliftL i), x0, r.map (unliftL i), r'.map (unliftL i), ?_, ?_,
                (hsep x0).mp hx, ?_⟩
              · have := congrArg (List.map (unliftL i)) h1
                simpa [List.map_map, Function.comp_def, unliftL_liftL] using this
              · have := congrArg (List.map (unliftL i)) h2
                simpa [List.map_map, Function.comp_def, unliftL_liftL] using this
              · intro y0 hy0
                obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hy0
                have hym : y1 ∈ (Fa a mu).map (liftL i a) := by rw [h1]; simp [hy1]
                obtain ⟨y2, _, rfl⟩ := List.mem_map.mp hym
                rw [unliftL_liftL]
                intro hs
                exact hv _ (List.mem_cons_of_mem _ hy1) ((hsep y2).mpr hs)
        have hch : ∀ a, ∃ Ra, a < di.length → (IsSh (descend ts i a) Ra ∧
            ∀ mu, IsBranch (descend ts i a) mu → word Ra mu = Fa a mu) := by
          intro a
          by_cases ha : a < di.length
          · obtain ⟨Ra, h1, h2⟩ := hm a ha; exact ⟨Ra, fun _ => ⟨h1, h2⟩⟩
          · exact ⟨.leaf, fun h => absurd h ha⟩
        let Rf : Nat → Sh := fun a => Classical.choose (hch a)
        have hRf : ∀ a, a < di.length → (IsSh (descend ts i a) (Rf a) ∧
            ∀ mu, IsBranch (descend ts i a) mu → word (Rf a) mu = Fa a mu) :=
          fun a => Classical.choose_spec (hch a)
        refine ⟨.node i ((List.range di.length).map Rf), .node hti (by simp) ?_, ?_⟩
        · intro a c hc
          obtain ⟨ha, rfl⟩ := getElem?_range_map hc
          exact (hRf a ha).1
        · intro lam hb
          obtain ⟨a, p, hp, ha, hbp⟩ := branch_descend hb hti
          rw [word_node hp (getElem?_range_map_of _ ha), (hRf a ha).2 _ hbp, hlift a lam p hb hp]

theorem consistent_congr {ts : List PT} {F F' : Br → List Letter}
    (h : ∀ lam, IsBranch ts lam → F lam = F' lam) (hF : Consistent ts F) : Consistent ts F' := by
  refine ⟨fun lam hb => ?_, fun lam mu hb hb' hne => ?_⟩
  · rw [← h lam hb]; exact hF.1 lam hb
  · rw [← h lam hb, ← h mu hb']; exact hF.2 lam mu hb hb' hne

section families
variable (ts : List PT)

/-- Prop. kfamilias (i) + (ii): the families of branch words of the shuffles of `ts`
are exactly the consistent families. -/
theorem consistent_iff_word (hsf : ∀ t ∈ ts, t.SF) (F : Br → List Letter) :
    Consistent ts F ↔ ∃ R : ShOf ts, ∀ lam, IsBranch ts lam → word R.1 lam = F lam := by
  constructor
  · intro hF
    obtain ⟨R, hR, hw⟩ := exists_of_consistent _ ts (Nat.lt_succ_self _) (SFL_of_mem hsf) F hF
    exact ⟨⟨R, hR⟩, hw⟩
  · rintro ⟨R, hw⟩
    exact consistent_congr hw (word_consistent R.2)

/-- Prop. kfamilias (ii): a consistent family is the family of words of a unique shuffle. -/
theorem existsUnique_of_consistent (hsf : ∀ t ∈ ts, t.SF) (F : Br → List Letter)
    (hF : Consistent ts F) :
    ∃ R : ShOf ts, (∀ lam, IsBranch ts lam → word R.1 lam = F lam) ∧
      ∀ R' : ShOf ts, (∀ lam, IsBranch ts lam → word R'.1 lam = F lam) → R' = R := by
  obtain ⟨R, hR⟩ := (consistent_iff_word ts hsf F).mp hF
  exact ⟨R, hR, fun R' hR' =>
    word_injective ts hsf R' R fun lam hb => (hR' lam hb).trans (hR lam hb).symm⟩

end families

/-! ### Examples: `(L_1, L_1, C_2)` (Ex. kpolis: `R_min = abc`, `R_max = c(ba|ba)`) -/

example : rmin [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]] =
    .node 0 [.node 1 [.node 2 [.leaf, .leaf]]] := rfl

example : rmax [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]] =
    .node 2 [.node 1 [.node 0 [.leaf]], .node 1 [.node 0 [.leaf]]] := rfl

example : revSh 3 (rmin [.node [.leaf, .leaf], .node [.leaf], .node [.leaf]]) =
    rmax [.node [.leaf], .node [.leaf], .node [.leaf, .leaf]] := rfl

end KLattice
