import ShuffleBurnside

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Shuffles up to automorphisms: `|Fix(g)| = |J(P/⟨g⟩)|` and Burnside with quotients
(Lean 4 core, no Mathlib)

Completes the formalisation of Proposición `prop:burnside` of
`latex/extensiones/extensiones.tex` begun in `ShuffleBurnside.lean`. Standalone:
§1–§5 (up to `quotient_order`) are copied verbatim from `ShuffleBurnside.lean`
(namespace renamed; its computable `quotIdealCount` and the `native_decide`
table of §6 are omitted). New here: §4′ and the end of §5.

**Proved (no `sorry`, no `native_decide`; only `propext`, `Classical.choice`,
`Quot.sound`):**

* §4′ for a finite group acting on a finite relation `(P, ≤)` by automorphisms
  (`PosetAction`) and `g ∈ G`: the quotient `P/⟨g⟩` as in the paper (`orbit`,
  `quot`: the set of `⟨g⟩`-orbits; `quotLe`: `O ≤ O'` iff `p ≤ p'` for some
  `p ∈ O`, `p' ∈ O'`); the explicit bijection `Fix(g) ≅ J(P/⟨g⟩)`
  (`toQuot`: a fixed ideal ↦ the orbits it contains; `ofQuot`: a set of orbits ↦
  its union; `toQuot_mem`, `ofQuot_mem`, `ofQuot_toQuot`, `toQuot_ofQuot`,
  `fix_quot_bijection`); `fixCount_eq_quot : |Fix(g)| = |J(P/⟨g⟩)|`; and
  Burnside with quotients, `burnside_quot : |G| · #orbits = Σ_g |J(P/⟨g⟩)|`,
  `orbitCount_eq_div : #orbits = (Σ_g |J(P/⟨g⟩)|) / |G|`.
* §5 for trees, with the paper's `P = V(S)^op × V(T)` (`ple`):
  `fixCount_shuffles`, `burnside_shuffles_quot`, `prop_burnside :
  orbits S T = (Σ_{g ∈ G} |J(P/⟨g⟩)|) / (|Aut V(S)| · |Aut V(T)|)`.
  Lean's admissible sets are the ideals of `P^op` (`admissible_iff_ideal`);
  the passage to `P` uses `quotLe_flip` (`(P/⟨g⟩)^op = P^op/⟨g⟩`) and
  `length_ideals_flip` (`|J(R^op)| = |J(R)|`, by complements).

**Not formalised:** the dendroidal side (as in `ShuffleBurnside.lean`).
-/

set_option linter.unusedSectionVars false

section

/-! ## 4'. The quotient poset `P/⟨g⟩` and `|Fix g| = |J(P/⟨g⟩)|` (new in this file)

`P/⟨g⟩` is built as in the paper: its elements are the `⟨g⟩`-orbits of `P`, each
listed as the sublist `{y ∈ P : ∃ k, g^k x = y}` of `P` (`orbit`; `OrbRel` is an
equivalence on `P`, `orbRel_symm`, `orbRel_trans`), without repetitions
(`quot`), ordered by `O ≤ O' :⟺ ∃ p ∈ O, p' ∈ O', p ≤ p'` (`quotLe`); its
ideals are `ideals (X.quot g) (quotLe X.le)`. The bijection `Fix(g) ≅ J(P/⟨g⟩)`
is `toQuot` (a fixed ideal ↦ the orbits it contains) with inverse `ofQuot`
(a set of orbits ↦ their union). -/

section Complement
variable {β : Type} [BEq β] [LawfulBEq β]

/-- The complement `R ∖ A`, listed as a sublist of `R`. -/
def compl (R A : List β) : List β := R.filter fun x => !A.contains x

theorem mem_compl {R A : List β} {x : β} : x ∈ compl R A ↔ x ∈ R ∧ x ∉ A := by
  simp [compl]

/-- The complement of an ideal is an ideal of the opposite relation. -/
theorem compl_mem_ideals {R A : List β} {r : β → β → Bool} (hA : A ∈ ideals R r) :
    compl R A ∈ ideals R (fun a b => r b a) := by
  have hI := (mem_ideals.mp hA).2
  refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
  intro x hx y hy hle
  obtain ⟨hxR, hxA⟩ := mem_compl.mp hx
  exact mem_compl.mpr ⟨hy, fun hyA => hxA (hI y hyA x hxR hle)⟩

theorem compl_compl {R A : List β} (hR : R.Nodup) (hA : A.Sublist R) :
    compl R (compl R A) = A := by
  refine eq_of_mem_iff List.filter_sublist hA hR fun x => ?_
  rw [mem_compl, mem_compl]
  constructor
  · rintro ⟨hx, h⟩; exact Classical.byContradiction fun hn => h ⟨hx, hn⟩
  · intro hx; exact ⟨hA.subset hx, fun h => h.2 hx⟩

/-- `|J(R^op)| = |J(R)|`, via `A ↦ R ∖ A`. -/
theorem length_ideals_flip {R : List β} (hR : R.Nodup) (r : β → β → Bool) :
    (ideals R (fun a b => r b a)).length = (ideals R r).length := by
  apply Nat.le_antisymm
  · refine length_le_of_injOn (f := compl R) (nodup_ideals hR _)
      (fun A hA => compl_mem_ideals (r := fun a b => r b a) hA) fun A hA B hB e => ?_
    rw [← compl_compl hR (mem_ideals.mp hA).1, ← compl_compl hR (mem_ideals.mp hB).1, e]
  · refine length_le_of_injOn (f := compl R) (nodup_ideals hR _)
      (fun A hA => compl_mem_ideals hA) fun A hA B hB e => ?_
    rw [← compl_compl hR (mem_ideals.mp hA).1, ← compl_compl hR (mem_ideals.mp hB).1, e]

end Complement

/-- The order of a quotient: `O ≤ O'` iff some `p ∈ O` is `≤` some `p' ∈ O'`. -/
def quotLe {β : Type} (le : β → β → Bool) (O O' : List β) : Bool :=
  O.any fun p => O'.any fun p' => le p p'

theorem quotLe_iff {β : Type} {le : β → β → Bool} {O O' : List β} :
    quotLe le O O' = true ↔ ∃ p ∈ O, ∃ p' ∈ O', le p p' = true := by
  simp [quotLe]

/-- The quotient order of the opposite relation is the opposite of the quotient order. -/
theorem quotLe_flip {β : Type} (le : β → β → Bool) (O O' : List β) :
    quotLe (fun a b => le b a) O O' = quotLe le O' O := by
  apply Bool.eq_iff_iff.mpr
  rw [quotLe_iff, quotLe_iff]
  constructor <;> rintro ⟨p, hp, q, hq, h⟩ <;> exact ⟨q, hq, p, hp, h⟩

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

open Classical in
/-- The `⟨g⟩`-orbit of `x`: `{y ∈ P : ∃ k, g^k x = y}`, listed as a sublist of `P`. -/
noncomputable def orbit (g : G) (x : β) : List β := X.P.filter fun y => decide (X.OrbRel g x y)

/-- `P/⟨g⟩`: the set of `⟨g⟩`-orbits of `P`, without repetitions. -/
noncomputable def quot (g : G) : List (List β) := dedup (X.P.map (X.orbit g))

/-- `Fix(g)`: the ideals of `P` fixed by `g` (`fixCount` is its length). -/
def fixIdeals (g : G) : List (List β) := (ideals X.P X.le).filter fun A => X.actSet g A == A

/-- A fixed set ↦ the set of orbits it contains. -/
noncomputable def toQuot (g : G) (A : List β) : List (List β) :=
  (X.quot g).filter fun O => O.all fun x => A.contains x

/-- A set of orbits ↦ its union, listed as a sublist of `P`. -/
def ofQuot (Os : List (List β)) : List β := X.P.filter fun x => Os.any fun O => O.contains x

theorem mem_orbit {g : G} {x y : β} : y ∈ X.orbit g x ↔ y ∈ X.P ∧ X.OrbRel g x y := by
  simp [orbit]

theorem mem_quot {g : G} {O : List β} : O ∈ X.quot g ↔ ∃ x ∈ X.P, X.orbit g x = O := by
  rw [quot, mem_dedup, List.mem_map]

theorem nodup_quot (g : G) : (X.quot g).Nodup := nodup_dedup _

theorem mem_fixIdeals {g : G} {A : List β} :
    A ∈ X.fixIdeals g ↔ A ∈ ideals X.P X.le ∧ X.actSet g A = A := by
  simp [fixIdeals]

theorem mem_toQuot {g : G} {A O : List β} :
    O ∈ X.toQuot g A ↔ O ∈ X.quot g ∧ ∀ x ∈ O, x ∈ A := by
  simp [toQuot]

theorem mem_ofQuot {Os : List (List β)} {x : β} :
    x ∈ X.ofQuot Os ↔ x ∈ X.P ∧ ∃ O ∈ Os, x ∈ O := by
  simp [ofQuot]

variable {X} {g : G}

theorem self_mem_orbit {x : β} (hx : x ∈ X.P) : x ∈ X.orbit g x := X.mem_orbit.mpr ⟨hx, 0, rfl⟩

theorem orbit_mem_quot {x : β} (hx : x ∈ X.P) : X.orbit g x ∈ X.quot g :=
  X.mem_quot.mpr ⟨x, hx, rfl⟩

theorem quot_sub {O : List β} (hO : O ∈ X.quot g) : O ⊆ X.P := by
  obtain ⟨x, _, rfl⟩ := X.mem_quot.mp hO
  intro y hy; exact (X.mem_orbit.mp hy).1

theorem orbRel_trans {x y z : β} (h₁ : X.OrbRel g x y) (h₂ : X.OrbRel g y z) : X.OrbRel g x z := by
  obtain ⟨k, rfl⟩ := h₁; obtain ⟨l, rfl⟩ := h₂
  exact ⟨l + k, iter_add l k x⟩

variable (hg : g ∈ Γ.elems)
include hg

/-- On a finite set the forward orbit relation is symmetric (an equivalence). -/
theorem orbRel_symm {x y : β} (hx : x ∈ X.P) (h : X.OrbRel g x y) : X.OrbRel g y x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨m, hm⟩ := shift hg hx k 0
  exact ⟨m, hm⟩

theorem orbit_eq {x y : β} (hx : x ∈ X.P) (h : X.OrbRel g x y) : X.orbit g x = X.orbit g y := by
  apply List.filter_congr
  intro z _
  rw [decide_eq_decide]
  exact ⟨fun hz => orbRel_trans (orbRel_symm hg hx h) hz, fun hz => orbRel_trans h hz⟩

/-- Every orbit is the orbit of each of its points. -/
theorem eq_orbit_of_mem {O : List β} (hO : O ∈ X.quot g) {y : β} (hy : y ∈ O) :
    O = X.orbit g y := by
  obtain ⟨x, hx, rfl⟩ := X.mem_quot.mp hO
  exact orbit_eq hg hx (X.mem_orbit.mp hy).2

/-- A point is in the union of a set of orbits iff its orbit belongs to the set. -/
theorem mem_ofQuot_iff {Os : List (List β)} (hOs : Os ⊆ X.quot g) {x : β} (hx : x ∈ X.P) :
    x ∈ X.ofQuot Os ↔ X.orbit g x ∈ Os := by
  rw [X.mem_ofQuot]
  constructor
  · rintro ⟨_, O, hO, hxO⟩; rw [← eq_orbit_of_mem hg (hOs hO) hxO]; exact hO
  · intro h; exact ⟨hx, _, h, self_mem_orbit hx⟩

/-- `Fix(g)` = the sublists of `P` that are unions of orbits and down-closed for the
quotient order (`fixed_ideal_iff`). -/
theorem mem_fixIdeals_iff {A : List β} :
    A ∈ X.fixIdeals g ↔ A.Sublist X.P ∧ (∀ x ∈ X.P, ∀ y, X.OrbRel g x y → (x ∈ A ↔ y ∈ A)) ∧
      ∀ x ∈ X.P, ∀ y ∈ A, X.QLe g x y → x ∈ A := by
  rw [X.mem_fixIdeals, mem_ideals]
  constructor
  · rintro ⟨⟨hs, hI⟩, hf⟩; exact ⟨hs, (fixed_ideal_iff hg hs).mp ⟨hf, hI⟩⟩
  · rintro ⟨hs, h⟩
    obtain ⟨hf, hI⟩ := (fixed_ideal_iff hg hs).mpr h
    exact ⟨⟨hs, hI⟩, hf⟩

/-- `toQuot` maps `Fix(g)` into `J(P/⟨g⟩)`. -/
theorem toQuot_mem {A : List β} (hA : A ∈ X.fixIdeals g) :
    X.toQuot g A ∈ ideals (X.quot g) (quotLe X.le) := by
  obtain ⟨_, hsat, -⟩ := (mem_fixIdeals_iff hg).mp hA
  have hI := (mem_ideals.mp (X.mem_fixIdeals.mp hA).1).2
  refine mem_ideals.mpr ⟨List.filter_sublist, ?_⟩
  intro O' hO' O hO hle
  have hO'A := (X.mem_toQuot.mp hO').2
  obtain ⟨p, hp, p', hp', hpp⟩ := quotLe_iff.mp hle
  have hpP := quot_sub hO hp
  have hpA : p ∈ A := hI p' (hO'A p' hp') p hpP hpp
  refine X.mem_toQuot.mpr ⟨hO, fun q hq => ?_⟩
  rw [eq_orbit_of_mem hg hO hp] at hq
  exact (hsat p hpP q (X.mem_orbit.mp hq).2).mp hpA

/-- `ofQuot` maps `J(P/⟨g⟩)` into `Fix(g)`. -/
theorem ofQuot_mem {Os : List (List β)} (hOs : Os ∈ ideals (X.quot g) (quotLe X.le)) :
    X.ofQuot Os ∈ X.fixIdeals g := by
  obtain ⟨hs, hI⟩ := mem_ideals.mp hOs
  have hsub := hs.subset
  refine (mem_fixIdeals_iff hg).mpr ⟨List.filter_sublist, ?_, ?_⟩
  · intro x hx y hxy
    have hy : y ∈ X.P := by obtain ⟨k, rfl⟩ := hxy; exact iter_mem hg k hx
    rw [mem_ofQuot_iff hg hsub hx, mem_ofQuot_iff hg hsub hy, orbit_eq hg hx hxy]
  · intro x hx y hy hq
    have hyP := (X.mem_ofQuot.mp hy).1
    rw [mem_ofQuot_iff hg hsub hyP] at hy
    rw [mem_ofQuot_iff hg hsub hx]
    obtain ⟨k, l, hkl⟩ := hq
    refine hI _ hy _ (orbit_mem_quot hx) (quotLe_iff.mpr ⟨_, ?_, _, ?_, hkl⟩)
    · exact X.mem_orbit.mpr ⟨iter_mem hg k hx, k, rfl⟩
    · exact X.mem_orbit.mpr ⟨iter_mem hg l hyP, l, rfl⟩

/-- `ofQuot ∘ toQuot = id` on `Fix(g)`: a fixed ideal is the union of the orbits it
contains. -/
theorem ofQuot_toQuot {A : List β} (hA : A ∈ X.fixIdeals g) : X.ofQuot (X.toQuot g A) = A := by
  obtain ⟨hs, hsat, -⟩ := (mem_fixIdeals_iff hg).mp hA
  have hsub : X.toQuot g A ⊆ X.quot g := fun O hO => (X.mem_toQuot.mp hO).1
  refine eq_of_mem_iff List.filter_sublist hs X.nodup fun x => ?_
  constructor
  · intro hx
    have hxP := (X.mem_ofQuot.mp hx).1
    rw [mem_ofQuot_iff hg hsub hxP] at hx
    exact (X.mem_toQuot.mp hx).2 x (self_mem_orbit hxP)
  · intro hx
    have hxP := hs.subset hx
    rw [mem_ofQuot_iff hg hsub hxP]
    exact X.mem_toQuot.mpr
      ⟨orbit_mem_quot hxP, fun y hy => (hsat x hxP y (X.mem_orbit.mp hy).2).mp hx⟩

/-- `toQuot ∘ ofQuot = id` on `J(P/⟨g⟩)`: the orbits contained in a union of orbits
are those of the union. -/
theorem toQuot_ofQuot {Os : List (List β)} (hOs : Os ∈ ideals (X.quot g) (quotLe X.le)) :
    X.toQuot g (X.ofQuot Os) = Os := by
  have hs := (mem_ideals.mp hOs).1
  refine eq_of_mem_iff List.filter_sublist hs (X.nodup_quot g) fun O => ?_
  rw [X.mem_toQuot]
  constructor
  · rintro ⟨hO, h⟩
    obtain ⟨x, hx, rfl⟩ := X.mem_quot.mp hO
    exact (mem_ofQuot_iff hg hs.subset hx).mp (h x (self_mem_orbit hx))
  · intro hO
    exact ⟨hs.subset hO, fun y hy => X.mem_ofQuot.mpr ⟨quot_sub (hs.subset hO) hy, O, hO, hy⟩⟩

/-- **`Fix(g) ≅ J(P/⟨g⟩)`**, the explicit bijection: `toQuot` and `ofQuot` map each
set into the other and are mutually inverse. -/
theorem fix_quot_bijection :
    (∀ A ∈ X.fixIdeals g, X.toQuot g A ∈ ideals (X.quot g) (quotLe X.le)) ∧
    (∀ Os ∈ ideals (X.quot g) (quotLe X.le), X.ofQuot Os ∈ X.fixIdeals g) ∧
    (∀ A ∈ X.fixIdeals g, X.ofQuot (X.toQuot g A) = A) ∧
    (∀ Os ∈ ideals (X.quot g) (quotLe X.le), X.toQuot g (X.ofQuot Os) = Os) :=
  ⟨fun _ h => toQuot_mem hg h, fun _ h => ofQuot_mem hg h,
   fun _ h => ofQuot_toQuot hg h, fun _ h => toQuot_ofQuot hg h⟩

/-- **`|Fix(g)| = |J(P/⟨g⟩)|`** for every `g ∈ G`. -/
theorem fixCount_eq_quot :
    fixCount X.actSet g (ideals X.P X.le) = (ideals (X.quot g) (quotLe X.le)).length := by
  show (X.fixIdeals g).length = _
  have hn : (X.fixIdeals g).Nodup := (nodup_ideals X.nodup X.le).filter _
  have hn' := nodup_ideals (X.nodup_quot g) (quotLe X.le)
  apply Nat.le_antisymm
  · refine length_le_of_injOn hn (fun A hA => toQuot_mem hg hA) fun A hA B hB e => ?_
    rw [← ofQuot_toQuot hg hA, ← ofQuot_toQuot hg hB, e]
  · refine length_le_of_injOn hn' (fun Os h => ofQuot_mem hg h) fun A hA B hB e => ?_
    rw [← toQuot_ofQuot hg hA, ← toQuot_ofQuot hg hB, e]

end PosetAction

namespace PosetAction
variable {G β : Type} [BEq β] [LawfulBEq β] {Γ : FinGroup G} (X : PosetAction Γ β)

/-- **Burnside with quotients**: `|G| · #(orbits on J(P)) = Σ_g |J(P/⟨g⟩)|`. -/
theorem burnside_quot :
    Γ.elems.length * orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum := by
  rw [X.burnside_ideals]; exact sum_map_congr fun _ hg => fixCount_eq_quot hg

/-- **Burnside with quotients**, division form:
`#(orbits on J(P)) = (1/|G|) Σ_g |J(P/⟨g⟩)|`. -/
theorem orbitCount_eq_div :
    orbitCount Γ.elems X.actSet (ideals X.P X.le) =
      (Γ.elems.map fun g => (ideals (X.quot g) (quotLe X.le)).length).sum / Γ.elems.length := by
  rw [← X.burnside_quot]
  exact (Nat.mul_div_cancel_left _ (List.length_pos_of_mem Γ.one_mem)).symm

end PosetAction

namespace Tree

/-! ### `prop:burnside` with the paper's quotients (new in this file)

The paper's poset is `P = V(S)^op × V(T)` (`ple`), the opposite of the order
`cle` whose ideals are the admissible sets. The orbits of `⟨g⟩` do not depend on
the order, the quotient order of `P` is the opposite of that of `cle`
(`quotLe_flip`), and `|J(R^op)| = |J(R)|` (`length_ideals_flip`). -/

/-- The order of the paper's `P = V(S)^op × V(T)`. -/
def ple (p q : Vertex × Vertex) : Bool := cle q p

theorem quotLe_ple : quotLe ple = fun O O' => quotLe cle O' O :=
  funext fun O => funext fun O' => quotLe_flip cle O O'

/-- **`|Fix(g)| = |J(P/⟨g⟩)|`** for shuffles: the number of admissible sets fixed by
`g ∈ G` is the number of ideals of the paper's quotient `P/⟨g⟩`. -/
theorem fixCount_shuffles {S T : Tree} {g : List Vertex × List Vertex}
    (hg : g ∈ (shGroup S T).elems) :
    fixCount (shAction S T).actSet g (ideals (cells S T) cle) =
      (ideals ((shAction S T).quot g) (quotLe ple)).length := by
  refine (PosetAction.fixCount_eq_quot (X := shAction S T) hg).trans ?_
  rw [quotLe_ple, length_ideals_flip ((shAction S T).nodup_quot g)]
  rfl

/-- **Proposition `prop:burnside`**, counting form with quotients:
`|G| · #(orbits of shuffles) = Σ_{g ∈ G} |J(P/⟨g⟩)|`. -/
theorem burnside_shuffles_quot (S T : Tree) :
    (shGroup S T).elems.length * orbits S T =
      ((shGroup S T).elems.map fun g => (ideals ((shAction S T).quot g) (quotLe ple)).length).sum := by
  refine ((shAction S T).burnside_ideals).trans ?_
  exact sum_map_congr fun _ hg => fixCount_shuffles hg

/-- **Proposition `prop:burnside`**: `#(orbits of shuffles) = (1/|G|) Σ_{g ∈ G} |J(P/⟨g⟩)|`,
with `|G| = |Aut V(S)| · |Aut V(T)|`. -/
theorem prop_burnside (S T : Tree) :
    orbits S T =
      ((shGroup S T).elems.map fun g => (ideals ((shAction S T).quot g) (quotLe ple)).length).sum /
        ((autV S).elems.length * (autV T).elems.length) := by
  rw [← FinGroup.length_prod, ← burnside_shuffles_quot]
  exact (Nat.mul_div_cancel_left _ (List.length_pos_of_mem (shGroup S T).one_mem)).symm

end Tree

end
