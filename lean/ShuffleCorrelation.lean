/-!
# Positive correlation of rows and columns in `V(S) × V(T)^op` (Lean 4 core, no Mathlib)

Self-contained (no imports). The block before the heading "New material" is
**copied literally** from `ShuffleChains2.lean` (trees, `sumList`, vertices as
root paths, `C`, `L`, `St`, cells, `length_filter_mono`, `length_filter_lt`,
`prodList`, `size`, `le_sumList_of_mem`, `size_lt_of_mem`, the `withIdx`
lemmas, `nodup_map_of_inj`, `sumList_map_add`, `sumList_map_zero`,
`withIdx_nodup`, `vertices_nodup`, `fact`, `isMinB`, `del`, `length_del_lt`,
`ext`, `Qr`, `pre`, `prodList'`, `hooks`, `hookProd`), in a namespace of its own.

`ext Qr (cells S T)` is the paper's `e(S,T)` (`linExtCount_eq_ext` in
`ShuffleChains2.lean`), and `hookProd S = ∏_v h_v`.

New material: the additive "lifting" injection behind the positive correlation
theorem of `latex/extensiones/borradores/correlation.tex`. For a finite poset
`(V, le)` (for a tree: `V = vertices S`, `le = pre`) and `g : α → β → Nat`,
`lift V le g v q = ∑_{a ∈ V, a ≤ v} g a q`.

* `lift_row_mono`, `lift_row_strict`: `lift` is (strictly) monotone in `v`;
* `lift_col_mono`, `lift_col_strict`: if every `g a` is monotone in `q`, so is `lift`;
* **`lift_mono`**: monotone families `g a` give an order-preserving map on the product;
* **`lift_weight`**: `∑_v lift g v q = ∑_a |{v ∈ V : a ≤ v}| · g a q`;
* **`lift_inj`**: `g ↦ lift g` is injective (Möbius inversion);
* `lift_weight_tree`, `lift_inj_tree`, `hookProd_eq`: the tree instances, where
  the up-set sizes are the hook lengths `h_a`;
* examples (`native_decide`): `(n_S n_T)! ≤ e(S,T) · (∏ h_v)^{n_T} (∏ h_w)^{n_S}`
  for a few pairs.
-/

namespace ShuffleCorrelation

inductive Tree where
  | node : List Tree → Tree

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs


theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

abbrev Vertex := List Nat

/-- Prefix every path of the `k`-th list with `i + k`. -/
def withIdx : Nat → List (List Vertex) → List Vertex
  | _, [] => []
  | i, V :: Vs => V.map (i :: ·) ++ withIdx (i + 1) Vs

/-- The vertices of a tree, as paths of child indices from the root. -/
def vertices : Tree → List Vertex
  | node cs => [] :: withIdx 0 (cs.map vertices)


def C : Tree := node []

/-- The linear tree with `n+1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

/-- The star: a root with `m` vertices above it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

abbrev Cell := Vertex × Vertex

def pairs : List Vertex → List Vertex → List Cell
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => (s, t)) ++ pairs ss ts

theorem mem_pairs {ss ts : List Vertex} {p : Cell} :
    p ∈ pairs ss ts ↔ p.1 ∈ ss ∧ p.2 ∈ ts := by
  induction ss with
  | nil => simp [pairs]
  | cons s ss ih =>
    simp only [pairs, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, ht⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨p.2, h2, by rw [← h1]⟩
      · exact Or.inr ⟨h1, h2⟩

/-- All cells `V(S) × V(T)`: the top element of the lattice. -/
def cells (S T : Tree) : List Cell := pairs (vertices S) (vertices T)

theorem mem_cells {S T : Tree} {p : Cell} :
    p ∈ cells S T ↔ p.1 ∈ vertices S ∧ p.2 ∈ vertices T := mem_pairs



theorem length_filter_mono {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (xs.filter f).length ≤ (xs.filter g).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := length_filter_mono f g h xs
    by_cases hf : f x = true
    · have hg := h x hf
      simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
    · by_cases hg : g x = true
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem length_filter_lt {α : Type} (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    ∀ xs : List α, (∃ x ∈ xs, g x = true ∧ f x = false) →
      (xs.filter f).length < (xs.filter g).length
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: xs, ⟨y, hy, hgy, hfy⟩ => by
    rcases List.mem_cons.mp hy with hyx | hy
    · rw [hyx] at hgy hfy
      have hf : ¬ f x = true := by simp [hfy]
      simp only [List.filter_cons, hf, hgy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := length_filter_mono f g h xs; omega
    · have ih := length_filter_lt f g h xs ⟨y, hy, hgy, hfy⟩
      by_cases hf : f x = true
      · have hg := h x hf
        simp only [List.filter_cons, hf, hg, ↓reduceIte, List.length_cons]; omega
      · by_cases hg : g x = true
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

def size : Tree → Nat
  | node cs => 1 + sumList (cs.map size)

theorem le_sumList_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ sumList l
  | _ :: _, List.Mem.head _ => by simp [sumList]
  | _ :: _, List.Mem.tail _ h => by
    have := le_sumList_of_mem h
    simp [sumList]; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [size]; omega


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

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  rw [List.nodup_iff_pairwise_ne] at h
  exact h.imp fun hab he => hab (hf _ _ he)

theorem sumList_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, sumList_map_add f g l]; omega

theorem sumList_map_zero {α : Type} (f : α → Nat) (h : ∀ x, f x = 0) :
    ∀ l : List α, sumList (l.map f) = 0
  | [] => rfl
  | x :: l => by simp only [List.map_cons, sumList, h x, sumList_map_zero f h l]


theorem withIdx_nodup : ∀ (i : Nat) (Vs : List (List Vertex)), (∀ V ∈ Vs, V.Nodup) →
    (withIdx i Vs).Nodup
  | _, [], _ => List.nodup_nil
  | i, V :: Vs, h => by
    rw [withIdx, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (h V List.mem_cons_self),
      withIdx_nodup (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW)), ?_⟩
    intro a ha b hb hab
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hb
    cases hab; omega

/-- Vertices are listed without repetition. -/
theorem vertices_nodup : ∀ T : Tree, (vertices T).Nodup
  | node cs => by
    rw [vertices, List.nodup_cons]
    refine ⟨fun h => ne_nil_of_mem_withIdx h rfl, withIdx_nodup 0 _ ?_⟩
    intro V hV
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    exact vertices_nodup c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc



def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

section Abstract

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

def Qr (c d : Cell) : Bool := decide (c.1 <+: d.1) && decide (d.2 <+: c.2)

/-- The prefix order on vertices (`v ≤ v'` in `V(S)`: `v` is an ancestor of `v'`). -/
def pre (a b : Vertex) : Bool := decide (a <+: b)

def prodList' : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList' xs

/-- `∏_{u ∈ U} |{v ∈ V : u ≤ v}|`: the hook lengths of `U` computed inside `V`. -/
def hooks (U V : List Vertex) : Nat := prodList' (U.map fun u => (V.filter (pre u)).length)

/-- `∏_{v ∈ V(S)} h_v` with `h_v = |{v' ∈ V(S) : v' ≥ v}|`. -/
def hookProd (S : Tree) : Nat := hooks (vertices S) (vertices S)

/-! ## New material: the lifting injection -/

section Lift

variable {α β : Type}

/-- `lift V le g v q = ∑_{a ∈ V, a ≤ v} g a q`. -/
def lift (V : List α) (le : α → α → Bool) (g : α → β → Nat) (v : α) (q : β) : Nat :=
  sumList ((V.filter fun a => le a v).map fun a => g a q)

theorem sumList_map_le {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    sumList (l.map f) ≤ sumList (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sumList_map_le (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, sumList]; omega

theorem sumList_map_lt {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (∃ x ∈ l, f x < g x) → sumList (l.map f) < sumList (l.map g)
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: l, h, ⟨y, hy, hlt⟩ => by
    have h1 := h x List.mem_cons_self
    have h2 := sumList_map_le (l := l) (f := f) (g := g)
      (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, sumList]
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := sumList_map_lt (l := l) (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hlt⟩
      omega

/-- Splitting a filtered sum along a finer predicate. -/
theorem sumList_filter_split (p p' : α → Bool) (f : α → Nat)
    (hpp : ∀ x, p x = true → p' x = true) : ∀ l : List α,
    sumList ((l.filter p').map f) =
      sumList ((l.filter p).map f) + sumList ((l.filter fun x => p' x && !p x).map f)
  | [] => rfl
  | x :: l => by
    have ih := sumList_filter_split p p' f hpp l
    by_cases hp : p x = true
    · have hp' := hpp x hp
      simp only [List.filter_cons, hp, hp', ↓reduceIte, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, List.map_cons, sumList]
      omega
    · have hpf : p x = false := by simpa using hp
      by_cases hp' : p' x = true
      · simp only [List.filter_cons, hpf, hp', Bool.not_false, Bool.and_true, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, sumList]
        omega
      · have hpf' : p' x = false := by simpa using hp'
        simp only [List.filter_cons, hpf, hpf', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Monotonicity along `V`: `a ≤ v ≤ v'` is a transitive condition. -/
theorem lift_row_mono {V : List α} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (g : α → β → Nat) {v v' : α} (hvv : le v v' = true) (q : β) :
    lift V le g v q ≤ lift V le g v' q := by
  unfold lift
  rw [sumList_filter_split (fun a => le a v) (fun a => le a v') (fun a => g a q)
    (fun a ha => htrans a v v' ha hvv) V]
  omega

/-- Strict monotonicity along `V` when the new summand `g v' q` is positive. -/
theorem lift_row_strict {V : List α} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (g : α → β → Nat) {v v' : α} (hvv : le v v' = true) (hnot : le v' v = false)
    (hv' : v' ∈ V) (hrefl : le v' v' = true) {q : β} (hpos : 0 < g v' q) :
    lift V le g v q < lift V le g v' q := by
  unfold lift
  rw [sumList_filter_split (fun a => le a v) (fun a => le a v') (fun a => g a q)
    (fun a ha => htrans a v v' ha hvv) V]
  have hm : g v' q ∈ (V.filter fun x => le x v' && !le x v).map fun a => g a q :=
    List.mem_map.mpr ⟨v', List.mem_filter.mpr ⟨hv', by simp [hrefl, hnot]⟩, rfl⟩
  have := le_sumList_of_mem hm
  omega

/-- Monotonicity along the second factor. -/
theorem lift_col_mono {V : List α} {le : α → α → Bool} {g : α → β → Nat} {q q' : β}
    (h : ∀ a ∈ V, g a q ≤ g a q') (v : α) : lift V le g v q ≤ lift V le g v q' :=
  sumList_map_le (fun a ha => h a (List.mem_filter.mp ha).1)

/-- Strict monotonicity along the second factor. -/
theorem lift_col_strict {V : List α} {le : α → α → Bool} {g : α → β → Nat} {q q' : β}
    (h : ∀ a ∈ V, g a q ≤ g a q') {v : α} (hv : v ∈ V) (hrefl : le v v = true)
    (hlt : g v q < g v q') : lift V le g v q < lift V le g v q' :=
  sumList_map_lt (fun a ha => h a (List.mem_filter.mp ha).1)
    ⟨v, List.mem_filter.mpr ⟨hv, hrefl⟩, hlt⟩

/-- **The lifting is order-preserving on the product** `V × W`, as soon as every
`g a` is order-preserving on `W`. -/
theorem lift_mono {V : List α} {W : List β} {le : α → α → Bool} {leQ : β → β → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) {g : α → β → Nat}
    (hg : ∀ a ∈ V, ∀ q ∈ W, ∀ q' ∈ W, leQ q q' = true → g a q ≤ g a q')
    {v v' : α} {q q' : β} (hq : q ∈ W) (hq' : q' ∈ W)
    (hvv : le v v' = true) (hqq : leQ q q' = true) :
    lift V le g v q ≤ lift V le g v' q' :=
  Nat.le_trans (lift_row_mono htrans g hvv q)
    (lift_col_mono (fun a ha => hg a ha q hq q' hq' hqq) v')

theorem sumList_count (p : α → Bool) (c : Nat) : ∀ l : List α,
    sumList (l.map fun v => if p v = true then c else 0) = (l.filter p).length * c
  | [] => by simp [sumList]
  | x :: l => by
    have ih := sumList_count p c l
    by_cases hx : p x = true
    · simp only [List.map_cons, sumList, hx, ↓reduceIte, List.filter_cons, List.length_cons,
        ih, Nat.succ_mul]
      omega
    · have hxf : p x = false := by simpa using hx
      simp only [List.map_cons, sumList, hxf, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        ih, Nat.zero_add]

/-- Double counting: `∑_{v ∈ V} ∑_{a ∈ W, r a v} g a = ∑_{a ∈ W} |{v ∈ V : r a v}| g a`. -/
theorem sumList_swap (r : α → α → Bool) (g : α → Nat) (V : List α) : ∀ W : List α,
    sumList (V.map fun v => sumList ((W.filter fun a => r a v).map g)) =
      sumList (W.map fun a => (V.filter (r a)).length * g a)
  | [] => by
    simp only [List.filter_nil, List.map_nil]
    exact sumList_map_zero _ (fun _ => rfl) V
  | a :: W => by
    have ih := sumList_swap r g V W
    have h1 : ∀ v, sumList (((a :: W).filter fun b => r b v).map g) =
        (if r a v = true then g a else 0) + sumList ((W.filter fun b => r b v).map g) := by
      intro v
      by_cases h : r a v = true
      · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, sumList]
      · have hf : r a v = false := by simpa using h
        simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [List.map_congr_left (fun v _ => h1 v), sumList_map_add, sumList_count, ih]
    simp only [List.map_cons, sumList]

/-- **Weight identity**: `∑_v lift g v q = ∑_a |{v ∈ V : a ≤ v}| · g a q`. -/
theorem lift_weight (V : List α) (le : α → α → Bool) (g : α → β → Nat) (q : β) :
    sumList (V.map fun v => lift V le g v q) =
      sumList (V.map fun a => (V.filter (le a)).length * g a q) :=
  sumList_swap le (fun a => g a q) V V

/-- Isolating one summand of a filtered sum over a list without repetitions. -/
theorem sumList_filter_remove [DecidableEq α] (p : α → Bool) (f : α → Nat) {v : α}
    (hp : p v = true) : ∀ {l : List α}, l.Nodup → v ∈ l →
    sumList ((l.filter p).map f) =
      f v + sumList ((l.filter fun a => p a && decide (a ≠ v)).map f)
  | [], _, hv => absurd hv List.not_mem_nil
  | x :: xs, hnd, hv => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hxv : x = v
    · subst hxv
      have hc : (xs.filter fun a => p a && decide (a ≠ x)) = xs.filter p := by
        apply List.filter_congr
        intro a ha
        have : a ≠ x := fun e => hx (e ▸ ha)
        simp [this]
      simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, sumList, ne_eq,
        not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, hc]
    · have hv' : v ∈ xs := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm hxv
        · exact h
      have ih := sumList_filter_remove p f hp hxs hv'
      by_cases hpx : p x = true
      · simp only [List.filter_cons, hpx, ↓reduceIte, ne_eq, hxv, not_false_eq_true,
          decide_true, Bool.and_self, List.map_cons, sumList, ih]
        omega
      · have hpf : p x = false := by simpa using hpx
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ih

/-- **Injectivity** (Möbius inversion): on a finite poset, `g` is determined by
`lift g`. -/
theorem lift_inj [DecidableEq α] {V : List α} {le : α → α → Bool} (hnd : V.Nodup)
    (hrefl : ∀ a, le a a = true) (hanti : ∀ a b, le a b = true → le b a = true → a = b)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {g g' : α → β → Nat} (h : ∀ v ∈ V, ∀ q, lift V le g v q = lift V le g' v q) :
    ∀ v ∈ V, ∀ q, g v q = g' v q := by
  suffices H : ∀ k, ∀ v ∈ V, (V.filter fun a => le a v).length ≤ k → ∀ q, g v q = g' v q from
    fun v hv => H _ v hv (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro v hv hk
    have hm : v ∈ V.filter fun a => le a v := List.mem_filter.mpr ⟨hv, hrefl v⟩
    have := List.length_pos_of_mem hm
    omega
  | succ k ih =>
    intro v hv hk q
    have e1 := sumList_filter_remove (fun a => le a v) (fun a => g a q) (hrefl v) hnd hv
    have e2 := sumList_filter_remove (fun a => le a v) (fun a => g' a q) (hrefl v) hnd hv
    have hs : sumList ((V.filter fun a => le a v && decide (a ≠ v)).map fun a => g a q) =
        sumList ((V.filter fun a => le a v && decide (a ≠ v)).map fun a => g' a q) := by
      congr 1
      apply List.map_congr_left
      intro a ha
      obtain ⟨haV, hav⟩ := List.mem_filter.mp ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hav
      have hva : le v a = false := by
        cases hb : le v a with
        | false => rfl
        | true => exact absurd (hanti a v hav.1 hb) hav.2
      have hlt : (V.filter fun x => le x a).length < (V.filter fun x => le x v).length :=
        length_filter_lt _ _ (fun x hx => htrans x a v hx hav.1) V ⟨v, hv, hrefl v, hva⟩
      exact ih a haV (by omega) q
    have := h v hv q
    unfold lift at this
    omega

end Lift

/-! ### The tree instance -/

theorem pre_refl (a : Vertex) : pre a a = true := by
  simp [pre]

theorem pre_trans (a b c : Vertex) (h1 : pre a b = true) (h2 : pre b c = true) :
    pre a c = true := by
  simp only [pre, decide_eq_true_eq] at *
  exact List.IsPrefix.trans h1 h2

theorem pre_antisymm (a b : Vertex) (h1 : pre a b = true) (h2 : pre b a = true) : a = b := by
  simp only [pre, decide_eq_true_eq] at *
  exact h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

/-- `∏_v h_v`, written with the up-set sizes that appear in `lift_weight`. -/
theorem hookProd_eq (S : Tree) :
    hookProd S = prodList' ((vertices S).map fun a => ((vertices S).filter (pre a)).length) :=
  rfl

/-- For a tree `S`: `∑_v F(v,q) = ∑_a h_a g(a,q)`, where `F = lift g`. -/
theorem lift_weight_tree {β : Type} (S : Tree) (g : Vertex → β → Nat) (q : β) :
    sumList ((vertices S).map fun v => lift (vertices S) pre g v q) =
      sumList ((vertices S).map fun a => ((vertices S).filter (pre a)).length * g a q) :=
  lift_weight _ _ _ _

/-- For a tree `S`, `g ↦ lift g` is injective. -/
theorem lift_inj_tree {β : Type} (S : Tree) {g g' : Vertex → β → Nat}
    (h : ∀ v ∈ vertices S, ∀ q, lift (vertices S) pre g v q = lift (vertices S) pre g' v q) :
    ∀ v ∈ vertices S, ∀ q, g v q = g' v q :=
  lift_inj (vertices_nodup S) pre_refl pre_antisymm pre_trans h

/-- For a tree `S` and any finite poset `(W, leQ)`: if each `g a` is order-preserving
on `W`, then `lift g` is order-preserving on `V(S) × W`. -/
theorem lift_mono_tree {β : Type} (S : Tree) {W : List β} {leQ : β → β → Bool}
    {g : Vertex → β → Nat}
    (hg : ∀ a ∈ vertices S, ∀ q ∈ W, ∀ q' ∈ W, leQ q q' = true → g a q ≤ g a q')
    {v v' : Vertex} {q q' : β} (hq : q ∈ W) (hq' : q' ∈ W)
    (hvv : pre v v' = true) (hqq : leQ q q' = true) :
    lift (vertices S) pre g v q ≤ lift (vertices S) pre g v' q' :=
  lift_mono pre_trans hg hq hq' hvv hqq

/-! ### Examples: `(n_S n_T)! ≤ e(S,T) (∏ h_v)^{n_T} (∏ h_w)^{n_S}` -/

example : fact 4 ≤ ext Qr (cells (L 1) (L 1)) * hookProd (L 1) ^ 2 * hookProd (L 1) ^ 2 := by
  native_decide
example : fact 9 ≤ ext Qr (cells (St 2) (L 2)) * hookProd (St 2) ^ 3 * hookProd (L 2) ^ 3 := by
  native_decide
example : fact 9 ≤ ext Qr (cells (St 2) (St 2)) * hookProd (St 2) ^ 3 * hookProd (St 2) ^ 3 := by
  native_decide
example : fact 8 ≤ ext Qr (cells (St 3) (L 1)) * hookProd (St 3) ^ 2 * hookProd (L 1) ^ 4 := by
  native_decide

end Tree
end ShuffleCorrelation
