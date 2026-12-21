/-!
# k-fold shuffles as trees whose edges are k-tuples of edges
(Lean 4 core, no Mathlib)

Companion to the §`sec:verificacion` paragraph of `latex/extensiones/extensiones_0_resumen.tex`. It imports nothing from the project: the
definitions `PT`, `Sh`, `Letter`, `PT.size`, `PT.sizeL`, `tr`, `PT.kid`,
`PT.arity`, `descend`, `Br`, `upd`, `IsSh` and their basic lemmas are local
duplicates (namespace `TreeModel`) of those in `ShuffleKLatticeTrees.lean`.

In `ShuffleKLatticeTrees.lean` and `ShuffleDendroidal.lean` a k-fold shuffle
of `ts = [S_1, …, S_k]` is a term `R : Sh` with `IsSh ts R` (root
decomposition). Here we formalise the paper's definition (Def. of k-fold
shuffle in §kfold; for k = 2, the thesis' definition of shuffle, §4.2.1, and
the Notation of §1 of the paper) and prove that the two agree.

**Edges of a tree.** An edge of `t : PT` is a path `p : List Nat` of input
indices read from the root (`[]` is the root edge); `t.above p` is the subtree
above it (`none` if `p` is not an edge). `p` is a leaf iff
`t.above p = some .leaf`, and `p` is the output of a vertex `v` with inputs
`p ++ [a]`, `a < m`, iff `t.above p = some (.node ds)` with `|ds| = m`.

**k-tuples.** `Tup := Nat → List Nat`; coordinate `l ≥ k` is forced to be `[]`,
the only edge of `η` (as `tr ts l = η` out of range; `ShTree.coord_out`).

**The tree model** `ShTree ts` (canonical labelled data). Since the edge set of
a shuffle is a *subset* of `E(S_1) × … × E(S_k)`, an edge is its label and a
shuffle up to label-preserving isomorphism is the pair
* `E : Tup → Prop`, the set of edges, and
* `V : Tup → Nat → Prop`, `V e i`: `e` is the output of a vertex of `R` of
  colour `i`, i.e. the vertex `(e_1, …, v_i, …, e_k)` with `v_i` the vertex
  of `S_i` with output `e_i` (for k = 2: colour 0 = white `v ⊗ x`, colour 1 =
  black `a ⊗ w`). Its inputs are the tuples `inp e i a` (`e_i` replaced by
  `e_i ++ [a]`, `a` an input of `v_i`), `IsIn ts e i`;

subject to: labels are k-tuples of edges (`edge_valid`); vertex shape
(`vert_colour`, `vert_inputs`); the root of `R` is the tuple of roots
(`root_mem`, `root_not_input`); `R` is a tree: every edge is the output of at
most one vertex (`vert_unique`) and every other edge is an input of exactly one
vertex (`parent`, `parent_unique`) (finiteness and connectedness follow, the
depth `dep` going down by one at each parent); the leaves of `R` (edges that are
not the output of a vertex) are exactly the tuples of leaves (`leaves`,
`leaves_all`).

**Main theorem.** `bijection ts : Bij (ShOf ts) (ShTree ts)`, for every list
`ts` of trees (stumps and `η` allowed), with `treeOf` (the edges and vertices
of a term, `EdgeOf` / `VertOf`), `shOfTree`, and both inverse laws; it rests on
`treeOf_injective` and `treeOf_surjective`. `bijection2 S T` is the case
k = 2. The surjectivity proof restricts a tree model to the part above an
input of its root vertex (`ShTree.restr`), which is a tree model of
`descend ts i a` (`ShTree.root_split`: every non-root edge lies above an input
of the root vertex).
-/

namespace TreeModel

/-! ## Local duplicate of the definitions in `ShuffleKLatticeTrees.lean` -/


/-- Trees with leaves: `leaf` is a bare edge (η), `node cs` a vertex with
inputs `cs`. Stump-free means `node []` does not occur. -/
inductive PT where
  | leaf : PT
  | node : List PT → PT
  deriving BEq, Repr, Inhabited

/-- k-fold shuffles: `leaf`, or a copy of the root of the current subtree of
the `i`-th tree with the shuffles above its inputs. -/
inductive Sh where
  | leaf : Sh
  | node : Nat → List Sh → Sh
  deriving BEq, Repr, Inhabited

abbrev Letter := Nat × List Nat

mutual
def PT.size : PT → Nat
  | .leaf => 0
  | .node cs => 1 + PT.sizeL cs
def PT.sizeL : List PT → Nat
  | [] => 0
  | c :: cs => c.size + PT.sizeL cs
end


/-! ### Lists of current subtrees -/

/-- The `i`-th current subtree (`η` out of range). -/
def tr (ts : List PT) (i : Nat) : PT := ts.getD i .leaf

def PT.kid : PT → Nat → PT
  | .leaf, _ => .leaf
  | .node ds, a => ds.getD a .leaf

def PT.arity : PT → Nat
  | .leaf => 0
  | .node ds => ds.length

/-- Crossing the root of the `i`-th current subtree and going up its input `a`. -/
def descend (ts : List PT) (i a : Nat) : List PT := ts.set i ((tr ts i).kid a)

theorem tr_descend (ts : List PT) (i a l : Nat) :
    tr (descend ts i a) l = if l = i then (tr ts i).kid a else tr ts l := by
  unfold descend tr
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = l
  · subst h
    by_cases hi : i < ts.length
    · simp [hi]
    · simp [hi, List.getD_eq_getElem?_getD, PT.kid]
  · simp [h, Ne.symm h, List.getD_eq_getElem?_getD]

theorem tr_descend_ne {ts : List PT} {i a l : Nat} (h : l ≠ i) :
    tr (descend ts i a) l = tr ts l := by
  rw [tr_descend]; simp [h]

theorem tr_descend_self (ts : List PT) (i a : Nat) :
    tr (descend ts i a) i = (tr ts i).kid a := by
  rw [tr_descend]; simp

theorem descend_comm {ts : List PT} {i j : Nat} (a b : Nat) (h : i ≠ j) :
    descend (descend ts i a) j b = descend (descend ts j b) i a := by
  unfold descend
  rw [show tr (ts.set i ((tr ts i).kid a)) j = tr ts j from tr_descend_ne (Ne.symm h),
      show tr (ts.set j ((tr ts j).kid b)) i = tr ts i from tr_descend_ne h]
  exact List.set_comm _ _ h

theorem kid_node {ds : List PT} {b : Nat} {d : PT} (h : ds[b]? = some d) :
    (PT.node ds).kid b = d := by
  simp [PT.kid, List.getD_eq_getElem?_getD, h]


abbrev Br := Nat → List Nat

def upd (lam : Br) (i : Nat) (p : List Nat) : Br := fun l => if l = i then p else lam l

theorem upd_same (lam : Br) (i : Nat) (p : List Nat) : upd lam i p i = p := by simp [upd]

theorem upd_ne (lam : Br) {i l : Nat} (p : List Nat) (h : l ≠ i) : upd lam i p l = lam l := by
  simp [upd, h]

/-- `IsSh ts R`: `R` is a k-fold shuffle of the list `ts` of (current) trees.
If every tree is `η`, the only shuffle is `η`; otherwise the root of `R` is a
copy of the root of some non-trivial `ts[i] = node ds`, and above its input `a`
there is a shuffle of `descend ts i a` (Prop. reck, root decomposition). -/
inductive IsSh : List PT → Sh → Prop
  | leaf {ts : List PT} : (∀ l, tr ts l = .leaf) → IsSh ts .leaf
  | node {ts : List PT} {i : Nat} {ds : List PT} {cs : List Sh} :
      tr ts i = .node ds → cs.length = ds.length →
      (∀ a c, cs[a]? = some c → IsSh (descend ts i a) c) → IsSh ts (.node i cs)

theorem IsSh.node_inv {ts : List PT} {i : Nat} {cs : List Sh} (h : IsSh ts (.node i cs)) :
    ∃ ds, tr ts i = .node ds ∧ cs.length = ds.length ∧
      ∀ a c, cs[a]? = some c → IsSh (descend ts i a) c := by
  cases h with
  | node h1 h2 h3 => exact ⟨_, h1, h2, h3⟩

theorem IsSh.eq_leaf {ts : List PT} {R : Sh} (h : IsSh ts R) (hl : ∀ l, tr ts l = .leaf) :
    R = .leaf := by
  cases h with
  | leaf => rfl
  | node h1 => rw [hl] at h1; cases h1

theorem IsSh.leaf_inv {ts : List PT} (h : IsSh ts .leaf) : ∀ l, tr ts l = .leaf := by
  cases h with
  | leaf h => exact h

theorem lt_length_of_tr {ts : List PT} {i : Nat} (h : tr ts i ≠ .leaf) : i < ts.length := by
  apply Classical.byContradiction
  intro hi
  apply h
  simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem sizeL_set : ∀ (ts : List PT) (i : Nat) (d : PT), i < ts.length →
    PT.sizeL (ts.set i d) + (tr ts i).size = PT.sizeL ts + d.size := by
  intro ts
  induction ts with
  | nil => intro i d h; cases h
  | cons t ts ih =>
    intro i d h
    cases i with
    | zero => simp [PT.sizeL, tr]; omega
    | succ i =>
      have := ih i d (by simp at h; omega)
      simp only [List.set_cons_succ, PT.sizeL]
      simp only [tr, List.getD_cons_succ] at this ⊢
      omega

theorem size_getD_le : ∀ (ds : List PT) (a : Nat), (ds.getD a .leaf).size ≤ PT.sizeL ds := by
  intro ds
  induction ds with
  | nil => intro a; simp [PT.size]
  | cons d ds ih =>
    intro a
    cases a with
    | zero => simp [PT.sizeL]
    | succ a => simp only [List.getD_cons_succ, PT.sizeL]; have := ih a; omega

theorem sizeL_descend {ts : List PT} {i a : Nat} {ds : List PT} (h : tr ts i = .node ds) :
    PT.sizeL (descend ts i a) < PT.sizeL ts := by
  have hi : i < ts.length := lt_length_of_tr (by rw [h]; intro e; cases e)
  have h1 := sizeL_set ts i ((tr ts i).kid a) hi
  have h2 := size_getD_le ds a
  rw [h] at h1
  simp only [PT.kid, PT.size] at h1
  unfold descend
  rw [h]; simp only [PT.kid]
  omega

/-! ## Edges of a tree and k-tuples -/

/-- The subtree above the edge with path `p` (input indices from the root), or
`none` if `p` is not an edge. -/
def PT.above : PT → List Nat → Option PT
  | t, [] => some t
  | .leaf, _ :: _ => none
  | .node ds, a :: p => ds[a]?.bind (fun d => d.above p)

theorem PT.above_nil (t : PT) : t.above [] = some t := by cases t <;> rfl

theorem PT.above_node_cons (ds : List PT) (a : Nat) (p : List Nat) :
    (PT.node ds).above (a :: p) = ds[a]?.bind (fun d => d.above p) := rfl

theorem PT.above_leaf {p : List Nat} {u : PT} (h : PT.leaf.above p = some u) :
    p = [] ∧ u = .leaf := by
  cases p with
  | nil => exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons a p => exact absurd h (by simp [PT.above])

theorem above_cons_some {ds : List PT} {a : Nat} {p : List Nat} {u : PT}
    (h : (PT.node ds).above (a :: p) = some u) : ∃ d, ds[a]? = some d ∧ d.above p = some u := by
  rw [PT.above_node_cons] at h
  cases hd : ds[a]? with
  | none => rw [hd] at h; simp at h
  | some d => rw [hd] at h; exact ⟨d, rfl, h⟩

theorem lt_of_get {α : Type} {l : List α} {a : Nat} {x : α} (h : l[a]? = some x) :
    a < l.length := by
  apply Classical.byContradiction
  intro ha
  rw [List.getElem?_eq_none (Nat.le_of_not_lt ha)] at h
  cases h

theorem some_of_len {α β : Type} {cs : List α} {ds : List β} {a : Nat} {c : α}
    (hc : cs[a]? = some c) (hl : cs.length = ds.length) : ∃ d, ds[a]? = some d := by
  have ha : a < ds.length := by rw [← hl]; exact lt_of_get hc
  exact ⟨ds[a], List.getElem?_eq_getElem ha⟩

/-- k-tuples of edges (coordinates `l ≥ k` are `[]`, the edge of `η`). -/
abbrev Tup := Nat → List Nat

/-- The tuple of root edges. -/
def rootT : Tup := fun _ => []

/-- `lift i a e`: the tuple `e`, relative to `descend ts i a`, read in `ts`
(prefix `a` to the `i`-th coordinate). -/
def lift (i a : Nat) (e : Tup) : Tup := upd e i (a :: e i)

/-- `inp e i a`: the `a`-th input of the vertex of colour `i` with output `e`. -/
def inp (e : Tup) (i a : Nat) : Tup := upd e i (e i ++ [a])

theorem above_root_eq (t : PT) (i : Nat) : t.above (rootT i) = some t := PT.above_nil t

theorem lift_at (i a : Nat) (e : Tup) : lift i a e i = a :: e i := upd_same _ _ _

theorem lift_ne (i a : Nat) (e : Tup) {l : Nat} (h : l ≠ i) : lift i a e l = e l :=
  upd_ne _ _ h

theorem inp_at (e : Tup) (i a : Nat) : inp e i a i = e i ++ [a] := upd_same _ _ _

theorem inp_ne (e : Tup) (i a : Nat) {l : Nat} (h : l ≠ i) : inp e i a l = e l := upd_ne _ _ h

theorem lift_ne_root (i a : Nat) (e : Tup) : lift i a e ≠ rootT := by
  intro h
  have := congrFun h i
  rw [lift_at] at this
  cases this

theorem inp_ne_root (e : Tup) (i a : Nat) : inp e i a ≠ rootT := by
  intro h
  have := congrFun h i
  rw [inp_at] at this
  simp [rootT] at this

theorem lift_inj {i a b : Nat} {e e' : Tup} (h : lift i a e = lift i b e') : a = b ∧ e = e' := by
  have hi := congrFun h i
  rw [lift_at, lift_at] at hi
  injection hi with h1 h2
  refine ⟨h1, funext fun l => ?_⟩
  by_cases hl : l = i
  · subst hl; exact h2
  · have := congrFun h l
    rwa [lift_ne _ _ _ hl, lift_ne _ _ _ hl] at this

theorem inp_root (i a : Nat) : inp rootT i a = lift i a rootT := by
  funext l
  by_cases hl : l = i
  · subst hl; rw [inp_at, lift_at]; rfl
  · rw [inp_ne _ _ _ hl, lift_ne _ _ _ hl]

theorem inp_lift (i a : Nat) (e : Tup) (j b : Nat) :
    inp (lift i a e) j b = lift i a (inp e j b) := by
  funext l
  by_cases hl : l = i
  · subst hl
    rw [lift_at]
    by_cases hj : l = j
    · subst hj; rw [inp_at, inp_at, lift_at]; rfl
    · rw [inp_ne _ _ _ hj, inp_ne _ _ _ hj, lift_at]
  · rw [lift_ne _ _ _ hl]
    by_cases hj : l = j
    · subst hj; rw [inp_at, inp_at, lift_ne _ _ _ hl]
    · rw [inp_ne _ _ _ hj, inp_ne _ _ _ hj, lift_ne _ _ _ hl]

theorem lift_of_cons {e : Tup} {i a : Nat} {p : List Nat} (h : e i = a :: p) :
    e = lift i a (upd e i p) := by
  funext l
  by_cases hl : l = i
  · subst hl; rw [lift_at, upd_same, h]
  · rw [lift_ne _ _ _ hl, upd_ne _ _ hl]

theorem inp_root_ne {i a a' j b : Nat} {e : Tup} : inp rootT i a ≠ inp (lift i a' e) j b := by
  intro h
  by_cases hj : j = i
  · subst hj
    have := congrArg List.length (congrFun h j)
    rw [inp_at, inp_at, lift_at] at this
    simp [rootT] at this
  · have := congrFun h j
    rw [inp_ne _ _ _ hj, inp_at] at this
    simp [rootT] at this

/-- Reading a tree of `descend ts i a` in `ts`. -/
theorem above_lift {ts : List PT} {i a : Nat} {ds : List PT} {d : PT}
    (h : tr ts i = .node ds) (hd : ds[a]? = some d) (e : Tup) (l : Nat) :
    (tr ts l).above (lift i a e l) = (tr (descend ts i a) l).above (e l) := by
  by_cases hl : l = i
  · subst hl
    rw [tr_descend_self, h, kid_node hd, lift_at, PT.above_node_cons, hd]
    rfl
  · rw [tr_descend_ne hl, lift_ne _ _ _ hl]

/-! ## The tree model -/

/-- `IsIn ts e0 i e`: `e0 i` is the output of a vertex `v` of the `i`-th tree
and `e` is `e0` with `e0 i` replaced by an input of `v`; i.e. `e` is an input of
the vertex `(…, v, …)` of colour `i` with output `e0`. -/
def IsIn (ts : List PT) (e0 : Tup) (i : Nat) (e : Tup) : Prop :=
  ∃ ds a, (tr ts i).above (e0 i) = some (.node ds) ∧ a < ds.length ∧ e = inp e0 i a

theorem not_isIn_root {ts : List PT} {e0 : Tup} {i : Nat} : ¬ IsIn ts e0 i rootT := by
  rintro ⟨_, _, _, _, h⟩
  exact inp_ne_root _ _ _ h.symm

theorem isIn_lift {ts : List PT} {i a : Nat} {ds : List PT} {d : PT}
    (h : tr ts i = .node ds) (hd : ds[a]? = some d) {e0 : Tup} {j : Nat} {e : Tup} :
    IsIn ts (lift i a e0) j e ↔ ∃ e', e = lift i a e' ∧ IsIn (descend ts i a) e0 j e' := by
  unfold IsIn
  rw [above_lift h hd]
  constructor
  · rintro ⟨ds', b, h1, h2, rfl⟩
    exact ⟨inp e0 j b, inp_lift _ _ _ _ _, ds', b, h1, h2, rfl⟩
  · rintro ⟨e', rfl, ds', b, h1, h2, rfl⟩
    exact ⟨ds', b, h1, h2, (inp_lift _ _ _ _ _).symm⟩

/-- A k-fold shuffle of `ts = [S_1, …, S_k]` as a tree whose edges are
k-tuples of edges (Def. of k-fold shuffle; thesis Def. of shuffle for k = 2),
given by its edges `E` and its vertices `V` (output edge and colour). -/
structure ShTree (ts : List PT) where
  E : Tup → Prop
  V : Tup → Nat → Prop
  /-- Edges are k-tuples `(e_1, …, e_k) ∈ E(S_1) × … × E(S_k)`. -/
  edge_valid : ∀ e, E e → ∀ l, ∃ u, (tr ts l).above (e l) = some u
  /-- The tuple of roots is an edge of `R` … -/
  root_mem : E rootT
  /-- … and it is the root: it is not an input of any vertex. -/
  root_not_input : ∀ e i, V e i → ¬ IsIn ts e i rootT
  vert_edge : ∀ e i, V e i → E e
  /-- Each edge is the output of at most one vertex. -/
  vert_unique : ∀ e i j, V e i → V e j → i = j
  /-- A vertex `(e_1, …, v_i, …, e_k)`: `e_i` is the output of a vertex `v_i` of `S_i` … -/
  vert_colour : ∀ e i, V e i → ∃ ds, (tr ts i).above (e i) = some (.node ds)
  /-- … and its inputs `(e_1, …, a, …, e_k)`, `a ∈ in(v_i)`, are edges of `R`. -/
  vert_inputs : ∀ e i e', V e i → IsIn ts e i e' → E e'
  /-- Every edge other than the root is an input of some vertex … -/
  parent : ∀ e, E e → e ≠ rootT → ∃ e0 i, V e0 i ∧ IsIn ts e0 i e
  /-- … and of only one. -/
  parent_unique : ∀ e e0 i e1 j, V e0 i → V e1 j → IsIn ts e0 i e → IsIn ts e1 j e →
    e0 = e1 ∧ i = j
  /-- The leaves of `R` are tuples of leaves … -/
  leaves : ∀ e, E e → ((∀ i, ¬ V e i) ↔ ∀ l, (tr ts l).above (e l) = some .leaf)
  /-- … and every tuple of leaves is a leaf of `R`. -/
  leaves_all : ∀ e, (∀ l, (tr ts l).above (e l) = some .leaf) → E e

theorem ShTree.ext {ts : List PT} {F G : ShTree ts} (hE : ∀ e, F.E e ↔ G.E e)
    (hV : ∀ e i, F.V e i ↔ G.V e i) : F = G := by
  have h1 : F.E = G.E := funext fun e => propext (hE e)
  have h2 : F.V = G.V := funext fun e => funext fun i => propext (hV e i)
  cases F
  cases G
  simp only at h1 h2
  subst h1
  subst h2
  rfl

/-! ## From terms to trees -/

/-- The edges of `R : Sh`, as tuples of paths relative to the root. -/
inductive EdgeOf : Sh → Tup → Prop
  | root {R : Sh} : EdgeOf R rootT
  | up {i a : Nat} {cs : List Sh} {c : Sh} {e : Tup} :
      cs[a]? = some c → EdgeOf c e → EdgeOf (.node i cs) (lift i a e)

/-- The vertices of `R : Sh`: `VertOf R e j`, a vertex of colour `j` with output `e`. -/
inductive VertOf : Sh → Tup → Nat → Prop
  | root {i : Nat} {cs : List Sh} : VertOf (.node i cs) rootT i
  | up {i a j : Nat} {cs : List Sh} {c : Sh} {e : Tup} :
      cs[a]? = some c → VertOf c e j → VertOf (.node i cs) (lift i a e) j

theorem edgeOf_leaf_iff {e : Tup} : EdgeOf .leaf e ↔ e = rootT := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .root

theorem edgeOf_node_iff {i : Nat} {cs : List Sh} {e : Tup} :
    EdgeOf (.node i cs) e ↔ e = rootT ∨ ∃ a c e', cs[a]? = some c ∧ EdgeOf c e' ∧ e = lift i a e' := by
  constructor
  · intro h
    cases h with
    | root => exact .inl rfl
    | up hc h => exact .inr ⟨_, _, _, hc, h, rfl⟩
  · rintro (rfl | ⟨a, c, e', hc, h, rfl⟩)
    · exact .root
    · exact .up hc h

theorem vertOf_node_iff {i : Nat} {cs : List Sh} {e : Tup} {j : Nat} :
    VertOf (.node i cs) e j ↔ (e = rootT ∧ j = i) ∨
      ∃ a c e', cs[a]? = some c ∧ VertOf c e' j ∧ e = lift i a e' := by
  constructor
  · intro h
    cases h with
    | root => exact .inl ⟨rfl, rfl⟩
    | up hc h => exact .inr ⟨_, _, _, hc, h, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨a, c, e', hc, h, rfl⟩)
    · exact .root
    · exact .up hc h

theorem vertOf_lift_iff {i a : Nat} {cs : List Sh} {c : Sh} (hc : cs[a]? = some c) {e : Tup}
    {j : Nat} : VertOf (.node i cs) (lift i a e) j ↔ VertOf c e j := by
  constructor
  · intro h
    rcases vertOf_node_iff.mp h with ⟨he, _⟩ | ⟨a', c', e', hc', h', he⟩
    · exact absurd he (lift_ne_root _ _ _)
    · obtain ⟨rfl, rfl⟩ := lift_inj he
      rw [hc] at hc'
      cases hc'
      exact h'
  · exact fun h => .up hc h

theorem vertOf_edge {R : Sh} {e : Tup} {j : Nat} (h : VertOf R e j) : EdgeOf R e := by
  induction h with
  | root => exact .root
  | up hc _ ih => exact .up hc ih

theorem vertOf_unique {R : Sh} {e : Tup} {i j : Nat} (h1 : VertOf R e i) (h2 : VertOf R e j) :
    i = j := by
  induction h1 generalizing j with
  | root =>
    rcases vertOf_node_iff.mp h2 with ⟨_, rfl⟩ | ⟨a, c, e', _, _, he⟩
    · rfl
    · exact absurd he.symm (lift_ne_root _ _ _)
  | up hc _ ih =>
    rcases vertOf_node_iff.mp h2 with ⟨he, _⟩ | ⟨a', c', e', hc', h', he⟩
    · exact absurd he (lift_ne_root _ _ _)
    · obtain ⟨rfl, rfl⟩ := lift_inj he
      rw [hc] at hc'
      cases hc'
      exact ih h'

theorem edgeOf_valid {R : Sh} {e : Tup} (hE : EdgeOf R e) :
    ∀ {ts : List PT}, IsSh ts R → ∀ l, ∃ u, (tr ts l).above (e l) = some u := by
  induction hE with
  | root => intro ts _ l; exact ⟨_, above_root_eq _ l⟩
  | up hc _ ih =>
    intro ts h l
    obtain ⟨ds, h1, h2, h3⟩ := h.node_inv
    obtain ⟨d, hd⟩ := some_of_len hc h2
    rw [above_lift h1 hd]
    exact ih (h3 _ _ hc) l

theorem vertOf_colour {R : Sh} {e : Tup} {j : Nat} (hV : VertOf R e j) :
    ∀ {ts : List PT}, IsSh ts R → ∃ ds, (tr ts j).above (e j) = some (.node ds) := by
  induction hV with
  | root =>
    intro ts h
    obtain ⟨ds, h1, -, -⟩ := h.node_inv
    exact ⟨ds, by rw [above_root_eq, h1]⟩
  | up hc _ ih =>
    intro ts h
    obtain ⟨ds, h1, h2, h3⟩ := h.node_inv
    obtain ⟨d, hd⟩ := some_of_len hc h2
    rw [above_lift h1 hd]
    exact ih (h3 _ _ hc)

theorem vertOf_inputs {R : Sh} {e : Tup} {j : Nat} (hV : VertOf R e j) :
    ∀ {ts : List PT} {e' : Tup}, IsSh ts R → IsIn ts e j e' → EdgeOf R e' := by
  induction hV with
  | @root i cs =>
    intro ts e' h hin
    obtain ⟨ds, h1, h2, -⟩ := h.node_inv
    obtain ⟨ds', b, hb1, hb2, rfl⟩ := hin
    rw [above_root_eq, h1] at hb1
    cases hb1
    obtain ⟨c, hc⟩ := some_of_len (List.getElem?_eq_getElem hb2) h2.symm
    rw [inp_root]
    exact .up hc .root
  | up hc _ ih =>
    intro ts e' h hin
    obtain ⟨ds, h1, h2, h3⟩ := h.node_inv
    obtain ⟨d, hd⟩ := some_of_len hc h2
    obtain ⟨e'', rfl, hin'⟩ := (isIn_lift h1 hd).1 hin
    exact .up hc (ih (h3 _ _ hc) hin')

theorem edgeOf_leaves {R : Sh} {e : Tup} (hE : EdgeOf R e) : ∀ {ts : List PT}, IsSh ts R →
    ((∀ j, ¬ VertOf R e j) ↔ ∀ l, (tr ts l).above (e l) = some .leaf) := by
  induction hE with
  | @root R =>
    intro ts h
    cases R with
    | leaf =>
      have hl := h.leaf_inv
      exact ⟨fun _ l => by rw [above_root_eq, hl], fun _ j hj => by cases hj⟩
    | node i cs =>
      obtain ⟨ds, h1, -, -⟩ := h.node_inv
      constructor
      · intro hn; exact absurd .root (hn i)
      · intro hl
        have := hl i
        rw [above_root_eq, h1] at this
        cases this
  | up hc _ ih =>
    intro ts h
    obtain ⟨ds, h1, h2, h3⟩ := h.node_inv
    obtain ⟨d, hd⟩ := some_of_len hc h2
    simp only [above_lift h1 hd]
    rw [← ih (h3 _ _ hc)]
    constructor
    · intro hn j hj; exact hn j ((vertOf_lift_iff hc).2 hj)
    · intro hn j hj; exact hn j ((vertOf_lift_iff hc).1 hj)

theorem edgeOf_all_leaves {ts : List PT} {R : Sh} (h : IsSh ts R) :
    ∀ {e : Tup}, (∀ l, (tr ts l).above (e l) = some .leaf) → EdgeOf R e := by
  induction h with
  | leaf hl =>
    intro e he
    have : e = rootT := funext fun l => by
      have := he l
      rw [hl l] at this
      exact (PT.above_leaf this).1
    subst this
    exact .root
  | @node ts i ds cs h1 h2 h3 ih =>
    intro e he
    have hi := he i
    rw [h1] at hi
    cases hp : e i with
    | nil => rw [hp, PT.above_nil] at hi; cases hi
    | cons a p =>
      rw [hp] at hi
      obtain ⟨d, hd, -⟩ := above_cons_some hi
      obtain ⟨c, hc⟩ := some_of_len hd h2.symm
      rw [lift_of_cons hp]
      refine .up hc (ih a c hc ?_)
      intro l
      have := he l
      rw [lift_of_cons hp, above_lift h1 hd (upd e i p) l] at this
      exact this

theorem edgeOf_parent {R : Sh} {e : Tup} (hE : EdgeOf R e) : ∀ {ts : List PT}, IsSh ts R →
    e ≠ rootT → ∃ e0 j, VertOf R e0 j ∧ IsIn ts e0 j e := by
  induction hE with
  | root => intro _ _ h; exact absurd rfl h
  | @up i a cs c e hc _ ih =>
    intro ts h _
    obtain ⟨ds, h1, h2, h3⟩ := h.node_inv
    obtain ⟨d, hd⟩ := some_of_len hc h2
    by_cases he : e = rootT
    · subst he
      exact ⟨rootT, i, .root, ds, a, by rw [above_root_eq, h1], lt_of_get hd, (inp_root i a).symm⟩
    · obtain ⟨e0, j, hv, hin⟩ := ih (h3 _ _ hc) he
      exact ⟨lift i a e0, j, .up hc hv, (isIn_lift h1 hd).2 ⟨e, rfl, hin⟩⟩

theorem vertOf_inp_unique {R : Sh} {e0 : Tup} {i : Nat} (h1 : VertOf R e0 i) :
    ∀ {e1 : Tup} {j a b : Nat}, VertOf R e1 j → inp e0 i a = inp e1 j b → e0 = e1 ∧ i = j := by
  induction h1 with
  | root =>
    intro e1 j a b h2 he
    rcases vertOf_node_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨a', c', e', _, _, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd he inp_root_ne
  | up hc _ ih =>
    intro e1 j a b h2 he
    rcases vertOf_node_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨a', c', e', hc', h', rfl⟩
    · exact absurd he.symm inp_root_ne
    · rw [inp_lift, inp_lift] at he
      obtain ⟨rfl, he'⟩ := lift_inj he
      rw [hc] at hc'
      cases hc'
      obtain ⟨rfl, rfl⟩ := ih h' he'
      exact ⟨rfl, rfl⟩

/-- The tree of a shuffle term: its edges and vertices. -/
def toTree (ts : List PT) (R : Sh) (h : IsSh ts R) : ShTree ts where
  E := EdgeOf R
  V := VertOf R
  edge_valid _ he := edgeOf_valid he h
  root_mem := .root
  root_not_input _ _ _ := not_isIn_root
  vert_edge _ _ hv := vertOf_edge hv
  vert_unique _ _ _ h1 h2 := vertOf_unique h1 h2
  vert_colour _ _ hv := vertOf_colour hv h
  vert_inputs _ _ _ hv hin := vertOf_inputs hv h hin
  parent _ he hne := edgeOf_parent he h hne
  parent_unique _ _ _ _ _ h0 h1 hin0 hin1 := by
    obtain ⟨_, a, _, _, rfl⟩ := hin0
    obtain ⟨_, b, _, _, he⟩ := hin1
    exact vertOf_inp_unique h0 h1 he
  leaves _ he := edgeOf_leaves he h
  leaves_all _ hl := edgeOf_all_leaves h hl

/-- Injectivity: a shuffle term is determined by its vertices. -/
theorem vertOf_inj {ts : List PT} {R₁ : Sh} (h1 : IsSh ts R₁) :
    ∀ {R₂ : Sh}, IsSh ts R₂ → (∀ e j, VertOf R₁ e j ↔ VertOf R₂ e j) → R₁ = R₂ := by
  induction h1 with
  | leaf hl => intro R₂ h2 _; exact (h2.eq_leaf hl).symm
  | @node ts i ds cs h1 hlen _ ih =>
    intro R₂ h2 hV
    cases R₂ with
    | leaf => exact absurd ((hV rootT i).1 .root) (fun h => by cases h)
    | node i' cs' =>
      have hi : i = i' := vertOf_unique ((hV rootT i).1 .root) .root
      subst hi
      obtain ⟨ds', h1', hlen', h3'⟩ := h2.node_inv
      rw [h1] at h1'
      cases h1'
      have hcs : cs = cs' := by
        apply List.ext_getElem?
        intro a
        cases hc : cs[a]? with
        | none =>
          have ha : ¬ a < cs'.length := fun ha => by
            rw [List.getElem?_eq_getElem (show a < cs.length by omega)] at hc
            cases hc
          exact (List.getElem?_eq_none (Nat.le_of_not_lt ha)).symm
        | some c =>
          obtain ⟨c', hc'⟩ := some_of_len hc (hlen.trans hlen'.symm)
          rw [hc']
          congr 1
          refine ih a c hc (h3' a c' hc') (fun e j => ?_)
          rw [← vertOf_lift_iff (i := i) hc, ← vertOf_lift_iff (i := i) hc']
          exact hV _ _
      rw [hcs]

/-! ## From trees to terms -/

theorem ShTree.coord_out {ts : List PT} (F : ShTree ts) {e : Tup} (he : F.E e) {l : Nat}
    (hl : ts.length ≤ l) : e l = [] := by
  obtain ⟨u, hu⟩ := F.edge_valid e he l
  have : tr ts l = .leaf := by
    simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
  rw [this] at hu
  exact (PT.above_leaf hu).1

theorem ShTree.colour_lt {ts : List PT} (F : ShTree ts) {e : Tup} {i : Nat} (hv : F.V e i) :
    i < ts.length := by
  obtain ⟨ds, h⟩ := F.vert_colour e i hv
  apply lt_length_of_tr
  intro h0
  rw [h0] at h
  cases (PT.above_leaf h).2

/-- Depth of a tuple: the sum of the lengths of its first `n` coordinates. -/
def dep : Nat → Tup → Nat
  | 0, _ => 0
  | n + 1, e => dep n e + (e n).length

theorem dep_upd_ge (e : Tup) (j : Nat) (p : List Nat) :
    ∀ n, n ≤ j → dep n (upd e j p) = dep n e
  | 0, _ => rfl
  | n + 1, h => by
    simp only [dep]
    rw [dep_upd_ge e j p n (by omega), upd_ne e (i := j) (l := n) p (by omega)]

theorem dep_upd (e : Tup) (j : Nat) (p : List Nat) :
    ∀ n, j < n → dep n (upd e j p) + (e j).length = dep n e + p.length
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [dep]
    by_cases hj : j = n
    · subst hj
      rw [dep_upd_ge e j p j (Nat.le_refl _), upd_same]
      omega
    · rw [upd_ne e (i := j) (l := n) p (Ne.symm hj)]
      have := dep_upd e j p n (by omega)
      omega

theorem ShTree.dep_parent {ts : List PT} (F : ShTree ts) {e0 : Tup} {j : Nat} {e : Tup}
    (hv : F.V e0 j) (hin : IsIn ts e0 j e) : dep ts.length e0 < dep ts.length e := by
  obtain ⟨_, b, _, _, rfl⟩ := hin
  have := dep_upd e0 j (e0 j ++ [b]) ts.length (F.colour_lt hv)
  simp only [List.length_append, List.length_singleton] at this
  unfold inp
  omega

/-- If the root of `R` is a vertex of colour `i`, every other edge lies above
one of its inputs: its `i`-th coordinate is non-empty. -/
theorem ShTree.root_split {ts : List PT} (F : ShTree ts) {i : Nat} (hV : F.V rootT i) :
    ∀ n e, dep ts.length e < n → F.E e → e ≠ rootT → ∃ a p, e i = a :: p := by
  intro n
  induction n with
  | zero => intro e h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro e hn he hne
    obtain ⟨e0, j, hv, hin⟩ := F.parent e he hne
    have hd := F.dep_parent hv hin
    obtain ⟨_, b, _, _, rfl⟩ := hin
    by_cases h0 : e0 = rootT
    · subst h0
      have := F.vert_unique _ _ _ hV hv
      subst this
      exact ⟨b, [], by rw [inp_at]; rfl⟩
    · obtain ⟨a, p, hp⟩ := ih e0 (by omega) (F.vert_edge _ _ hv) h0
      by_cases hj : i = j
      · subst hj
        exact ⟨a, p ++ [b], by rw [inp_at, hp]; rfl⟩
      · exact ⟨a, p, by rw [inp_ne _ _ _ hj, hp]⟩

theorem ShTree.root_split' {ts : List PT} (F : ShTree ts) {i : Nat} (hV : F.V rootT i) (e : Tup)
    (he : F.E e) (hne : e ≠ rootT) : ∃ a p, e i = a :: p :=
  F.root_split hV _ e (Nat.lt_succ_self _) he hne

/-- The part of a tree model above the input `a` of its root vertex (of colour
`i`), as a tree model of `descend ts i a`. -/
def ShTree.restr {ts : List PT} (F : ShTree ts) {i : Nat} (hV : F.V rootT i) {ds : List PT}
    (h1 : tr ts i = .node ds) {a : Nat} {d : PT} (hd : ds[a]? = some d) :
    ShTree (descend ts i a) where
  E e := F.E (lift i a e)
  V e j := F.V (lift i a e) j
  edge_valid e he l := by
    rw [← above_lift h1 hd e l]
    exact F.edge_valid _ he l
  root_mem := by
    show F.E (lift i a rootT)
    rw [← inp_root]
    exact F.vert_inputs _ _ _ hV ⟨ds, a, by rw [above_root_eq, h1], lt_of_get hd, rfl⟩
  root_not_input _ _ _ := not_isIn_root
  vert_edge _ _ hv := F.vert_edge _ _ hv
  vert_unique _ _ _ h h' := F.vert_unique _ _ _ h h'
  vert_colour e j hv := by
    rw [← above_lift h1 hd e j]
    exact F.vert_colour _ _ hv
  vert_inputs e j e' hv hin := F.vert_inputs _ _ _ hv ((isIn_lift h1 hd).2 ⟨e', rfl, hin⟩)
  parent e he hne := by
    obtain ⟨e0, j, hv, hin⟩ := F.parent _ he (lift_ne_root _ _ _)
    by_cases h0 : e0 = rootT
    · subst h0
      have := F.vert_unique _ _ _ hV hv
      subst this
      obtain ⟨_, b, _, _, hb⟩ := hin
      rw [inp_root] at hb
      exact absurd (lift_inj hb).2 hne
    · obtain ⟨a', p, hp⟩ := F.root_split' hV e0 (F.vert_edge _ _ hv) h0
      have ha : a' = a := by
        obtain ⟨_, b, _, _, hb⟩ := hin
        have := congrFun hb i
        rw [lift_at] at this
        by_cases hj : i = j
        · rw [← hj, inp_at, hp] at this
          simp only [List.cons_append, List.cons.injEq] at this
          exact this.1.symm
        · rw [inp_ne _ _ _ hj, hp] at this
          simp only [List.cons.injEq] at this
          exact this.1.symm
      subst ha
      rw [lift_of_cons hp] at hin hv
      obtain ⟨e', he', hin'⟩ := (isIn_lift h1 hd).1 hin
      obtain ⟨-, rfl⟩ := lift_inj he'
      exact ⟨_, j, hv, hin'⟩
  parent_unique e e0 j e1 j' h0 h1' hin0 hin1 := by
    have := F.parent_unique _ _ _ _ _ h0 h1' ((isIn_lift h1 hd).2 ⟨e, rfl, hin0⟩)
      ((isIn_lift h1 hd).2 ⟨e, rfl, hin1⟩)
    exact ⟨(lift_inj this.1).2, this.2⟩
  leaves e he := by
    have := F.leaves _ he
    simp only [above_lift h1 hd] at this
    exact this
  leaves_all e hl := F.leaves_all _ (fun l => by rw [above_lift h1 hd]; exact hl l)

theorem exists_list {α : Type} : ∀ (n : Nat) (P : Nat → α → Prop), (∀ a, a < n → ∃ x, P a x) →
    ∃ xs : List α, xs.length = n ∧ ∀ a x, xs[a]? = some x → P a x := by
  intro n
  induction n with
  | zero => intro P _; exact ⟨[], rfl, fun a x h => by simp at h⟩
  | succ n ih =>
    intro P h
    obtain ⟨x0, h0⟩ := h 0 (by omega)
    obtain ⟨xs, hl, hx⟩ := ih (fun a x => P (a + 1) x) (fun a ha => h (a + 1) (by omega))
    refine ⟨x0 :: xs, by simp [hl], fun a x hax => ?_⟩
    cases a with
    | zero => simp at hax; subst hax; exact h0
    | succ a => simp at hax; exact hx a x hax

/-- Surjectivity: every tree model is the tree of a shuffle term. -/
theorem toTree_surj_aux : ∀ (n : Nat) (ts : List PT), PT.sizeL ts < n → ∀ F : ShTree ts,
    ∃ R, IsSh ts R ∧ (∀ e, EdgeOf R e ↔ F.E e) ∧ (∀ e j, VertOf R e j ↔ F.V e j) := by
  intro n
  induction n with
  | zero => intro ts h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro ts hn F
    by_cases hr : ∃ i, F.V rootT i
    · obtain ⟨i, hV⟩ := hr
      obtain ⟨ds, hds⟩ := F.vert_colour _ _ hV
      rw [above_root_eq] at hds
      have h1 : tr ts i = .node ds := Option.some.inj hds
      have hP : ∀ a, a < ds.length → ∃ R, IsSh (descend ts i a) R ∧
          (∀ e, EdgeOf R e ↔ F.E (lift i a e)) ∧ (∀ e j, VertOf R e j ↔ F.V (lift i a e) j) :=
        fun a ha => ih (descend ts i a) (by have := sizeL_descend (a := a) h1; omega)
          (F.restr hV h1 (List.getElem?_eq_getElem ha))
      obtain ⟨cs, hlen, hcs⟩ := exists_list ds.length _ hP
      have hsplit : ∀ e, F.E e → e ≠ rootT → ∃ a c e', cs[a]? = some c ∧ e = lift i a e' := by
        intro e he hne
        obtain ⟨a, p, hp⟩ := F.root_split' hV e he hne
        obtain ⟨u, hu⟩ := F.edge_valid e he i
        rw [h1, hp] at hu
        obtain ⟨d, hd, -⟩ := above_cons_some hu
        obtain ⟨c, hc⟩ := some_of_len hd hlen.symm
        exact ⟨a, c, _, hc, lift_of_cons hp⟩
      refine ⟨.node i cs, .node h1 hlen (fun a c hc => (hcs a c hc).1), fun e => ?_, fun e j => ?_⟩
      · constructor
        · intro h
          rcases edgeOf_node_iff.mp h with rfl | ⟨a, c, e', hc, h', rfl⟩
          · exact F.root_mem
          · exact ((hcs a c hc).2.1 e').1 h'
        · intro h
          by_cases hne : e = rootT
          · subst hne; exact .root
          · obtain ⟨a, c, e', hc, rfl⟩ := hsplit e h hne
            exact .up hc (((hcs a c hc).2.1 e').2 h)
      · constructor
        · intro h
          rcases vertOf_node_iff.mp h with ⟨rfl, rfl⟩ | ⟨a, c, e', hc, h', rfl⟩
          · exact hV
          · exact ((hcs a c hc).2.2 e' j).1 h'
        · intro h
          by_cases hne : e = rootT
          · subst hne
            have := F.vert_unique _ _ _ hV h
            subst this
            exact .root
          · obtain ⟨a, c, e', hc, rfl⟩ := hsplit e (F.vert_edge _ _ h) hne
            exact .up hc (((hcs a c hc).2.2 e' j).2 h)
    · have hl : ∀ l, tr ts l = .leaf := by
        intro l
        have := (F.leaves rootT F.root_mem).1 (fun i h => hr ⟨i, h⟩) l
        rw [above_root_eq] at this
        exact Option.some.inj this
      have hnv : ∀ e j, ¬ F.V e j := by
        intro e j h
        obtain ⟨ds, hds⟩ := F.vert_colour _ _ h
        rw [hl j] at hds
        cases (PT.above_leaf hds).2
      refine ⟨.leaf, .leaf hl, fun e => ?_, fun e j => ⟨fun h => (by cases h), fun h => absurd h (hnv e j)⟩⟩
      constructor
      · intro h
        rw [edgeOf_leaf_iff] at h
        subst h
        exact F.root_mem
      · intro h
        by_cases hne : e = rootT
        · subst hne; exact .root
        · obtain ⟨e0, j, hv, _⟩ := F.parent e h hne
          exact absurd hv (hnv e0 j)

/-! ## The bijection -/

structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- k-fold shuffles of `ts` as terms. -/
abbrev ShOf (ts : List PT) := {R : Sh // IsSh ts R}

def treeOf {ts : List PT} (R : ShOf ts) : ShTree ts := toTree ts R.1 R.2

theorem treeOf_injective {ts : List PT} {R R' : ShOf ts} (h : treeOf R = treeOf R') : R = R' := by
  apply Subtype.ext
  apply vertOf_inj R.2 R'.2
  intro e j
  exact Iff.of_eq (congrArg (fun F => F.V e j) h)

theorem treeOf_surjective {ts : List PT} (F : ShTree ts) : ∃ R : ShOf ts, treeOf R = F := by
  obtain ⟨R, hR, hE, hV⟩ := toTree_surj_aux _ ts (Nat.lt_succ_self _) F
  exact ⟨⟨R, hR⟩, ShTree.ext hE hV⟩

noncomputable def shOfTree {ts : List PT} (F : ShTree ts) : ShOf ts :=
  Classical.choose (treeOf_surjective F)

theorem treeOf_shOfTree {ts : List PT} (F : ShTree ts) : treeOf (shOfTree F) = F :=
  Classical.choose_spec (treeOf_surjective F)

theorem shOfTree_treeOf {ts : List PT} (R : ShOf ts) : shOfTree (treeOf R) = R :=
  treeOf_injective (treeOf_shOfTree (treeOf R))

/-- **Main theorem.** For every list `ts = [S_1, …, S_k]` of trees, the k-fold
shuffles as terms (`IsSh ts R`) are in bijection with the k-fold shuffles as
trees whose edges are k-tuples of edges (`ShTree ts`). -/
noncomputable def bijection (ts : List PT) : Bij (ShOf ts) (ShTree ts) where
  toFun := treeOf
  invFun := shOfTree
  left_inv := shOfTree_treeOf
  right_inv := treeOf_shOfTree

/-- k = 2: shuffles of `S` and `T`. An edge `e` is the pair `(e 0, e 1)`
(`e l = []` for `l ≥ 2`, `ShTree.coord_out`); a vertex of colour 0 is white,
`v ⊗ x`, and one of colour 1 is black, `a ⊗ w` (`colour_two`). -/
noncomputable def bijection2 (S T : PT) : Bij (ShOf [S, T]) (ShTree [S, T]) := bijection [S, T]

theorem colour_two {S T : PT} (F : ShTree [S, T]) {e : Tup} {i : Nat} (hv : F.V e i) :
    i = 0 ∨ i = 1 := by
  have := F.colour_lt hv
  simp at this
  omega

end TreeModel
