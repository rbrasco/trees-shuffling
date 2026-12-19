/-!
# Coarse statistics do not determine the number of shuffles (Lean 4 core, no Mathlib)

Self-contained companion to `ShuffleFamilies.lean` (same conventions: a tree
is its vertex poset, `node cs` a vertex with children `cs`, bare leaf edges
omitted; `sh`, `d`, `L`, `St`, `C` copied verbatim).

Statistics: `size` (= n, number of vertices), `width` (= w, number of maximal
vertices), `height` (= h, vertices on a longest root-to-top path), `d` (number
of ideals of `V(S)`, = sh(S, L_0)). Here `L m` has `m+1` vertices, so `L 1` is
the paper's 2-vertex chain L_2.

`rep k A` is a root carrying `k` copies of `A`.

Proved here:
* `sh_rep_L`   sh(rep k A, L_m) = 1 + Σ_{j ≤ m} sh(A, L_j)^k,
* `sh_rep_L1`  sh(rep k A, L_1) = 1 + d(A)^k + sh(A, L_1)^k,
* `size_rep`, `width_rep`, `height_rep`, `d_rep`: the statistics of `rep k A`
  depend only on `k` and the statistics of `A` (`stats_rep_congr`, `height_rep_congr`),
* the gadgets `P = [St_2, St_2]`, `Q = [[C, C, C, L_1]]` (n = 7, w = 4, d = 26,
  sh(·, L_1) = 222 resp. 213) and `P' = [St_2, L_2]`, `Q' = [C, [L_1, L_1]]`
  (n = 7, h = 4, w = 3, d = 21, sh(·, L_1) = 161 resp. 159),
* `sh_rep_P`, `sh_rep_Q`, `sh_rep_P'`, `sh_rep_Q'`: closed forms,
* `ratio_PQ_pow`   222^k · sh(Q_k, L_1) ≤ 3 · 213^k · sh(P_k, L_1),
  `ratio_PQ_lin`   (213 + 9k) · sh(Q_k, L_1) ≤ 639 · sh(P_k, L_1), and the
  analogues `ratio_PQ'_pow`, `ratio_PQ'_lin` (with 161, 159, 477, 2k),
* `no_coarse_formula`: for every `c` there are trees S, T, S', T' with the
  same six statistics n, w, d of both trees and `c · sh(S', T') < sh(S, T)`;
  `no_coarse_formula_h`: the same with the eight statistics n, h, w, d,
* `no_coarse_approx`: hence no `F` of the six statistics satisfies
  `a·F ≤ q·sh ≤ b·F` with `a, q > 0` (i.e. `c₁F ≤ sh ≤ c₂F`, rational `c₁ > 0`).

Nothing is admitted; `native_decide` appears only in examples.
-/

namespace ShuffleCoarse

set_option linter.unusedSimpArgs false

inductive Tree where
  | node : List Tree → Tree
deriving Repr

namespace Tree

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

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

theorem sumList_append (a b : List Nat) : sumList (a ++ b) = sumList a + sumList b := by
  induction a with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih]; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have : c.size ≤ sumList (cs.map size) :=
    le_sumList_of_mem (List.mem_map.mpr ⟨c, h, rfl⟩)
  simp only [size]; omega

/-- The recursion of Hoffbeck–Moerdijk Prop. 3.1 (thesis Prop. 4.4). -/
def sh : Tree → Tree → Nat
  | node ss, node ts =>
    prodList (ss.map fun s => sh s (node ts)) + prodList (ts.map fun t => sh (node ss) t)
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

theorem prodList_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : prodList (l.map f) = prodList (l.map g) := by
  rw [List.map_congr_left h]

theorem prodList_replicate (m x : Nat) : prodList (List.replicate m x) = x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, prodList, ih, Nat.pow_succ, Nat.mul_comm]

/-- The corolla / single vertex. -/
def C : Tree := node []

/-- The linear tree with `n+1` vertices. -/
def L : Nat → Tree
  | 0 => node []
  | n + 1 => node [L n]

/-- The star: a root with `m` vertices above it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

/-- Number of ideals of `V(S)` (∅ together with the root-containing subtrees). -/
def d : Tree → Nat
  | node cs => 1 + prodList (cs.map d)

/-- **sh(S, C) = d(S).** -/
theorem sh_C : ∀ S : Tree, sh S (node []) = d S
  | node cs => by
    rw [sh.eq_1, d]
    simp only [List.map_nil, prodList]
    rw [Nat.add_comm]
    congr 1
    exact prodList_map_congr fun s hs => sh_C s
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›)
  all_goals omega

/-- **sh(C, S) = d(S).** -/
theorem sh_C' : ∀ S : Tree, sh (node []) S = d S
  | node cs => by
    rw [sh.eq_1, d]
    simp only [List.map_nil, prodList]
    congr 1
    exact prodList_map_congr fun s hs => sh_C' s
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  all_goals (have := size_lt_of_mem ‹_›)
  all_goals omega

theorem d_C : d (node []) = 2 := by rw [d]; rfl

theorem d_L (n : Nat) : d (L n) = n + 2 := by
  induction n with
  | zero => exact d_C
  | succ n ih =>
    show d (node [L n]) = n + 3
    rw [d]; simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, ih]; omega

/-! ## New statistics: width and height -/

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

/-- Number of maximal vertices of `V(S)`. -/
def width : Tree → Nat
  | node [] => 1
  | node (c :: cs) => width c + sumList (cs.map width)

/-- Number of vertices of a longest chain from the root. -/
def height : Tree → Nat
  | node cs => 1 + maxList (cs.map height)

/-- A root carrying `k` copies of `A`. -/
def rep (k : Nat) (A : Tree) : Tree := node (List.replicate k A)

theorem sumList_replicate (k x : Nat) : sumList (List.replicate k x) = k * x := by
  induction k with
  | zero => simp [sumList]
  | succ k ih => simp [List.replicate, sumList, ih, Nat.succ_mul]; omega

theorem maxList_replicate_succ (k x : Nat) : maxList (List.replicate (k + 1) x) = x := by
  induction k with
  | zero => simp [List.replicate, maxList]
  | succ k ih =>
    rw [List.replicate_succ, maxList, ih]; exact Nat.max_self x

/-! ## Statistics of `rep k A` -/

theorem size_rep (k : Nat) (A : Tree) : (rep k A).size = 1 + k * A.size := by
  rw [rep, size, List.map_replicate, sumList_replicate]

theorem width_rep (k : Nat) (A : Tree) : width (rep (k + 1) A) = (k + 1) * width A := by
  rw [rep, List.replicate_succ, width, List.map_replicate, sumList_replicate, Nat.succ_mul]
  omega

theorem height_rep (k : Nat) (A : Tree) : height (rep (k + 1) A) = 1 + height A := by
  rw [rep, height, List.map_replicate, maxList_replicate_succ]

theorem d_rep (k : Nat) (A : Tree) : d (rep k A) = 1 + d A ^ k := by
  rw [rep, d, List.map_replicate, prodList_replicate]

theorem width_rep_congr {A B : Tree} (h : width A = width B) (k : Nat) :
    width (rep k A) = width (rep k B) := by
  cases k with
  | zero => rfl
  | succ k => rw [width_rep, width_rep, h]

theorem height_rep_congr {A B : Tree} (h : height A = height B) (k : Nat) :
    height (rep k A) = height (rep k B) := by
  cases k with
  | zero => rfl
  | succ k => rw [height_rep, height_rep, h]

/-- If `A` and `B` have the same `n`, `w`, `d`, so do `rep k A` and `rep k B`. -/
theorem stats_rep_congr {A B : Tree} (hn : A.size = B.size) (hw : width A = width B)
    (hd : d A = d B) (k : Nat) :
    (rep k A).size = (rep k B).size ∧ width (rep k A) = width (rep k B) ∧
      d (rep k A) = d (rep k B) := by
  refine ⟨?_, width_rep_congr hw k, ?_⟩
  · rw [size_rep, size_rep, hn]
  · rw [d_rep, d_rep, hd]

/-! ## Shuffles of `rep k A` with a linear tree -/

/-- One step of the recursion against `L (m+1) = node [L m]`. -/
theorem sh_node_L_succ (cs : List Tree) (m : Nat) :
    sh (node cs) (L (m + 1)) =
      prodList (cs.map fun c => sh c (L (m + 1))) + sh (node cs) (L m) := by
  show sh (node cs) (node [L m]) = _
  rw [sh.eq_1]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rfl

/-- **sh(rep k A, L_m) = 1 + Σ_{j ≤ m} sh(A, L_j)^k.** -/
theorem sh_rep_L (k : Nat) (A : Tree) : ∀ m : Nat,
    sh (rep k A) (L m) = 1 + sumList ((List.range (m + 1)).map fun j => sh A (L j) ^ k)
  | 0 => by
    show sh (rep k A) (node []) = _
    rw [sh_C, d_rep, ← sh_C A]
    simp [sumList, L]
  | m + 1 => by
    rw [rep, sh_node_L_succ, ← rep, sh_rep_L k A m, List.map_replicate, prodList_replicate,
      List.range_succ (n := m + 1), List.map_append, sumList_append]
    simp [sumList]; omega

/-- **sh(rep k A, L_1) = 1 + d(A)^k + sh(A, L_1)^k.** -/
theorem sh_rep_L1 (k : Nat) (A : Tree) :
    sh (rep k A) (L 1) = 1 + d A ^ k + sh A (L 1) ^ k := by
  rw [sh_rep_L]
  simp [List.range_succ, sumList, L, sh_C]
  omega

/-- `sh(node cs, L_1) = ∏ sh(c, L_1) + d(node cs)`. -/
theorem sh_L1 (cs : List Tree) :
    sh (node cs) (L 1) = prodList (cs.map fun c => sh c (L 1)) + d (node cs) := by
  rw [sh_node_L_succ, show L 0 = node [] from rfl, sh_C]

/-! ## The gadgets -/

/-- Two cherries on a root. -/
def P : Tree := node [St 2, St 2]
/-- A vertex below a root carrying three vertices and a 2-chain. -/
def Q : Tree := node [node [C, C, C, L 1]]
/-- A cherry and a 3-chain on a root. -/
def P' : Tree := node [St 2, L 2]
/-- A vertex and a root with two 2-chains, on a root. -/
def Q' : Tree := node [C, node [L 1, L 1]]

theorem stats_P : P.size = 7 ∧ width P = 4 ∧ d P = 26 ∧ height P = 3 := by
  simp [P, St, C, L, size, width, height, d, sumList, prodList, maxList, List.replicate]
theorem stats_Q : Q.size = 7 ∧ width Q = 4 ∧ d Q = 26 ∧ height Q = 4 := by
  simp [Q, St, C, L, size, width, height, d, sumList, prodList, maxList, List.replicate]
theorem stats_P' : P'.size = 7 ∧ width P' = 3 ∧ d P' = 21 ∧ height P' = 4 := by
  simp [P', St, C, L, size, width, height, d, sumList, prodList, maxList, List.replicate]
theorem stats_Q' : Q'.size = 7 ∧ width Q' = 3 ∧ d Q' = 21 ∧ height Q' = 4 := by
  simp [Q', St, C, L, size, width, height, d, sumList, prodList, maxList, List.replicate]

theorem sh_C_L1 : sh C (L 1) = 3 := by rw [C, sh_C', d_L]

theorem sh_L1_L1 : sh (L 1) (L 1) = 6 := by
  show sh (node [L 0]) (L 1) = 6
  rw [sh_L1]
  simp [prodList, L, sh_C', d]

theorem sh_St2_L1 : sh (St 2) (L 1) = 14 := by
  rw [St, sh_L1]
  simp [prodList, List.replicate, sh_C', d_L, d]

theorem sh_P_L1 : sh P (L 1) = 222 := by
  rw [P, sh_L1]
  simp only [List.map_cons, List.map_nil, prodList, sh_St2_L1]
  rw [← P, stats_P.2.2.1]

theorem sh_Q_L1 : sh Q (L 1) = 213 := by
  rw [Q, sh_L1]
  simp only [List.map_cons, List.map_nil, prodList]
  rw [sh_L1]
  simp only [List.map_cons, List.map_nil, prodList, sh_C_L1, sh_L1_L1]
  simp [C, L, d, prodList]

theorem sh_P'_L1 : sh P' (L 1) = 161 := by
  rw [P', sh_L1]
  simp only [List.map_cons, List.map_nil, prodList, sh_St2_L1]
  rw [show L 2 = node [L 1] from rfl, sh_L1]
  simp only [List.map_cons, List.map_nil, prodList, sh_L1_L1]
  simp [St, C, L, d, prodList, List.replicate]

theorem sh_Q'_L1 : sh Q' (L 1) = 159 := by
  rw [Q', sh_L1]
  simp only [List.map_cons, List.map_nil, prodList, sh_C_L1]
  rw [sh_L1]
  simp only [List.map_cons, List.map_nil, prodList, sh_L1_L1]
  simp [C, L, d, prodList]

/-! ## Closed forms on the families -/

theorem sh_rep_P (k : Nat) : sh (rep k P) (L 1) = 1 + 26 ^ k + 222 ^ k := by
  rw [sh_rep_L1, sh_P_L1, stats_P.2.2.1]

theorem sh_rep_Q (k : Nat) : sh (rep k Q) (L 1) = 1 + 26 ^ k + 213 ^ k := by
  rw [sh_rep_L1, sh_Q_L1, stats_Q.2.2.1]

theorem sh_rep_P' (k : Nat) : sh (rep k P') (L 1) = 1 + 21 ^ k + 161 ^ k := by
  rw [sh_rep_L1, sh_P'_L1, stats_P'.2.2.1]

theorem sh_rep_Q' (k : Nat) : sh (rep k Q') (L 1) = 1 + 21 ^ k + 159 ^ k := by
  rw [sh_rep_L1, sh_Q'_L1, stats_Q'.2.2.1]

/-- Same statistics `(n, w, d)` for all `k`, and `h` too for `P'`, `Q'`. -/
theorem stats_rep_PQ (k : Nat) :
    (rep k P).size = (rep k Q).size ∧ width (rep k P) = width (rep k Q) ∧
      d (rep k P) = d (rep k Q) :=
  stats_rep_congr (by rw [stats_P.1, stats_Q.1]) (by rw [stats_P.2.1, stats_Q.2.1])
    (by rw [stats_P.2.2.1, stats_Q.2.2.1]) k

theorem stats_rep_PQ' (k : Nat) :
    (rep k P').size = (rep k Q').size ∧ width (rep k P') = width (rep k Q') ∧
      d (rep k P') = d (rep k Q') ∧ height (rep k P') = height (rep k Q') :=
  have h := stats_rep_congr (A := P') (B := Q') (by rw [stats_P'.1, stats_Q'.1])
    (by rw [stats_P'.2.1, stats_Q'.2.1]) (by rw [stats_P'.2.2.1, stats_Q'.2.2.1]) k
  ⟨h.1, h.2.1, h.2.2, height_rep_congr (by rw [stats_P'.2.2.2, stats_Q'.2.2.2]) k⟩

/-! ## The ratio is unbounded -/

/-- Bernoulli: `a^k (a + b k) ≤ a (a+b)^k`. -/
theorem bernoulli (a b : Nat) : ∀ k : Nat, a ^ k * (a + b * k) ≤ a * (a + b) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli a b k
    have hp : a ^ k ≤ (a + b) ^ k := Nat.pow_le_pow_left (Nat.le_add_right a b) k
    have e1 : a ^ (k + 1) * (a + b * (k + 1)) = a * (a ^ k * (a + b * k)) + a * b * a ^ k := by
      rw [Nat.pow_succ, Nat.mul_add b k 1, Nat.mul_one, ← Nat.add_assoc, Nat.mul_add,
        Nat.mul_comm (a ^ k) a, Nat.mul_assoc a (a ^ k) (a + b * k), Nat.mul_assoc a (a ^ k) b,
        Nat.mul_assoc a b (a ^ k), Nat.mul_comm (a ^ k) b]
    have e2 : a * (a + b) ^ (k + 1) = a * (a * (a + b) ^ k) + a * b * (a + b) ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm ((a + b) ^ k) (a + b), Nat.add_mul, Nat.mul_add,
        Nat.mul_assoc a b]
    rw [e1, e2]
    exact Nat.add_le_add (Nat.mul_le_mul_left a ih) (Nat.mul_le_mul_left (a * b) hp)

/-- Abstract form: if `x = 1 + D^k + a^k`, `y = 1 + D^k + b^k` with `D ≤ b ≤ a`, then
`a^k y ≤ 3 b^k x`. -/
theorem ratio_pow {a b D : Nat} (hDb : D ≤ b) (hb : 0 < b) (k : Nat) :
    a ^ k * (1 + D ^ k + b ^ k) ≤ 3 * b ^ k * (1 + D ^ k + a ^ k) := by
  have h1 : 1 ≤ b ^ k := Nat.pow_pos hb
  have h2 : D ^ k ≤ b ^ k := Nat.pow_le_pow_left hDb k
  have : 1 + D ^ k + b ^ k ≤ 3 * b ^ k := by omega
  calc a ^ k * (1 + D ^ k + b ^ k) ≤ a ^ k * (3 * b ^ k) := Nat.mul_le_mul_left _ this
    _ = 3 * b ^ k * a ^ k := by rw [Nat.mul_comm]
    _ ≤ 3 * b ^ k * (1 + D ^ k + a ^ k) := Nat.mul_le_mul_left _ (by omega)

/-- Abstract form, linear version: `(b + e k) y ≤ 3 b x` when `a = b + e`. -/
theorem ratio_lin {b e D : Nat} (hDb : D ≤ b) (hb : 0 < b) (k : Nat) :
    (b + e * k) * (1 + D ^ k + b ^ k) ≤ 3 * b * (1 + D ^ k + (b + e) ^ k) := by
  have h1 : 1 ≤ b ^ k := Nat.pow_pos hb
  have h2 : D ^ k ≤ b ^ k := Nat.pow_le_pow_left hDb k
  have : 1 + D ^ k + b ^ k ≤ 3 * b ^ k := by omega
  have hB := bernoulli b e k
  calc (b + e * k) * (1 + D ^ k + b ^ k) ≤ (b + e * k) * (3 * b ^ k) := Nat.mul_le_mul_left _ this
    _ = 3 * (b ^ k * (b + e * k)) := by rw [Nat.mul_comm, Nat.mul_assoc]
    _ ≤ 3 * (b * (b + e) ^ k) := Nat.mul_le_mul_left 3 hB
    _ = 3 * b * (b + e) ^ k := by rw [Nat.mul_assoc]
    _ ≤ 3 * b * (1 + D ^ k + (b + e) ^ k) := Nat.mul_le_mul_left _ (by omega)

/-- **222^k · sh(Q_k, L_1) ≤ 3 · 213^k · sh(P_k, L_1).** -/
theorem ratio_PQ_pow (k : Nat) :
    222 ^ k * sh (rep k Q) (L 1) ≤ 3 * 213 ^ k * sh (rep k P) (L 1) := by
  rw [sh_rep_P, sh_rep_Q]; exact ratio_pow (by decide) (by decide) k

/-- **(213 + 9k) · sh(Q_k, L_1) ≤ 639 · sh(P_k, L_1).** -/
theorem ratio_PQ_lin (k : Nat) :
    (213 + 9 * k) * sh (rep k Q) (L 1) ≤ 639 * sh (rep k P) (L 1) := by
  rw [sh_rep_P, sh_rep_Q]; exact ratio_lin (e := 9) (by decide) (by decide) k

theorem ratio_PQ'_pow (k : Nat) :
    161 ^ k * sh (rep k Q') (L 1) ≤ 3 * 159 ^ k * sh (rep k P') (L 1) := by
  rw [sh_rep_P', sh_rep_Q']; exact ratio_pow (by decide) (by decide) k

theorem ratio_PQ'_lin (k : Nat) :
    (159 + 2 * k) * sh (rep k Q') (L 1) ≤ 477 * sh (rep k P') (L 1) := by
  rw [sh_rep_P', sh_rep_Q']; exact ratio_lin (e := 2) (by decide) (by decide) k

/-- Unboundedness from the linear bound. -/
theorem unbounded_of_lin {x y b e : Nat} (c : Nat) (hy : 0 < y) (he : 0 < e)
    (h : (b + e * (3 * b * c)) * y ≤ 3 * b * x) (hb : 0 < b) : c * y < x := by
  have key : 3 * b * (c * y) < 3 * b * x := by
    calc 3 * b * (c * y) = (3 * b * c) * y := (Nat.mul_assoc (3 * b) c y).symm
      _ ≤ (e * (3 * b * c)) * y := Nat.mul_le_mul_right y (Nat.le_mul_of_pos_left _ he)
      _ < (b + e * (3 * b * c)) * y := by
            rw [Nat.add_mul]
            have := Nat.mul_pos hb hy
            omega
      _ ≤ 3 * b * x := h
  exact Nat.lt_of_mul_lt_mul_left key

/-- **No function of the six statistics `n, w, d` (of `S` and of `T`) determines
`sh(S, T)` up to a bounded factor**: for every `c` there are pairs with the same
statistics and `c · sh(S', T') < sh(S, T)`. -/
theorem no_coarse_formula (c : Nat) : ∃ S T S' T' : Tree,
    S.size = S'.size ∧ T.size = T'.size ∧ width S = width S' ∧ width T = width T' ∧
    d S = d S' ∧ d T = d T' ∧ c * sh S' T' < sh S T := by
  refine ⟨rep (639 * c) P, L 1, rep (639 * c) Q, L 1, (stats_rep_PQ _).1, rfl,
    (stats_rep_PQ _).2.1, rfl, (stats_rep_PQ _).2.2, rfl, ?_⟩
  have h := ratio_PQ_lin (639 * c)
  have hy : 0 < sh (rep (639 * c) Q) (L 1) := by
    rw [sh_rep_Q, Nat.add_assoc]; exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  refine unbounded_of_lin (b := 213) (e := 9) c hy (by decide) ?_ (by decide)
  have : 213 + 9 * (639 * c) = 213 + 9 * (3 * 213 * c) := by omega
  rw [← this]; simpa using h

/-- **The same with the eight statistics `n, h, w, d`.** -/
theorem no_coarse_formula_h (c : Nat) : ∃ S T S' T' : Tree,
    S.size = S'.size ∧ T.size = T'.size ∧ height S = height S' ∧ height T = height T' ∧
    width S = width S' ∧ width T = width T' ∧ d S = d S' ∧ d T = d T' ∧
    c * sh S' T' < sh S T := by
  have hs := stats_rep_PQ' (477 * c)
  refine ⟨rep (477 * c) P', L 1, rep (477 * c) Q', L 1, hs.1, rfl, hs.2.2.2, rfl,
    hs.2.1, rfl, hs.2.2.1, rfl, ?_⟩
  have h := ratio_PQ'_lin (477 * c)
  have hy : 0 < sh (rep (477 * c) Q') (L 1) := by
    rw [sh_rep_Q', Nat.add_assoc]; exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
  refine unbounded_of_lin (b := 159) (e := 2) c hy (by decide) ?_ (by decide)
  have : 159 + 2 * (477 * c) = 159 + 2 * (3 * 159 * c) := by omega
  rw [← this]; simpa using h

/-- **No `F` of the six statistics with `c₁ F ≤ sh ≤ c₂ F`** (constants written as
`c₁ = a/q`, `c₂ = b/q` with `a, q > 0`; `F` with natural values). -/
theorem no_coarse_approx (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (a b q : Nat)
    (ha : 0 < a) (hq : 0 < q) :
    ¬ ∀ S T : Tree,
      a * F S.size T.size (width S) (width T) (d S) (d T) ≤ q * sh S T ∧
      q * sh S T ≤ b * F S.size T.size (width S) (width T) (d S) (d T) := by
  intro H
  obtain ⟨S, T, S', T', h1, h2, h3, h4, h5, h6, hlt⟩ := no_coarse_formula b
  have u := (H S T).2
  have l := (H S' T').1
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at l
  generalize F S.size T.size (width S) (width T) (d S) (d T) = f at u l
  have k : q * (a * sh S T) ≤ q * (b * sh S' T') := by
    calc q * (a * sh S T) = a * (q * sh S T) := by
            rw [← Nat.mul_assoc, Nat.mul_comm q a, Nat.mul_assoc]
      _ ≤ a * (b * f) := Nat.mul_le_mul_left a u
      _ = b * (a * f) := by rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]
      _ ≤ b * (q * sh S' T') := Nat.mul_le_mul_left b l
      _ = q * (b * sh S' T') := by rw [← Nat.mul_assoc, Nat.mul_comm b q, Nat.mul_assoc]
  have k' := Nat.le_of_mul_le_mul_left k hq
  have : sh S T ≤ a * sh S T := Nat.le_mul_of_pos_left _ ha
  omega

/-! ## Examples (evaluated) -/

example : sh (rep 3 P) (L 1) = 1 + 26 ^ 3 + 222 ^ 3 := by native_decide
example : sh (rep 3 Q) (L 1) = 1 + 26 ^ 3 + 213 ^ 3 := by native_decide
example : sh P (L 1) = 222 ∧ sh Q (L 1) = 213 ∧ sh P' (L 1) = 161 ∧ sh Q' (L 1) = 159 := by
  native_decide
example : sh (rep 2 P) (L 3) = 1 + sumList ((List.range 4).map fun j => sh P (L j) ^ 2) := by
  native_decide

end Tree
end ShuffleCoarse
