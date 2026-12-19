/-!
# Counting shuffles of trees, checked in Lean 4 (core only, no Mathlib)

A tree is represented by its vertex poset: `node cs` is a vertex whose
children `cs` are the subtrees sitting on its input edges. Bare leaf edges
are omitted because they never change the number of shuffles. The unit tree
η (no vertex) only occurs as a top-level argument and is `Option.none`.

`sh` is the recursion of Hoffbeck–Moerdijk, Prop. 3.1 (thesis, Prop. 4.4):
  sh(η, T) = sh(S, η) = 1
  sh(C_m[S_1..S_m], C_n[T_1..T_n]) = ∏ sh(S_i, T) + ∏ sh(S, T_j)

Checked here:
* `sh_comm`   : sh S T = sh T S
* `sh_L_L`    : sh(L_{n+1}, L_{m+1}) = C(n+m+2, n+1)   (linear trees)
* `sh_St_St`  : sh(St_a, St_b) = (1+2^b)^a + (1+2^a)^b   (stars)
* `sh_d`      : sh(S, L_1) = 1 + ∏ sh(S_i, L_1)  (root-containing subtrees)
* the thesis examples 6 and 296, and Hoffbeck–Moerdijk's 14, by evaluation.
-/

inductive Tree where
  | node : List Tree → Tree
deriving Repr

namespace Tree

mutual
def size : Tree → Nat
  | node cs => 1 + sizeList cs
def sizeList : List Tree → Nat
  | [] => 0
  | c :: cs => size c + sizeList cs
end

theorem sizeList_ge_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size ≤ sizeList cs := by
  induction cs with
  | nil => cases h
  | cons d ds ih =>
    simp [sizeList]
    cases h with
    | head => omega
    | tail _ h' => have := ih h'; omega

theorem size_lt_of_mem {c : Tree} {cs : List Tree} (h : c ∈ cs) :
    c.size < (node cs).size := by
  have := sizeList_ge_of_mem h
  simp [size]; omega

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

/-- Number of shuffles of two trees with at least one vertex each. -/
def sh (S T : Tree) : Nat :=
  match S, T with
  | node ss, node ts =>
    prodList (ss.attach.map fun ⟨s, _⟩ => sh s (node ts)) +
    prodList (ts.attach.map fun ⟨t, _⟩ => sh (node ss) t)
termination_by S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-- Number of shuffles, with the unit tree η allowed as an argument. -/
def sh? : Option Tree → Option Tree → Nat
  | none, _ => 1
  | _, none => 1
  | some S, some T => sh S T

theorem sh_unfold (ss ts : List Tree) :
    sh (node ss) (node ts) =
      prodList (ss.attach.map fun ⟨s, _⟩ => sh s (node ts)) +
      prodList (ts.attach.map fun ⟨t, _⟩ => sh (node ss) t) := by
  rw [sh]

theorem prodList_attach_map (l : List Tree) (f : Tree → Nat) :
    prodList (l.attach.map fun x => f x.1) = prodList (l.map f) := by
  have : (l.attach.map fun x => f x.1) = (l.attach.map Subtype.val).map f := by
    rw [List.map_map]; rfl
  rw [this, List.attach_map_subtype_val]

/-- The recursion without membership proofs. -/
theorem sh_eq (ss ts : List Tree) :
    sh (node ss) (node ts) =
      prodList (ss.map fun s => sh s (node ts)) +
      prodList (ts.map fun t => sh (node ss) t) := by
  rw [sh_unfold]
  rw [prodList_attach_map ss (fun s => sh s (node ts)),
      prodList_attach_map ts (fun t => sh (node ss) t)]

theorem prodList_map_congr {l : List Tree} {f g : Tree → Nat}
    (h : ∀ a ∈ l, f a = g a) : prodList (l.map f) = prodList (l.map g) := by
  rw [List.map_congr_left h]

/-! ## Symmetry -/

theorem sh_comm_aux (n : Nat) : ∀ S T : Tree, S.size + T.size = n → sh S T = sh T S := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S T hn
    cases S with
    | node ss =>
      cases T with
      | node ts =>
        rw [sh_eq, sh_eq, Nat.add_comm]
        have h1 : prodList (ts.map fun t => sh (node ss) t) =
                  prodList (ts.map fun t => sh t (node ss)) := by
          apply prodList_map_congr
          intro t ht
          have := size_lt_of_mem ht
          exact ih _ (by omega) _ _ rfl
        have h2 : prodList (ss.map fun s => sh s (node ts)) =
                  prodList (ss.map fun s => sh (node ts) s) := by
          apply prodList_map_congr
          intro s hs
          have := size_lt_of_mem hs
          exact ih _ (by omega) _ _ rfl
        rw [h1, h2]

theorem sh_comm (S T : Tree) : sh S T = sh T S := sh_comm_aux _ S T rfl

/-! ## sh(S, L_1) counts root-containing subtrees -/

theorem sh_d (ss : List Tree) :
    sh (node ss) (node []) = prodList (ss.map fun s => sh s (node [])) + 1 := by
  rw [sh_eq]; rfl

/-! ## Linear trees: sh(L_n, L_m) is a binomial coefficient -/

/-- The linear tree with `n+1` vertices. -/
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

theorem sh_stump_L (m : Nat) : sh (node []) (L m) = m + 2 := by
  induction m with
  | zero => show sh (node []) (node []) = 2; rw [sh_eq]; rfl
  | succ m ih =>
    show sh (node []) (node [L m]) = m + 3
    rw [sh_eq]
    simp only [List.map, prodList, Nat.mul_one]
    rw [ih]; omega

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

/-! ## Stars: sh(St_a, St_b) = (1 + 2^b)^a + (1 + 2^a)^b -/

/-- A root vertex with `m` corollas on top of it. -/
def St (m : Nat) : Tree := node (List.replicate m (node []))

theorem prodList_replicate (m x : Nat) : prodList (List.replicate m x) = x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate, prodList, ih, Nat.pow_succ, Nat.mul_comm]

theorem sh_stump_St (b : Nat) : sh (node []) (St b) = 1 + 2 ^ b := by
  show sh (node []) (node (List.replicate b (node []))) = 1 + 2 ^ b
  rw [sh_eq]
  simp only [List.map_nil, prodList, List.map_replicate]
  rw [prodList_replicate, sh_eq]; rfl

theorem sh_St_St (a b : Nat) : sh (St a) (St b) = (1 + 2 ^ b) ^ a + (1 + 2 ^ a) ^ b := by
  show sh (node (List.replicate a (node []))) (node (List.replicate b (node []))) = _
  rw [sh_eq]
  simp only [List.map_replicate]
  rw [prodList_replicate, prodList_replicate]
  show (sh (node []) (St b)) ^ a + (sh (St a) (node [])) ^ b = _
  rw [sh_stump_St, sh_comm (St a) (node []), sh_stump_St]

/-! ## The thesis examples, by computation -/

/-- README example: `0W(b;a)|1W(d;b)` against `0B(b,c;a)|1B(d;c)`. -/
example : sh (node [node []]) (node [node []]) = 6 := by native_decide

/-- Annex example: 296 shuffles. -/
example : sh (node [node [], node []]) (node [node [node []], node [node []]]) = 296 := by
  native_decide

/-- Hoffbeck–Moerdijk Example 1.6: 14 shuffles. -/
example : sh (node [node [], node []]) (node [node []]) = 14 := by native_decide

/-- Linear trees with 4 vertices each: C(8,4) = 70. -/
example : sh (L 3) (L 3) = 70 := by native_decide

end Tree
