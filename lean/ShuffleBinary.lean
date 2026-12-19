/-!
# Shuffles of complete binary trees (Lean 4 core, no Mathlib)

Self-contained companion to `ShuffleFamilies.lean` and `ShuffleTheorems.lean`
(same conventions: a tree is its vertex poset, `node cs` a vertex with
children `cs`, bare leaf edges omitted; `sh` is the same recursion, copied
verbatim, and so are `B`, `beta`, `sh_B_B` and `sh_le_two_pow`).

## Indexing

In Lean `B 0 = node []` is a single vertex and `B (p+1) = node [B p, B p]`,
so `B p` has `2^(p+1) - 1` vertices (`size_B`). The paper indexes so that its
`B_P` has `2^P - 1` vertices and `B_0 = η`, with `β(0,Q) = β(P,0) = 1`.
Hence `beta p q` (Lean) is the paper's `β(p+1, q+1)`. `betaη` is the paper's
β, including the η boundary: `betaη (p+1) (q+1) = beta p q` (`betaη_succ_succ'`)
and `betaη` satisfies the paper's recursion everywhere (`betaη_rec`).
All theorems below are in the Lean indexing unless their name contains `η`.

## Proved here
* `beta_rec`, `beta_zero_succ`, `beta_succ_zero`, `beta_zero_zero`: the
  recursion β(p+1,q+1) = β(p,q+1)² + β(p+1,q)², β(0,q+1) = β(0,q)² + 1,
  β(p+1,0) = β(p,0)² + 1, β(0,0) = 2; `betaη_rec` (paper form, η boundary 1),
* `beta_symm`               β(p,q) = β(q,p),
* `beta_le_two_mul_max_sq`  β(p+1,q+1) ≤ 2·max(β(p,q+1), β(p+1,q))²,
* `beta_sq_le_succ_right`, `beta_sq_le_succ_left`   β(p,q)² ≤ β(p,q+1), β(p+1,q),
  hence `beta_mono` (monotone in both arguments),
* `beta_diag_mono`          β(p,p)⁴ ≤ β(p+1,p+1), and the sharper
  `beta_diag_succ` β(p+1,p+1) = 2·β(p,p+1)², `two_mul_pow_four_le_beta_diag`
  2·β(p,p)⁴ ≤ β(p+1,p+1),
* `beta_le_two_pow`         β(p,q) ≤ 2^(|B_p|·|B_q|) = 2^((2^(p+1)-1)(2^(q+1)-1))
  (`beta_le_two_pow'`),
* the constant `c = lim log₂ β(p,p) / 4^(p+1)` (paper: `lim log₂ β(P,P)/4^P`):
  `diag_lower` (2·β(p,p)³)^(4^m) ≤ 2·β(p+m,p+m)³, so (log₂β(p,p) + 1/3)/4^(p+1)
  is nondecreasing; `antidiag_upper` if 2β ≤ Y on the antidiagonal p+q = n then
  2β ≤ Y^(2^m) on the antidiagonal n+m (from `beta_le_two_mul_max_sq`), so
  (log₂ max_{p+q=n} β + 1)/2^(n+2) is nonincreasing. Together they show that
  the limit exists, and with the kernel-checked certificates at p₀ = 11
  (`cert_lower`, `cert_upper`, k = 6509490 = ⌊log₂ β(11,11)⌋):
  `c_lower`  2^((3k+1)·4^m) ≤ 2·β(11+m,11+m)³,
  `c_upper`  2·β(11+m,11+m) ≤ 2^((k+2)·4^m),   for every m, i.e.
      (k + 1/3)/4^12 = 0.38799585898… ≤ c ≤ (k+2)/4^12 = 0.38799595832…,
  and `betaη_enclosure`, the same with the paper's index 12+m.

The certificates are checked by `decide +kernel` (kernel GMP arithmetic on the
computable antidiagonals `diag n`, proved equal to `beta` in `diag_eq`); no
`native_decide`. Nothing is admitted; the axioms used are only `propext` and
`Quot.sound` (`scripts/lean_axiom_audit.sh`).
-/

namespace ShuffleBinary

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

/-! ## The exponential upper bound (from `ShuffleTheorems.lean`) -/

theorem prodList_le_two_pow {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ 2 ^ g x) →
      prodList (l.map f) ≤ 2 ^ sumList (l.map g)
  | [], _ => by simp [prodList, sumList]
  | x :: xs, h => by
    simp only [List.map, prodList, sumList, Nat.pow_add]
    exact Nat.mul_le_mul (h x (List.Mem.head _))
      (prodList_le_two_pow f g xs fun y hy => h y (List.Mem.tail _ hy))

theorem sumList_map_mul_right (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => f x * k) = sumList (l.map f) * k
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_right f k xs, Nat.add_mul]

theorem sumList_map_mul_left (f : α → Nat) (k : Nat) :
    ∀ l : List α, sumList (l.map fun x => k * f x) = k * sumList (l.map f)
  | [] => by simp [sumList]
  | x :: xs => by simp [sumList, sumList_map_mul_left f k xs, Nat.mul_add]

/-- **sh(S,T) ≤ 2^(|V(S)|·|V(T)|)**. -/
theorem sh_le_two_pow : ∀ (S T : Tree), sh S T ≤ 2 ^ (S.size * T.size)
  | node ss, node ts => by
    rw [sh.eq_1]
    have hA : prodList (ss.map fun s => sh s (node ts))
        ≤ 2 ^ sumList (ss.map fun s => s.size * (node ts).size) :=
      prodList_le_two_pow _ _ ss fun s _ => sh_le_two_pow s (node ts)
    have hB : prodList (ts.map fun t => sh (node ss) t)
        ≤ 2 ^ sumList (ts.map fun t => (node ss).size * t.size) :=
      prodList_le_two_pow _ _ ts fun t _ => sh_le_two_pow (node ss) t
    rw [sumList_map_mul_right] at hA
    rw [sumList_map_mul_left] at hB
    simp only [size] at hA hB ⊢
    generalize sumList (ss.map size) = p at *
    generalize sumList (ts.map size) = q at *
    have e : (1 + p) * (1 + q) = (p + q + p * q) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [e, Nat.pow_succ]
    have hA' : p * (1 + q) ≤ p + q + p * q := by rw [Nat.mul_add]; omega
    have hB' : (1 + p) * q ≤ p + q + p * q := by rw [Nat.add_mul]; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hA'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hB'
    omega
termination_by S T => S.size + T.size
decreasing_by
  all_goals simp_wf
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega
  · have := size_lt_of_mem ‹_›; simp [size] at *; omega

/-! ## Complete binary trees -/

/-- The complete binary tree of depth `p`: `2^(p+1) - 1` vertices (`size_B`).
The paper's `B_P` is `B (P-1)` for `P ≥ 1`, and its `B_0` is `η`. -/
def B : Nat → Tree
  | 0 => node []
  | p + 1 => node [B p, B p]

/-- β(p, q) = sh(B p, B q) (Lean indexing: the paper's β(p+1, q+1)). -/
def beta (p q : Nat) : Nat := sh (B p) (B q)

/-- The paper's β, indexed by `B_P` with `2^P - 1` vertices and `B_0 = η`:
`β(0,Q) = β(P,0) = 1` and `betaη (p+1) (q+1) = beta p q`. -/
def betaη : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | p + 1, q + 1 => beta p q

theorem size_B (p : Nat) : (B p).size + 1 = 2 ^ (p + 1) := by
  induction p with
  | zero => simp [B, size, sumList]
  | succ p ih =>
    rw [B, size]
    simp only [List.map, sumList, Nat.pow_succ] at ih ⊢
    omega

/-! ### The recursion -/

/-- **β(p+1, q+1) = β(p, q+1)² + β(p+1, q)²** (`sh_B_B` of `ShuffleFamilies`). -/
theorem sh_B_B (p q : Nat) :
    sh (B (p + 1)) (B (q + 1)) = sh (B p) (B (q + 1)) ^ 2 + sh (B (p + 1)) (B q) ^ 2 := by
  have hp : B (p + 1) = node [B p, B p] := rfl
  have hq : B (q + 1) = node [B q, B q] := rfl
  rw [hp, hq, sh.eq_1]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one]
  rw [← hp, ← hq, Nat.pow_two, Nat.pow_two]

theorem beta_rec (p q : Nat) :
    beta (p + 1) (q + 1) = beta p (q + 1) ^ 2 + beta (p + 1) q ^ 2 :=
  sh_B_B p q

theorem beta_zero_zero : beta 0 0 = 2 := by
  show sh (node []) (node []) = 2
  rw [sh.eq_1]; rfl

/-- β(0, q+1) = β(0, q)² + 1 (the corolla `B 0` against `B (q+1)`). -/
theorem beta_zero_succ (q : Nat) : beta 0 (q + 1) = beta 0 q ^ 2 + 1 := by
  show sh (node []) (node [B q, B q]) = sh (node []) (B q) ^ 2 + 1
  rw [sh.eq_1]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, Nat.pow_two]
  omega

/-- β(p+1, 0) = β(p, 0)² + 1. -/
theorem beta_succ_zero (p : Nat) : beta (p + 1) 0 = beta p 0 ^ 2 + 1 := by
  show sh (node [B p, B p]) (node []) = sh (B p) (node []) ^ 2 + 1
  rw [sh.eq_1]
  simp only [List.map_cons, List.map_nil, prodList, Nat.mul_one, Nat.pow_two]

theorem betaη_succ_succ' (p q : Nat) : betaη (p + 1) (q + 1) = beta p q := rfl

/-- **The paper's recursion** β(P+1,Q+1) = β(P,Q+1)² + β(P+1,Q)², with
β(0,Q) = β(P,0) = 1, valid for all `P, Q ≥ 0`. -/
theorem betaη_rec (p q : Nat) :
    betaη (p + 1) (q + 1) = betaη p (q + 1) ^ 2 + betaη (p + 1) q ^ 2 := by
  cases p with
  | zero =>
    cases q with
    | zero => exact beta_zero_zero
    | succ q =>
      show beta 0 (q + 1) = 1 ^ 2 + beta 0 q ^ 2
      rw [beta_zero_succ, Nat.one_pow, Nat.add_comm]
  | succ p =>
    cases q with
    | zero => show beta (p + 1) 0 = beta p 0 ^ 2 + 1 ^ 2; rw [beta_succ_zero]
    | succ q => exact beta_rec p q

/-- **Symmetry** β(p, q) = β(q, p). -/
theorem beta_symm : ∀ p q : Nat, beta p q = beta q p := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [beta_zero_succ, beta_succ_zero, ih]
  | succ p ihp =>
    intro q
    induction q with
    | zero => rw [beta_zero_succ, beta_succ_zero, ihp 0]
    | succ q ihq => rw [beta_rec, beta_rec q p, ihp (q + 1), ihq]; omega

theorem two_le_beta : ∀ p q : Nat, 2 ≤ beta p q
  | 0, 0 => by rw [beta_zero_zero]; exact Nat.le_refl 2
  | 0, q + 1 => by
    rw [beta_zero_succ]; have := two_le_beta 0 q
    have : 2 ≤ beta 0 q ^ 2 := Nat.le_trans this (Nat.le_self_pow (by decide) _)
    omega
  | p + 1, 0 => by
    rw [beta_succ_zero]; have := two_le_beta p 0
    have : 2 ≤ beta p 0 ^ 2 := Nat.le_trans this (Nat.le_self_pow (by decide) _)
    omega
  | p + 1, q + 1 => by
    rw [beta_rec]; have := two_le_beta p (q + 1)
    have : 2 ≤ beta p (q + 1) ^ 2 := Nat.le_trans this (Nat.le_self_pow (by decide) _)
    omega

/-! ### (1) The upper recursion bound -/

/-- **β(p+1, q+1) ≤ 2·max(β(p, q+1), β(p+1, q))².** -/
theorem beta_le_two_mul_max_sq (p q : Nat) :
    beta (p + 1) (q + 1) ≤ 2 * max (beta p (q + 1)) (beta (p + 1) q) ^ 2 := by
  rw [beta_rec]
  have h1 : beta p (q + 1) ^ 2 ≤ max (beta p (q + 1)) (beta (p + 1) q) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_max_left _ _) 2
  have h2 : beta (p + 1) q ^ 2 ≤ max (beta p (q + 1)) (beta (p + 1) q) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_max_right _ _) 2
  omega

/-! ### (2) Monotonicity -/

/-- β(p, q)² ≤ β(p, q+1). -/
theorem beta_sq_le_succ_right (p q : Nat) : beta p q ^ 2 ≤ beta p (q + 1) := by
  cases p with
  | zero => rw [beta_zero_succ]; omega
  | succ p => rw [beta_rec]; omega

/-- β(p, q)² ≤ β(p+1, q). -/
theorem beta_sq_le_succ_left (p q : Nat) : beta p q ^ 2 ≤ beta (p + 1) q := by
  rw [beta_symm p q, beta_symm (p + 1) q]; exact beta_sq_le_succ_right q p

/-- β is monotone in each argument. -/
theorem beta_mono {p p' q q' : Nat} (hp : p ≤ p') (hq : q ≤ q') :
    beta p q ≤ beta p' q' := by
  have hr : ∀ d, beta p q ≤ beta p (q + d) := by
    intro d; induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_self_pow (by decide) _)
        (beta_sq_le_succ_right p (q + d)))
  have hl : ∀ d, beta p q' ≤ beta (p + d) q' := by
    intro d; induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_self_pow (by decide) _)
        (beta_sq_le_succ_left (p + d) q'))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hp
  exact Nat.le_trans (hr a) (hl b)

/-- **β(p, p)⁴ ≤ β(p+1, p+1).** -/
theorem beta_diag_mono (p : Nat) : beta p p ^ 4 ≤ beta (p + 1) (p + 1) := by
  have h1 : (beta p p ^ 2) ^ 2 ≤ beta p (p + 1) ^ 2 :=
    Nat.pow_le_pow_left (beta_sq_le_succ_right p p) 2
  have h2 := beta_sq_le_succ_left p (p + 1)
  rw [← Nat.pow_mul] at h1
  exact Nat.le_trans h1 h2

/-- β(p+1, p+1) = 2·β(p, p+1)² (recursion plus symmetry). -/
theorem beta_diag_succ (p : Nat) : beta (p + 1) (p + 1) = 2 * beta p (p + 1) ^ 2 := by
  rw [beta_rec, beta_symm (p + 1) p]; omega

/-- 2·β(p, p)⁴ ≤ β(p+1, p+1). -/
theorem two_mul_pow_four_le_beta_diag (p : Nat) :
    2 * beta p p ^ 4 ≤ beta (p + 1) (p + 1) := by
  have h1 : (beta p p ^ 2) ^ 2 ≤ beta p (p + 1) ^ 2 :=
    Nat.pow_le_pow_left (beta_sq_le_succ_right p p) 2
  have e : (beta p p ^ 2) ^ 2 = beta p p ^ 4 := by rw [← Nat.pow_mul]
  rw [e] at h1
  rw [beta_diag_succ]; omega

/-! ### (3) The exponential bound -/

/-- **β(p, q) ≤ 2^(|B_p|·|B_q|).** -/
theorem beta_le_two_pow (p q : Nat) : beta p q ≤ 2 ^ ((B p).size * (B q).size) :=
  sh_le_two_pow _ _

/-- β(p, q) ≤ 2^((2^(p+1) - 1)(2^(q+1) - 1)). -/
theorem beta_le_two_pow' (p q : Nat) :
    beta p q ≤ 2 ^ ((2 ^ (p + 1) - 1) * (2 ^ (q + 1) - 1)) := by
  have hp := size_B p
  have hq := size_B q
  have e1 : (B p).size = 2 ^ (p + 1) - 1 := by omega
  have e2 : (B q).size = 2 ^ (q + 1) - 1 := by omega
  rw [← e1, ← e2]; exact beta_le_two_pow p q

/-! ## (4) The constant c = lim log₂ β(p,p) / 4^(p+1)

Lower side: X_p = 2·β(p,p)³ satisfies X_{p+1} ≥ X_p⁴, i.e.
(log₂ β(p,p) + 1/3)/4^(p+1) is nondecreasing. Upper side: on the antidiagonal
p + q = n every entry is ≤ 2·(max on the antidiagonal n-1)², i.e. with
Y_n = 2·max_{p+q=n} β(p,q) one has Y_{n+1} ≤ Y_n², so
log₂ Y_n / 2^(n+2) = (log₂ max + 1)/2^(n+2) is nonincreasing. -/

/-- **Lower side.** (2·β(p,p)³)^(4^m) ≤ 2·β(p+m, p+m)³. -/
theorem diag_lower (p : Nat) :
    ∀ m, (2 * beta p p ^ 3) ^ (4 ^ m) ≤ 2 * beta (p + m) (p + m) ^ 3 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (2 * beta (p + m) (p + m) ^ 3) ^ 4
        ≤ 2 * beta (p + m + 1) (p + m + 1) ^ 3 := by
      have h := Nat.pow_le_pow_left (two_mul_pow_four_le_beta_diag (p + m)) 3
      have e : (2 * beta (p + m) (p + m) ^ 3) ^ 4
          = 2 * (2 * beta (p + m) (p + m) ^ 4) ^ 3 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
        generalize beta (p + m) (p + m) ^ 12 = x
        show 16 * x = 2 * (8 * x); omega
      rw [e]; exact Nat.mul_le_mul_left 2 h
    rw [Nat.pow_succ 4 m, Nat.pow_mul,
      show p + (m + 1) = p + m + 1 from by omega]
    exact Nat.le_trans (Nat.pow_le_pow_left ih 4) step

/-- One antidiagonal step of (1): if `2·β ≤ Y` on `p + q = n`, then
`2·β ≤ Y²` on `p + q = n + 1`. -/
theorem antidiag_step (n Y : Nat) (h : ∀ p q, p + q = n → 2 * beta p q ≤ Y) :
    ∀ p q, p + q = n + 1 → 2 * beta p q ≤ Y ^ 2 := by
  have sq : ∀ a, 2 * a ≤ Y → 4 * a ^ 2 ≤ Y ^ 2 := by
    intro a ha
    have := Nat.pow_le_pow_left ha 2
    rw [Nat.mul_pow] at this; exact this
  intro p q hpq
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [beta_zero_succ]
      have h1 := sq _ (h 0 q (by omega))
      have : 2 ≤ beta 0 q ^ 2 := Nat.le_trans (two_le_beta 0 q) (Nat.le_self_pow (by decide) _)
      omega
  | succ p =>
    cases q with
    | zero =>
      rw [beta_succ_zero]
      have h1 := sq _ (h p 0 (by omega))
      have : 2 ≤ beta p 0 ^ 2 := Nat.le_trans (two_le_beta p 0) (Nat.le_self_pow (by decide) _)
      omega
    | succ q =>
      rw [beta_rec]
      have h1 := sq _ (h p (q + 1) (by omega))
      have h2 := sq _ (h (p + 1) q (by omega))
      omega

/-- **Upper side.** If `2·β ≤ Y` on the antidiagonal `p + q = n`, then
`2·β ≤ Y^(2^m)` on the antidiagonal `p + q = n + m`. -/
theorem antidiag_upper (n Y : Nat) (h : ∀ p q, p + q = n → 2 * beta p q ≤ Y) :
    ∀ m p q, p + q = n + m → 2 * beta p q ≤ Y ^ (2 ^ m) := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro p q hpq
    rw [Nat.pow_succ, Nat.pow_mul]
    exact antidiag_step (n + m) _ ih p q (by omega)

/-- The diagonal case: `2·β(p+m, p+m) ≤ Y^(4^m)` if `2·β ≤ Y` on `p + q = 2p`. -/
theorem diag_upper (p Y : Nat) (h : ∀ a b, a + b = 2 * p → 2 * beta a b ≤ Y) (m : Nat) :
    2 * beta (p + m) (p + m) ≤ Y ^ (4 ^ m) := by
  have := antidiag_upper (2 * p) Y h (2 * m) (p + m) (p + m) (by omega)
  rwa [Nat.pow_mul] at this

/-! ### Computable antidiagonals and the certificates -/

/-- One antidiagonal step, with the η boundary `1` at both ends. -/
def nextDiag (xs : List Nat) : List Nat :=
  List.zipWith (fun a b => a ^ 2 + b ^ 2) (1 :: xs) (xs ++ [1])

/-- `diag n = [β(0,n), β(1,n-1), …, β(n,0)]` (`diag_eq`). -/
def diag : Nat → List Nat
  | 0 => [2]
  | n + 1 => nextDiag (diag n)

theorem diag_eq : ∀ n, diag n = (List.range (n + 1)).map fun i => beta i (n - i)
  | 0 => by simp [diag, beta_zero_zero]
  | n + 1 => by
    rw [diag, diag_eq n, nextDiag]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.sub_zero]
        rw [List.getElem_append_left (by simp)]
        simp only [List.getElem_map, List.getElem_range, Nat.sub_zero]
        rw [beta_zero_succ]; omega
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        simp only [List.length_map, List.length_range, List.length_zipWith,
          List.length_cons, List.length_append] at h1 h2
        by_cases hj : j < n
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]
          have e1 : n + 1 - (j + 1) = (n - j - 1) + 1 := by omega
          have e2 : n - j = (n - j - 1) + 1 := by omega
          have e3 : n - (j + 1) = n - j - 1 := by omega
          rw [e1, beta_rec, e3, ← e2]
        · have hjn : j = n := by omega
          subst hjn
          rw [List.getElem_append_right (by simp)]
          simp only [Nat.sub_self, beta_succ_zero]
          simp

/-- Turn a Boolean check of the list `diag n` into a bound on the antidiagonal. -/
theorem antidiag_of_diag (n Y : Nat)
    (h : (diag n).all (fun x => Nat.ble x Y) = true) :
    ∀ p q, p + q = n → beta p q ≤ Y := by
  intro p q hpq
  rw [List.all_eq_true, diag_eq] at h
  have := h (beta p (n - p)) (List.mem_map.mpr ⟨p, List.mem_range.mpr (by omega), rfl⟩)
  have hq : q = n - p := by omega
  subst hq
  exact Nat.le_of_ble_eq_true this

/-- **Certificate (kernel arithmetic).** Every β(p,q) with p + q = 22 is
≤ 2^6509491. -/
theorem cert_upper : (diag 22).all (fun x => Nat.ble x (2 ^ 6509491)) = true := by
  decide +kernel

/-- **Certificate (kernel arithmetic).** 2^6509490 ≤ β(11, 11)
(so ⌊log₂ β(11,11)⌋ = 6509490 together with `cert_upper`). -/
theorem cert_lower_aux : Nat.ble (2 ^ 6509490) ((diag 22).getD 11 0) = true := by
  decide +kernel

/-- Turn a Boolean check of an entry of `diag n` into a lower bound. -/
theorem le_of_diag (n p q Y : Nat) (hpq : p + q = n)
    (h : Nat.ble Y ((diag n).getD p 0) = true) : Y ≤ beta p q := by
  have h' := Nat.le_of_ble_eq_true h
  have hp : p < n + 1 := by omega
  have hq : q = n - p := by omega
  rw [diag_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp] at h'
  rw [hq]; exact h'

set_option exponentiation.threshold 7000000 in
theorem cert_lower : 2 ^ 6509490 ≤ beta 11 11 := by
  have h := le_of_diag 22 11 11 _ rfl cert_lower_aux
  exact h

/-- The general lower bound from a certificate `2^k ≤ β(p,p)`. -/
theorem lower_of_cert (p k : Nat) (h : 2 ^ k ≤ beta p p) (m : Nat) :
    2 ^ ((3 * k + 1) * 4 ^ m) ≤ 2 * beta (p + m) (p + m) ^ 3 := by
  have h3 : 2 * (2 ^ k) ^ 3 ≤ 2 * beta p p ^ 3 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 3)
  have e : 2 * (2 ^ k) ^ 3 = 2 ^ (3 * k + 1) := by
    rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm k 3, Nat.mul_comm]
  rw [e] at h3
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left h3 _) (diag_lower p m)

/-- The general upper bound from a certificate `β ≤ 2^K` on `p + q = 2p₀`. -/
theorem upper_of_cert (p K : Nat) (h : ∀ a b, a + b = 2 * p → beta a b ≤ 2 ^ K) (m : Nat) :
    2 * beta (p + m) (p + m) ≤ 2 ^ ((K + 1) * 4 ^ m) := by
  rw [Nat.pow_mul]
  apply diag_upper p (2 ^ (K + 1)) _ m
  intro a b hab
  have := h a b hab
  rw [Nat.pow_succ]; omega

/-- **Lower half of the enclosure of c** (k = 6509490, p₀ = 11): for every m,
2^((3k+1)·4^m) ≤ 2·β(11+m, 11+m)³. Taking log₂ and dividing by 3·4^(12+m):
(k + 1/3)/4^12 ≤ (log₂ β(11+m,11+m) + 1/3)/4^(12+m) → c, so
c ≥ (3·6509490 + 1)/(3·4^12) = 0.38799585898… -/
theorem c_lower (m : Nat) :
    2 ^ ((3 * 6509490 + 1) * 4 ^ m) ≤ 2 * beta (11 + m) (11 + m) ^ 3 :=
  lower_of_cert 11 6509490 cert_lower m

set_option exponentiation.threshold 7000000 in
/-- **Upper half of the enclosure of c** (K = 6509491, p₀ = 11): for every m,
2·β(11+m, 11+m) ≤ 2^((K+1)·4^m). Hence
log₂ β(11+m,11+m)/4^(12+m) < (K+1)/4^12, so c ≤ 6509492/4^12 = 0.38799595832… -/
theorem c_upper (m : Nat) :
    2 * beta (11 + m) (11 + m) ≤ 2 ^ ((6509491 + 1) * 4 ^ m) :=
  upper_of_cert 11 6509491 (antidiag_of_diag 22 _ cert_upper) m

/-- **The enclosure in the paper's indexing** (`betaη (12+m) (12+m)` is the
paper's β(12+m, 12+m) = `beta (11+m) (11+m)`):
(6509490 + 1/3)/4^12 ≤ c = lim log₂ β(P,P)/4^P ≤ 6509492/4^12, i.e.
0.38799585898 ≤ c ≤ 0.38799595833. -/
theorem betaη_enclosure (m : Nat) :
    2 ^ ((3 * 6509490 + 1) * 4 ^ m) ≤ 2 * betaη (12 + m) (12 + m) ^ 3 ∧
      2 * betaη (12 + m) (12 + m) ≤ 2 ^ ((6509491 + 1) * 4 ^ m) := by
  have e : 12 + m = (11 + m) + 1 := by omega
  rw [e, betaη_succ_succ']
  exact ⟨c_lower m, c_upper m⟩

/-! ### Sanity checks (evaluated) -/

#eval (List.range 6).map fun n => diag n
#eval (List.range 12).map fun p => ((diag (2 * p)).getD p 0).log2
example : beta 1 1 = 50 := by rw [beta_rec, beta_zero_succ, beta_succ_zero, beta_zero_zero]
example : (diag 4).getD 2 0 = 20173952 := by decide

end Tree
end ShuffleBinary
