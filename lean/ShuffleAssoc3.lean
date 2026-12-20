import Shuffle.Assoc

-- The definitions and lemmas this file used to copy literally from other files are now
-- imported (see `lean/README.md`, "Structure"); the header below describes the whole
-- development, of which only the part not taken from an earlier file is in this file.

/-!
# Triple shuffles with a corolla: fixed points, congruences and the class `(S, C_n, C_p)`
(Lean 4 core, no Mathlib)

Standalone continuation of `ShuffleAssoc2.lean`, whose definitions and lemmas
(namespace `Tree.PTree`) are copied literally below, up to `sh_CC_C`. With
`Lcount S T U = λ_L = Σ_{R'∈Sh(S,T)} sh(R',U)`, `Rcount S T U = λ_R` and
`shk [S,T,U] = sh(S,T,U)`, the new results are:

* `J`, `sh_C_eq_J`: `sh(A, C_q) = J(A)`, the number of ideals of `V(A)`
  (`J η = 1`, `J (r[A_1..A_a]) = 1 + ∏ J A_j`);
* `Phi`, `sh_B_eq_Phi`: `sh(A, C_k[C_q,…,C_q]) = Φ_k(A)`, with
  `Φ_k η = 1`, `Φ_k A = J(A)^k + ∏ Φ_k(A_j)`;
* `Psi`, `Lcount_CC`, `Rcount_CC`, `assoc_CC_iff`: for every `S`,
  `λ_L(S, C_n, C_p) = Ψ_n(S)` (`Ψ_n η = 2`, `Ψ_n A = J(A)^n + J(A) + ∏ Ψ_n(A_j)`) and
  `λ_R(S, C_n, C_p) = Φ_n(S) + Φ_p(S)`;
* `Theta`, `Phi_mod`: if `a^p ≡ a (mod p)` for all `a` (Fermat; proved here for
  `p = 2, 3, 5, 7` by `fermat2` … `fermat7`), then `Φ_p(S) ≡ Θ(S) (mod p)`, where
  `Θ η = 1`, `Θ A = J(A) + ∏ Θ(A_j)`: the numerical shadow of `P_R ≡ P_{L∩R}`;
* `shk_C_mod`: under the same hypothesis, for all `S`, `T`,
  `sh(S, T, C_p) ≡ λ_L(S, T, C_p) (mod p)` (a Fermat congruence for triple shuffles;
  for three corollas it is `2^p ≡ 2`); instances `shk_C_mod2` … `shk_C_mod7`.

Not formalised: the size polynomials and their identities (the paper proofs in
`latex/extensiones/borradores/assoc3.tex`), the action of `Aut(C_p)` on the
triple shuffles, and the searches (`scripts/shuffle_assoc3.py`). The `example`s
use `native_decide`; no theorem does.
-/

namespace Tree

/-! ## Exponential bounds -/

namespace PTree

/-! ## New: shuffles with a corolla and with `C_k[C_q,…,C_q]` -/

/-- Number of ideals (root-closed vertex sets) of `V(A)`. -/
def J : PTree → Nat
  | leaf => 1
  | node cs => 1 + prodList (cs.map J)

theorem sh_C_eq_J : ∀ (A : PTree) (q : Nat), sh A (C q) = J A
  | leaf, q => by rw [sh.eq_1]; simp [J]
  | node ss, q => by
    have hC : C q = node (List.replicate q leaf) := rfl
    rw [hC, sh.eq_3, prodList_map_replicate, sh.eq_2, Nat.one_pow, ← hC,
      List.map_congr_left fun s _ => sh_C_eq_J s q]
    simp only [J]
    omega
termination_by A => A.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- `Φ_k(A) = sh(A, C_k[C_q,…,C_q])` (independent of `q`). -/
def Phi (k : Nat) : PTree → Nat
  | leaf => 1
  | node cs => J (node cs) ^ k + prodList (cs.map (Phi k))

theorem sh_B_eq_Phi : ∀ (A : PTree) (k q : Nat),
    sh A (node (List.replicate k (C q))) = Phi k A
  | leaf, k, q => by rw [sh.eq_1]; simp [Phi]
  | node ss, k, q => by
    rw [sh.eq_3, prodList_map_replicate, sh_C_eq_J,
      List.map_congr_left fun s _ => sh_B_eq_Phi s k q]
    simp only [Phi]
    omega
termination_by A => A.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- **Right bracketing with two corollas.** -/
theorem Rcount_CC (S : PTree) (n p : Nat) : Rcount S (C n) (C p) = Phi n S + Phi p S := by
  unfold Rcount
  rw [shuffles_C_C]
  simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
  rw [sh_B_eq_Phi, sh_B_eq_Phi]

/-- `Ψ_n(A) = λ_L(A, C_n, C_p)` (independent of `p`). -/
def Psi (n : Nat) : PTree → Nat
  | leaf => 2
  | node cs => J (node cs) ^ n + J (node cs) + prodList (cs.map (Psi n))

theorem shuffles_node_C (ss : List PTree) (n : Nat) :
    shuffles (node ss) (C n) =
      (listProd (ss.map fun s => shuffles s (C n))).map node ++
        [node (List.replicate n (node ss))] := by
  have hC : C n = node (List.replicate n leaf) := rfl
  rw [hC, shuffles.eq_3, ← hC, List.map_replicate, shuffles.eq_2, listProd_replicate_single]
  rfl

theorem sumList_listProd_const_one (ls : List (List PTree)) :
    sumList ((listProd ls).map fun _ => 1) = prodList (ls.map List.length) := by
  rw [sumList_map_const_one, length_listProd]

/-- **Left bracketing with two corollas.** -/
theorem Lcount_CC : ∀ (S : PTree) (n p : Nat), Lcount S (C n) (C p) = Psi n S
  | leaf, n, p => by rw [Lcount_leaf_left, sh_C_C]; simp [Psi]
  | node ss, n, p => by
    unfold Lcount
    rw [shuffles_node_C, List.map_append, sumList_append, List.map_map]
    have h1 : ((fun R => sh R (C p)) ∘ node) = fun rs : List PTree =>
        1 + prodList (rs.map fun r => sh r (C p)) := by
      funext rs
      simp only [Function.comp, sh_C_eq_J, J]
    rw [h1, sumList_map_add, sumList_listProd_const_one, sum_listProd, List.map_map,
      List.map_map]
    have h2 : (List.map (List.length ∘ fun s => shuffles s (C n)) ss) = ss.map J := by
      apply List.map_congr_left
      intro s _
      simp only [Function.comp, length_shuffles, sh_C_eq_J]
    have h3 : (List.map ((fun l => sumList (List.map (fun r => sh r (C p)) l)) ∘
        fun s => shuffles s (C n)) ss) = ss.map (Psi n) := by
      apply List.map_congr_left
      intro s _
      exact Lcount_CC s n p
    rw [h2, h3]
    simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero, sh_C_eq_J, J,
      prodList_map_replicate]
    simp only [Psi, J]
    omega
termination_by S => S.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

/-- In the class `(S, C_n, C_p)` the coincidence `λ_L = λ_R` is the equation
`Ψ_n(S) = Φ_n(S) + Φ_p(S)`. -/
theorem assoc_CC_iff (S : PTree) (n p : Nat) :
    Lcount S (C n) (C p) = Rcount S (C n) (C p) ↔ Psi n S = Phi n S + Phi p S := by
  rw [Lcount_CC, Rcount_CC]

/-! ## Congruences modulo a prime -/

theorem prodList_mod {α : Type} (f g : α → Nat) (p : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x % p = g x % p) →
      prodList (l.map f) % p = prodList (l.map g) % p
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, prodList]
    rw [Nat.mul_mod, h x (List.mem_cons_self ..),
      prodList_mod f g p l fun y hy => h y (List.mem_cons_of_mem _ hy), ← Nat.mul_mod]

theorem fermat2 (a : Nat) : a ^ 2 % 2 = a % 2 := by
  have key : ∀ r, r < 2 → r ^ 2 % 2 = r := by decide
  rw [Nat.pow_mod, key _ (Nat.mod_lt a (by decide))]

theorem fermat3 (a : Nat) : a ^ 3 % 3 = a % 3 := by
  have key : ∀ r, r < 3 → r ^ 3 % 3 = r := by decide
  rw [Nat.pow_mod, key _ (Nat.mod_lt a (by decide))]

theorem fermat5 (a : Nat) : a ^ 5 % 5 = a % 5 := by
  have key : ∀ r, r < 5 → r ^ 5 % 5 = r := by decide
  rw [Nat.pow_mod, key _ (Nat.mod_lt a (by decide))]

theorem fermat7 (a : Nat) : a ^ 7 % 7 = a % 7 := by
  have key : ∀ r, r < 7 → r ^ 7 % 7 = r := by decide
  rw [Nat.pow_mod, key _ (Nat.mod_lt a (by decide))]

/-- `Θ η = 1`, `Θ A = J(A) + ∏ Θ(A_j)`: `Φ_p` with the `p`-th powers replaced by
first powers (`Θ(S) = Σ_D ∏_{e ∈ fr D} J(S[e])`; in the class `(S, C_n, C_p)`,
`|L ∩ R| = Φ_n(S) + Θ(S)`, proved on paper). -/
def Theta : PTree → Nat
  | leaf => 1
  | node cs => J (node cs) + prodList (cs.map Theta)

/-- **`Φ_p ≡ Θ (mod p)`** whenever `a^p ≡ a (mod p)` for all `a`. -/
theorem Phi_mod (p : Nat) (hp : ∀ a : Nat, a ^ p % p = a % p) :
    ∀ A : PTree, Phi p A % p = Theta A % p
  | leaf => by simp [Phi, Theta]
  | node cs => by
    simp only [Phi, Theta]
    rw [Nat.add_mod, hp, prodList_mod (Phi p) Theta p cs fun c _ => Phi_mod p hp c,
      ← Nat.add_mod]
termination_by A => A.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem add_mod3 (a b c p : Nat) : (a + b + c) % p = (a % p + b % p + c % p) % p := by
  rw [Nat.add_mod (a + b) c, Nat.add_mod a b, Nat.add_mod (a % p + b % p) (c % p), Nat.mod_mod]

theorem Lam_replicate_leaf (S T : PTree) (p : Nat) :
    Lam S T (List.replicate p leaf) = sh S T := by
  unfold Lam
  rw [List.map_congr_left fun R _ => by
    rw [prodList_map_replicate, sh_leaf_right, Nat.one_pow],
    sumList_map_const_one, length_shuffles]

/-- **Fermat congruence for triple shuffles**: `sh(S,T,C_p) ≡ λ_L(S,T,C_p) (mod p)`
whenever `a^p ≡ a (mod p)` for all `a`. -/
theorem shk_C_mod (p : Nat) (hp : ∀ a : Nat, a ^ p % p = a % p) :
    ∀ S T : PTree, shk [S, T, C p] % p = Lcount S T (C p) % p
  | leaf, T => by rw [shk_leaf_first, Lcount_leaf_left]
  | node ss, leaf => by rw [shk_leaf_mid, Lcount_leaf_mid]
  | node ss, node ts => by
    have hC : C p = node (List.replicate p leaf) := rfl
    rw [hC, shk_rec3, Lcount_rec, Lam_replicate_leaf, prodList_map_replicate, shk_leaf_last,
      ← hC]
    rw [add_mod3, hp, prodList_mod _ _ p ss fun s _ => shk_C_mod p hp s (node ts),
      prodList_mod _ _ p ts fun t _ => shk_C_mod p hp (node ss) t, ← add_mod3]
termination_by S T => S.size + T.size
decreasing_by all_goals (simp_wf; have := size_lt_of_mem ‹_›; simp [size] at *; omega)

theorem shk_C_mod2 (S T : PTree) : shk [S, T, C 2] % 2 = Lcount S T (C 2) % 2 :=
  shk_C_mod 2 fermat2 S T

theorem shk_C_mod3 (S T : PTree) : shk [S, T, C 3] % 3 = Lcount S T (C 3) % 3 :=
  shk_C_mod 3 fermat3 S T

theorem shk_C_mod5 (S T : PTree) : shk [S, T, C 5] % 5 = Lcount S T (C 5) % 5 :=
  shk_C_mod 5 fermat5 S T

theorem shk_C_mod7 (S T : PTree) : shk [S, T, C 7] % 7 = Lcount S T (C 7) % 7 :=
  shk_C_mod 7 fermat7 S T

/-- In the class `(S, C_n, C_p)` with `p` satisfying Fermat:
`λ_R ≡ Φ_n(S) + Θ(S) (mod p)`. -/
theorem Rcount_CC_mod (S : PTree) (n p : Nat) (hp : ∀ a : Nat, a ^ p % p = a % p) :
    Rcount S (C n) (C p) % p = (Phi n S + Theta S) % p := by
  rw [Rcount_CC, Nat.add_mod, Phi_mod p hp S, ← Nat.add_mod]

/-! ## Examples (`native_decide`) -/

/-- `(C_2[L_1,η], C_2, C_2)`: `λ_L = λ_R = 28`, with `Ψ_2 = 28 = 2 Φ_2`. -/
example : Psi 2 (node [L1, leaf]) = 28 ∧ Phi 2 (node [L1, leaf]) = 14 ∧
    Lcount (node [L1, leaf]) (C 2) (C 2) = 28 := by native_decide

/-- `(C_2[C_1[C_2[C_2,η]],η], C_1, C_2)`: `λ_L = λ_R = 70`. -/
example : Psi 1 (node [node [node [C2, leaf]], leaf]) = 70 ∧
    Phi 1 (node [node [node [C2, leaf]], leaf]) + Phi 2 (node [node [node [C2, leaf]], leaf]) = 70 :=
  by native_decide

/-- `(C_1[C_2[C_1,η]], C_4, C_2)`: a coincidence with `n > p`, `λ_L = λ_R = 384`. -/
example : Psi 4 (node [node [L1, leaf]]) = 384 ∧
    Phi 4 (node [node [L1, leaf]]) + Phi 2 (node [node [L1, leaf]]) = 384 := by native_decide

/-- The Fermat congruence on `(L_1, L_1, C_2)`: `8 ≡ 6 (mod 2)`. -/
example : shk [L1, L1, C 2] = 8 ∧ Lcount L1 L1 (C 2) = 6 := by native_decide

end PTree
end Tree
