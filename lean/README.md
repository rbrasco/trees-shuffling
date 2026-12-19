# Lean checks

`ShuffleCount.lean` is a core-Lean-4 file (no Mathlib) that defines trees by
their vertex poset, the shuffle-count recursion `sh`, and proves:

- `sh_comm`: symmetry of the count;
- `sh_L_L`: linear trees give binomial coefficients;
- `sh_St_St`: two stars give `(1+2^b)^a + (1+2^a)^b`;
- `sh_d`: `sh(S, L_1)` counts root-containing subtrees;
- the thesis examples (6 and 296) and Hoffbeck–Moerdijk's 14 by evaluation.

Run it with the toolchain installed through `elan` (Lean 4.36):

    lean ShuffleCount.lean

No output means every theorem checked. The counting content of the lattice
theorem is formalised in `ShuffleLattice.lean` (below); the bijection with
shuffles as trees is not.

`ShuffleTheorems.lean` is a second self-contained core-Lean-4 file:

- `sh_le_two_pow`: `sh(S,T) ≤ 2^(|V(S)|·|V(T)|)`;
- `two_pow_le_sh`: `2^(w(S)·w(T)) ≤ sh(S,T)`, `w` the number of maximal vertices;
- `sh_prune`: leaf edges never change the count of two trees (so the
  vertex-poset encoding above is justified);
- `shk_pair`: the k-fold shuffle recursion, defined on trees *with* leaves
  because for k ≥ 3 the leaves matter, restricted to two trees is the thesis
  recursion with η.

Both files are run by `scripts/check_all.sh`.

`ShuffleLattice.lean` formalises the lattice theorem itself: with vertices
as root paths and admissibility (`down`-closed in `S`, `up`-closed in `T`)
as a predicate on arbitrary lists of pairs, the computable enumeration
`shuffles S T` is sound, complete (every admissible set is set-equal to a
member), injective on set-equality and duplicate-free, and has length
`sh S T` (`lattice_theorem`). No Mathlib, no `sorry`, only Lean's standard
axioms.

`ShuffleRank.lean` defines the rank polynomial `rankPoly S T` of the shuffle
lattice by the q-analogue of the recursion (polynomials as coefficient
lists) and proves `sum_rankPoly` (its sum is `sh S T`), `length_rankPoly`
(degree `|V(S)|·|V(T)|`) and the reversal law `rankPoly_reverse :
rankPoly T S = (rankPoly S T).reverse`, so the lattice of `T ⊗ S` is the
dual of that of `S ⊗ T`. No Mathlib, no `sorry`.

`ShuffleFamilies.lean` covers the families and the maximal chains: the
recursion for complete binary trees (`sh_B_B`), `sh S (node []) = d S`,
`sh_L_St` (`sh(L_n, St_m)` is a sum of `m`-th powers), the star formula
`sh_S_St` (`sh(S, St_m) = Σ_A |↑A|^m` with `upCounts S` listing `|↑A|` over
the ideals `A` of `V(S)`), and for the lattice of admissible sets: covers add
exactly one cell (`covers_iff`), and maximal chains correspond to linear
extensions of `V(S)^op × V(T)` (`linExt_maxChain`, `maxChain_linExt`). The
equality of the two computable counts `maxChainCount`/`linExtCount` is
checked on instances only.
