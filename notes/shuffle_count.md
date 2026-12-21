# Counting shuffles without enumerating them

Notation: for a tree `T`, `V(T)` is its set of vertices ordered with the root
as minimum (`v ≤ v'` when `v` lies on the path from `v'` to the root), `n_T =
|V(T)|`, `h_T` is the height (vertices on the longest branch), `w_T` is the
width (number of maximal vertices, i.e. leaves of the tree after pruning bare
leaf edges), `L_n` is the linear tree with `n` vertices. `sh(S,T)` is the
number of shuffles, which by the thesis (section 4.2) is the number of
representables whose union is `Ω[S] ⊗ Ω[T]`.

Leaf edges never matter: `sh` depends only on the posets `V(S)` and `V(T)`.

## 1. The exact answer

**Theorem.** `sh(S,T)` equals the number of subsets `A ⊆ V(S) × V(T)` that are
down-closed in the `S` coordinate and up-closed in the `T` coordinate.
Equivalently it is the number of order-preserving maps `V(T) → J(V(S))`, where
`J(V(S))` is the lattice of down-sets of `V(S)` (the empty set together with
the root-containing subtrees of `S`). Equivalently it is the number of open
sets of the Alexandrov space on `V(S) × V(T)^op`.

This is Proposition 4.1 of Hoffbeck–Moerdijk; the proof below is self
contained and only uses the thesis' definitions.

*Proof.* Let `R` be a shuffle. Every path in `R` from the root `(r_S, r_T)` to
a leaf `(l_S, l_T)` moves one coordinate at a time: a white vertex `v ⊗ x`
advances the `S` coordinate through `v`, a black vertex `a ⊗ w` advances the
`T` coordinate through `w`. So along that path each `v` on the branch of `l_S`
and each `w` on the branch of `l_T` are crossed in a definite order. Write
`v ≺ w` if `v` is crossed first.

This order does not depend on the chosen leaves. Take two leaves
`(l_S, l_T)` and `(l_S', l_T)` with `l_S, l_S'` above `v`. The two paths share
a prefix and then diverge at a vertex of `R`; they cannot diverge at a black
vertex, because then their `T` coordinates would end at different leaves. So
they diverge at a white vertex `v' ⊗ x` with `v' ≥ v`, and `v` was crossed in
the common prefix, at the same `T` edge, for both. The symmetric argument
handles two leaves of `T`. Hence `R` defines a well-defined relation `≺`
between every `v ∈ V(S)` and every `w ∈ V(T)` that have leaves above them,
which is all of them once bare leaves are ignored.

Put `A_R = {(v,w) : v ≺ w}`. If `v ≺ w` and `v' ≤ v` then `v'` is crossed
before `v`, so `v' ≺ w`: `A_R` is down-closed in `S`. If `v ≺ w` and `w' ≥ w`
then `w'` is crossed after `w`, so `v ≺ w'`: `A_R` is up-closed in `T`.

`R ↦ A_R` is injective: the branch of `R` to `(l_S, l_T)` is the interleaving
of two chains determined by the pairwise comparisons, and `R` is the union of
its branches glued along common prefixes.

Surjectivity follows by counting. Let `N(S,T)` be the number of admissible
`A`. If `(r_S, r_T) ∈ A` then by up-closure the whole row `{r_S} × V(T)` is in
`A`, and `A` is determined by independent admissible subsets of
`V(S_i) × V(T)` for the subtrees `S_i` above `r_S`. If `(r_S, r_T) ∉ A` then
by down-closure the whole column `V(S) × {r_T}` is missing, and `A` is
determined by independent admissible subsets of `V(S) × V(T_j)`. Therefore

    N(S,T) = ∏_i N(S_i, T) + ∏_j N(S, T_j),    N(S, η) = N(η, T) = 1,

which is exactly the recursion satisfied by `sh` (thesis Proposition 4.4,
Hoffbeck–Moerdijk Proposition 3.1). So `N = sh` and the injection is a
bijection. ∎

Under this bijection the first shuffle `R_1` (copies of `T` on the leaves of
`S`, every white vertex crossed before every black one) is `A = V(S) × V(T)`,
the last one `R_N` is `A = ∅`, and a single percolation of a black vertex `w`
below a white vertex `v` removes the pair `(v,w)` from `A`. The poset of
shuffles is therefore the distributive lattice `J(V(S) × V(T)^op)` (read with
the complement `B = V(S)×V(T) \ A`, which is up-closed in `S` and down-closed
in `T`, `R_1` is `∅` and percolations add pairs; that is the orientation used
in `latex/extensiones/extensiones_I_reticulo.tex`). This is why the skeleton drawn in
the thesis is a lattice: `scripts/shuffle_poset.py` checks that the Hasse
diagram of this lattice is exactly the skeleton the thesis' code produces.

### Computing it

The recursion itself is the way to get the number "without doing the
combinatorics": memoised over pairs (subtree of `S`, subtree of `T`) it costs
`O(n_S · n_T)` big-integer multiplications, against an output that is
exponential. The thesis' `ShuffleLattice.sh` is this recursion without
memoisation; adding `functools.lru_cache` is the only change needed.
`scripts/shuffle_count.py` has the memoised version (`sh_recursive`), the
down-set count as an independent algorithm (`sh_downsets`), and a harness that
checks both against the thesis' breadth-first enumerator.

## 2. Closed forms for special families

Write `Ω_P(x)` for the order polynomial of a poset `P` (number of
order-preserving maps `P → {1, …, x}`).

- `sh(L_n, L_m) = C(n+m, n)` (thesis, section 4.2).
- `sh(S, L_n) = Ω_{V(S)}(n+1)`: the number of labellings of the vertices of
  `S` by `{0, …, n}` that weakly increase from the root to the leaves. It is a
  polynomial in `n` of degree `n_S` with leading coefficient `1/S!`, where
  `S! = ∏_v |{v' ≥ v}|` is the hook product of the tree poset
  (Hoffbeck–Moerdijk Proposition 3.5). The 2025 paper "Shuffle series"
  computes these polynomials for all series-parallel posets by an operadic
  calculus on generating functions.
- `sh(S, L_1) = |J(V(S))| = d(S)` with `d(S) = 1 + ∏_i d(S_i)`.
- Star `S = C_m[C_{k_1}, …, C_{k_m}]` (root with `m` vertices above it):
  `sh(S, L_n) = Σ_{i=1}^{n+1} i^m` (Faulhaber sum).
- Two stars with `m` and `m'` top vertices:
  `sh = (1 + 2^{m'})^m + (1 + 2^m)^{m'}` (each term of the recursion collapses
  because `sh(C_k, star_{m'}) = 1 + 2^{m'}`).

No closed formula in simple statistics of `S` and `T` is known for general
trees; Hoffbeck–Moerdijk state this as an open question, and Example 3.6 of
their paper shows that even `sh(S, L_n)` as a polynomial does not determine
`S`. Their Example 3.4 reports a pair of trees of heights 3 and 4 with 3089
shuffles, a prime, as a sign that no multiplicative formula exists.

## 3. Bounds

Everything follows from one monotonicity principle for `D(P) = |J(P)|`:

- **Deleting elements** of a poset can only lower `D` (restriction of
  down-sets to an induced subposet is surjective).
- **Deleting comparabilities** (keeping the elements) can only raise `D`
  (fewer constraints on the indicator function).

Apply this to `P = V(S) × V(T)^op`, i.e. to the posets `V(S)` and `V(T)`.

**Lower bounds** (add comparabilities, or drop vertices):

1. Replace `V(T)` by a linear extension, a chain on all `n_T` vertices:
   `sh(S,T) ≥ sh(S, L_{n_T}) = Ω_{V(S)}(n_T + 1)`, and symmetrically.
2. Do it on both sides: `sh(S,T) ≥ C(n_S + n_T, n_S)`. This improves
   Hoffbeck–Moerdijk's `C(h_S + h_T, h_S)` since `n ≥ h`, with equality for
   linear trees.
3. Keep only the leaves of `S`: `leaves(S) × V(T)^op` is `w_S` disjoint copies
   of `V(T)^op`, so `sh(S,T) ≥ d(T)^{w_S}`, and symmetrically `≥ d(S)^{w_T}`.
   In particular `sh(S,T) ≥ 2^{w_S w_T}`.

**Upper bounds** (remove comparabilities):

4. Partition `V(T)` into `w_T` disjoint chains `c` (each vertex joins the chain
   of its tallest child). Making the chains incomparable gives
   `sh(S,T) ≤ ∏_c Ω_{V(S)}(|c| + 1) = ∏_c sh(S, L_{|c|})`, and symmetrically.
5. Doing the same to `S` with chains `c'`:
   `sh(S,T) ≤ ∏_{c, c'} C(|c| + |c'|, |c|)`. Hoffbeck–Moerdijk Prop. 3.3 gives
   `sh ≤ ∏_{α,β} C(|α|-1+|β|, |β|) + ∏_{α,β} C(|α|+|β|-1, |α|) ≤ ∏_{α,β}
   C(|α|+|β|, |β|)` over *all pairs of branches* of the reduced trees, which
   overlap heavily; a chain partition uses each vertex once. On all 85² pairs
   with ≤ 7 vertices the chain-partition bound (4) is never worse than their
   intermediate bound, but we have no general proof of that comparison.

The two inequalities that replace `V(T)` by a chain are exact when `T` is linear (the others are not: claw against `L_1` gives 5 against 4 and 6), because then the chain,
the linear extension and the chain partition all coincide with `V(T)`.

### How tight

Measured exhaustively on all 85² pairs of trees with at most 7
vertices (`scripts/shuffle_count.py` reruns the random version):

| bound | worst ratio to the true count |
|---|---|
| chain-partition upper bound (4) | 8.77 |
| binomial product upper bound (5) | 372 |
| best lower bound (1 or 3) | 352 |
| binomial lower bound (2) alone | 4.40e+07 |
| max(binomial lower bound (2), 2^(w_S w_T)) | 2.29e+04 |
| Hoffbeck–Moerdijk lower bound | 2.51e+10 |
| Hoffbeck–Moerdijk intermediate upper bound | 6.83e+18 |
| Hoffbeck–Moerdijk final upper bound | 1.36e+24 |

On the annex example (296 shuffles): ours give `146 ≤ 296 ≤ 420`, theirs give
`10 ≤ 296 ≤ 1552` (intermediate bound) and `10 ≤ 296 ≤ 10^4` (final bound),
both on the reduced trees as their Cor. 4.5 prescribes.

The upper bound (4) is the useful one: it is a product of `w_T` order
polynomials of `S`, so it is a closed form once the shape of `S` is fixed,
and it is within one order of magnitude in every case tried. Lower bounds in
coarse statistics are inherently weak, as Hoffbeck–Moerdijk note, because the
count is really an antichain count and can jump by large factors when one
comparability is removed.

### Limits of any formula in coarse statistics

On the same exhaustive set, pairs of trees with identical
`(n_S, n_T, h_S, h_T, w_S, w_T)` already have counts differing by a factor
60 (two trees with 7 vertices, height 4 and width 4: a chain of three
vertices topped by a 4-star against itself gives 1 892 750 shuffles, a root
with three stumps and a 3-chain against itself gives 113 776 542). So no
bound expressed in vertex counts, heights and widths can be tighter than that,
and the gap grows with size. Adding `d(S) = sh(S, L_1)`, the number of
root-containing subtrees, as a statistic brings the worst spread down to a
factor 1.3 on this range, which suggests `d` is the right extra
invariant if someone wants to push closed-form bounds further.

## 4. Rank structure

Grade the lattice by `h(R) = |B_R|`, the number of percolations from `R_1`
(with `B_R` up-closed in `S`, down-closed in `T`, `R_1 = ∅`). The rank
generating polynomial `F_{S,T}(q) = Σ_R q^{h(R)}` satisfies the q-analogue
of the recursion,

    F(S,T) = Π_i F(S_i,T) + q^{n_S} Π_j F(S,T_j),      F(S,η) = F(η,T) = 1,

because `(r_S,r_T) ∈ B` forces the whole row `V(S)×{r_T}` (n_S pairs) into
`B`, after which `B` splits over the children of `T`, and `(r_S,r_T) ∉ B`
forces the column `{r_S}×V(T)` out, after which `B` splits over the children
of `S`. Complementation composed with the swap of coordinates is a bijection
between admissible sets for `(S,T)` and `(T,S)`, so `F_{T,S}` is the reverse
of `F_{S,T}`: the lattice of `T⊗S` is the dual of that of `S⊗T`.

Facts checked in `scripts/shuffle_rank.py` (all pairs of trees with ≤ 7
vertices, 85² pairs):

- `F` is **not always unimodal**. Smallest cases have `n_S + n_T = 8`:
  `S = L_2`, `T = root → v → {u, w → {x, y}}` gives
  `1,1,2,3,6,8,9,8,9,8,6,3,1` (65 shuffles); `S = L_2`,
  `T' = root → v → {u → u', w → w'}` gives `1,1,2,3,6,7,8,7,8,6,5,2,1` (57).
  Eight non-unimodal pairs in the range, none smaller. For two linear trees
  `F` is the Gaussian binomial `[n_S+n_T choose n_S]_q`, symmetric and
  unimodal, so trees behave worse than chains.
- `F` is symmetric in 127 of the 7225 pairs, exactly when `S = T` (85
  pairs) or both trees are linear (42 ordered pairs of distinct chains).
  Necessary condition: the coefficient of `q` is `w_S` and that of
  `q^{N-1}` is `w_T`, so symmetry forces `w_S = w_T`. Whether `S = T` or
  "both linear" are the only cases in general is open.
- Maximal chains of the lattice (percolation sequences `R_1 → R_N`) are the
  linear extensions of `V(S)^op × V(T)`. Linear trees: standard Young
  tableaux of an `n_S × n_T` rectangle (hook length formula). The 6-shuffle
  example has 2, Ejemplo 4.6 has 16, `St_2 ⊗ St_2` has 1064, the annex
  example has 4 634 056.
- Sperner property (largest antichain = largest level): holds in all 160
  unordered pairs with `n_S + n_T ≤ 8` and ≤ 1500 shuffles, including the
  non-unimodal ones. Open in general; distributive lattices need not be
  Sperner (Jacobson–Kézdy–Seif, Order 12 (1995)).

Literature: the distributive-lattice description is Hoffbeck–Moerdijk
Prop. 4.1 / Cor. 4.4, and their Remark 2.7 notes the symmetry reverses the
order. For `S` a corolla, `J(V(T))` is the poset of root-containing
subtrees; Jacobson–Kézdy–Seif give an 11-vertex tree where it is not
unimodal (the only one with ≤ 11 vertices), Brown (J. Integer Seq. 2019)
characterises the two-broom cases. `F_{S,L_m}` is Stanley's `U_{V(S),m}(q)`
(EC1 Prop. 3.5.1, Ex. 3.171). No prior work on ranks, unimodality, Sperner
or maximal chains of shuffle lattices was found.

Annex example levels from `R_1`: `1,2,5,11,18,28,37,43,42,37,29,21,12,7,2,1`
(16 levels, 929 covers).

## 5. Verification

`python3 scripts/shuffle_count.py` checks, with the repo's own code:

- `sh(L_n, L_m) = C(n+m, n)` for `n, m ≤ 6`;
- the README example (6) and the annex example (296);
- recursion = down-set DP = brute-force subset count on 300 random pairs,
  stumps included;
- recursion = size of the dictionary built by `ShuffleLattice` on 57 random
  pairs (the module's `igraph` import is stubbed so no install is needed);
- all bounds above on 400 random pairs.

Lean 4 (no Mathlib) proofs live in `lean/`: symmetry, the binomial formula
for linear trees, the two-star formula and `sh(S, L_1) = 1 + ∏ sh(S_i, L_1)`
in `ShuffleCount.lean`; the bounds `2^(w_S w_T) ≤ sh ≤ 2^(n_S n_T)`, the fact
that leaf edges never change the binary count, and the `k`-fold recursion
restricted to `k = 2` in `ShuffleTheorems.lean`; the counting content of the
lattice theorem in `ShuffleLattice.lean`; the rank polynomial laws in
`ShuffleRank.lean`; the family formulas and the chain/linear-extension
correspondence in `ShuffleFamilies.lean`. `scripts/check_all.sh` runs every
script and all six Lean files.

## Sources

- E. Hoffbeck, I. Moerdijk, *Shuffles of trees*, European J. Combin. 71
  (2018), 55–72. https://arxiv.org/abs/1705.03638 — Prop. 2.3, 3.1, 3.3,
  3.5, 4.1, Examples 3.4, 3.6.
- K. Ahmad, E. R. Dolores-Cuenca, K. Shabbir, *Shuffle series*, J. Algebraic
  Combin. 61 (2025). https://arxiv.org/abs/2311.08717 — `sh(S, L_n)` for
  series-parallel posets via generating functions.
- I. Moerdijk, *A mysterious tensor product in topology*,
  https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/moerdijk23.pdf
