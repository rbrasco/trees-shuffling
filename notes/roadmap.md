# Roadmap: extending the thesis

Goal: add genuine mathematical content on top of the submitted thesis
(*El producto tensorial de conjuntos dendroidales*, UB 2022) without touching
the submitted document. New mathematics goes into `latex/extensiones/`, new
code into `scripts/`, and this file tracks status.

Legend: [x] done and checked, [~] partially done, [ ] not started, [-] deferred.

## 1. The shuffle lattice theorem  [x]

Prove that shuffles of `S` and `T` are exactly the down-sets of
`V(S) × V(T)^op`, so `Sh(S,T)` is the distributive lattice
`J(V(S) × V(T)^op)`. Corollaries: unique minimum and maximum, one percolation
is one covering relation, the lattice is graded by the number of percolated
pairs, every maximal chain from `R_1` to `R_N` has length `|V(S)|·|V(T)|`.

- Proof: `notes/shuffle_count.md` section 1; LaTeX in `extensiones.tex` §1.
- Checked: `scripts/shuffle_count.py` (recursion = down-set count =
  brute force = thesis enumerator), `scripts/shuffle_poset.py` (down-set
  enumeration reproduces the thesis dictionary and skeleton, i.e. the Hasse
  diagram, on random pairs).
- Compiled with `tectonic` (`cd latex/extensiones && tectonic -X compile
  extensiones.tex`), which was installed on 2026-12-13; before that the file
  had only been checked for balanced environments and defined labels.

## 2. Counting  [x]

- [x] Monotonicity principle and the bounds it gives; comparison with
  Hoffbeck–Moerdijk Prop. 3.3 (`extensiones.tex` §2).
- [x] Impossibility of tight bounds in `(n, h, w)`; the invariant
  `d(S) = sh(S, L_1)` (`extensiones.tex` §2).
- [x] Closed forms for new families: tree against star
  `sh(S, St_m) = Σ_{A ∈ J(V(S))} |↑A|^m`, two stars, and the general
  "tree order polynomial" formula (`extensiones.tex` §3,
  `scripts/shuffle_families.py`).
  Lean: `sh_S_St`, `sh_L_St` in `lean/ShuffleFamilies.lean`.
- [x] Asymptotics for complete binary trees: `log₂ β(p,p) ~ c·4^p`, i.e. the
  count is `2^{Θ(|V(S)|·|V(T)|)}` for bushy trees
  (`extensiones.tex` §3, `scripts/shuffle_families.py`). The recursion is `sh_B_B` in Lean.

## 3. Shuffles up to symmetry  [x]

`Aut(S) × Aut(T)` acts on the lattice; count orbits by Burnside. Gives the
number of non-planar shuffles, which is what `Ω` (as opposed to `Ω_p`) sees.
(`extensiones.tex` §4, `scripts/shuffle_poset.py`.)

## 4. n-fold shuffles and non-associativity  [x]

Define `k`-fold shuffles, prove the recursion
`sh(S_1,…,S_k) = Σ_i ∏_j sh(S_1,…,S_i^{(j)},…,S_k)`, show that the iterated
binary product `(S⊗T)⊗U` only sees the 3-fold shuffles that are
pairwise-consistent on `(S,T)`, and exhibit the smallest asymmetric example
(`L_1, L_1, C_2`: 8 triple shuffles, 6 reachable from `(S⊗T)⊗U`, 8 from
`S⊗(T⊗U)`). Found on the way: for k ≥ 3 the leaf edges *do* change the
count (`sh(L_1,L_1,C_1) = 6` but `sh(L_1,L_1,C_2) = 8`), so the vertex-poset
encoding is only valid for k = 2; this is why `shk` in Lean lives on trees
with leaves. (`extensiones.tex` §5, `scripts/nfold_shuffles.py`.)

## 5. Homotopical filtration  [-]

Use a linear extension of the shuffle lattice to filter `Ω[S] ⊗ Ω[T]` and
show each step is a pushout of horn inclusions (Hoffbeck–Moerdijk §4,
Heuts–Moerdijk). Deferred: it needs the Cisinski–Moerdijk model structure,
which is outside the thesis' scope. `extensiones.tex` §6 states what would be
needed.

## 6. Tooling  [x]

- [x] Memoised exact count (`scripts/shuffle_count.py`).
- [x] Direct enumeration of shuffles as down-sets, with the Hasse diagram,
  replacing breadth-first search plus deduplication (`scripts/shuffle_poset.py`).
- [x] Lean (elan, Lean 4.36, no Mathlib). `lean/ShuffleCount.lean` proves
  symmetry, the linear-tree binomial formula, the two-star formula and
  `sh(S, L_1) = d(S)`, and checks the examples 6, 14, 296.
  `lean/ShuffleTheorems.lean` proves `2^(w_S w_T) ≤ sh(S,T) ≤ 2^(n_S n_T)`,
  that leaf edges never change the binary count (`sh_prune`), and that the
  k-fold recursion restricted to two trees is the thesis recursion
  (`shk_pair`). `scripts/check_all.sh` runs every script and both files.
- [x] Lean formalisation of the lattice theorem: `lean/ShuffleLattice.lean`
  (core Lean, no Mathlib). Vertices are paths, admissibility is a predicate
  on arbitrary lists of pairs, `shuffles S T` is a computable enumeration;
  proved: `length_shuffles` (= `sh S T`), `shuffles_sound`,
  `shuffles_complete`, `shuffles_inj`, `shuffles_nodup`, bundled as
  `lattice_theorem`. Checked on 2, 6, 10, 14, 50, 296.

## 7. Rank structure of the lattice  [x]

Found while finishing: the rank generating polynomial
`F_{S,T}(q) = sum_R q^{h(R)}` (`h` = percolations from `R_1`) obeys the
q-analogue `F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j)` of the
recursion, and `F(T,S)` is the reverse of `F(S,T)` (the lattice of `T⊗S` is
the dual of that of `S⊗T`). Consequences and checks, all in
`scripts/shuffle_rank.py`:

- [x] The lattice is in general neither rank-symmetric nor rank-unimodal:
  smallest counterexamples have `n_S + n_T = 8` (`L_2` against two 6-vertex
  trees; 8 non-unimodal pairs among all 85² pairs with ≤ 7 vertices).
- [x] Symmetric `F` occurs only for `S = T` or both trees linear
  (exhaustive, ≤ 7 vertices); general characterisation open.
- [x] Maximal chains = linear extensions of `V(S)^op × V(T)`; hook-length
  formula for linear trees checked; 4 634 056 for the annex example. Lean:
  `lean/ShuffleFamilies.lean` proves that covers add one cell and the
  chain/linear-extension correspondence (`linExt_maxChain`,
  `maxChain_linExt`).
- [x] Sperner property holds on all 160 small cases checked; stated as an
  open question.
- [x] Lean: `lean/ShuffleRank.lean` proves `sum_rankPoly` (= `sh`),
  `length_rankPoly` and the reversal law `rankPoly_reverse`; the annex
  sequence is checked by `#eval`.

## 7b. Shuffle series (Ahmad, Dolores-Cuenca, Shabbir)  [x]

Their arXiv:2311.08717 answers "linear tree against arbitrary tree" with
the shuffle series `SH(S)(x) = Σ sh(S, L_n) x^n`, computed on
series-parallel posets by Hadamard product and `f (1-x) g`. This is the
`T` linear case of our lattice theorem (`sh(S, L_n) = Ω_{V(S)}(n+1)`).
`scripts/shuffle_series.py` implements their calculus and checks it against
our order polynomial on all trees ≤ 7 vertices; `extensiones.tex` has an
Observación (Series de shuffles) relating the two and stating what the
two-tree theorem and the q-grading add. Eric Dolores-Cuenca asked by email
to be told if their theory is implemented here.

## 8. Drawing the lattice  [x]

- [x] `scripts/shuffle_poset_viz.py`: TikZ Hasse diagrams with the shuffle
  trees at the nodes (6- and 14-shuffle examples of the thesis), the 296
  lattice of the annex as a layered picture, a bar chart of its levels, a 2D
  SVG and an interactive 3D page in `viz/`. Nodes carry the thesis names
  `R_k`, obtained by matching trees against the thesis' `ShuffleLattice`.
  The 3D page rebuilds the figure on click (`Plotly.react`) instead of
  restyling a WebGL trace, which crashed the earlier root-level page.
  Note: the thesis' Ejemplo 4.6 uses S = L_2 with two leaves on top and
  T = the 2-corolla with a vertex on each leaf; the figure follows the thesis.
- [x] Figures integrated in `extensiones.tex` (section "El retículo dibujado");
  the document compiles to 16 pages with no warnings.
