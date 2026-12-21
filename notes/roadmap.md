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

- Proof: `notes/shuffle_count.md` section 1; LaTeX in `extensiones_I_reticulo.tex`.
- Checked: `scripts/shuffle_count.py` (recursion = down-set count =
  brute force = thesis enumerator), `scripts/shuffle_poset.py` (down-set
  enumeration reproduces the thesis dictionary and skeleton, i.e. the Hasse
  diagram, on random pairs).
- Compiled with `tectonic` (now `scripts/build_papers.sh`, which builds the
  overview and parts I–V), which was installed on 2026-12-13; before that the file
  had only been checked for balanced environments and defined labels.
- Lean: counting side in `lean/ShuffleLattice.lean` (`lattice_theorem`);
  dendroidal half (round 9) in `lean/ShuffleDendroidal.lean`: `reticulo`
  (`R ↦ B_R` bijection onto ideals of `V(S)^op × V(T)`, no hypotheses),
  `cor:reticulo` (i)-(iii) for stump-free trees (`exLe_iff_br_subset`,
  `isCover_iff_step`, `isCover_iff_add_one`, `step_card`), count
  `card_shuffles_eq_sh` (`S, T ≠ η`). Not stated: maximal-chain length
  `n_S n_T` as such, `cor:reticulo` (iv). IsSh terms = trees with
  pair-labelled edges (round 12): `lean/ShuffleTreeModel.lean`, `bijection`
  (any k, stumps and η allowed), `bijection2`; the composite with
  `reticulo` is not written (independent files).

## 2. Counting  [x]

- [x] Monotonicity principle and the bounds it gives; comparison with
  Hoffbeck–Moerdijk Prop. 3.3 (`extensiones_I_reticulo.tex`).
- [x] Impossibility of tight bounds in `(n, h, w)`; the invariant
  `d(S) = sh(S, L_1)` (`extensiones_I_reticulo.tex`).
- [x] The former conjecture "`c_1 F ≤ sh ≤ c_2 F` with `F` a function of
  `n, w, d` of both trees" is false, even adding `h` and with `T = L_2`
  fixed: amplification `A ↦ C_k[A,…,A]` of two 7-vertex trees with equal
  statistics (`extensiones_I_reticulo.tex`, §"Conteo", subsection "Tampoco con el número de ideales", Teorema `teo:noF`;
  `scripts/shuffle_coarse.py`; Lean `lean/ShuffleCoarse.lean`,
  `no_coarse_formula`, `no_coarse_formula_h`, `no_coarse_approx`).
  Open: growth of the worst ratio as a function of the number of vertices.
- [x] Lean formalisation of the counting section: `lean/ShuffleBounds.lean`
  (`sh_eq_D`, monotonicity lemma, all bounds of `teo:cotas` for every chain
  partition, HM comparisons; `hm_final_comparison` is for the particular
  partition `chainP`).
- [x] Closed forms for new families: tree against star
  `sh(S, St_m) = Σ_{A ∈ J(V(S))} |↑A|^m`, two stars, and the general
  "tree order polynomial" formula (`extensiones_I_reticulo.tex`,
  `scripts/shuffle_families.py`).
  Lean: `sh_S_St`, `sh_L_St` in `lean/ShuffleFamilies.lean`.
- [x] Asymptotics for complete binary trees: `log₂ β(p,p) ~ c·4^p`, i.e. the
  count is `2^{Θ(|V(S)|·|V(T)|)}` for bushy trees
  (`extensiones_I_reticulo.tex`, `scripts/shuffle_families.py`). The recursion is `sh_B_B` in Lean;
  the enclosure of `c` (certificates at `p = 12`) is `lean/ShuffleBinary.lean`.
  Open: a closed form for `c = 0.38799589…`.

## 3. Shuffles up to symmetry  [x]

`Aut(S) × Aut(T)` acts on the lattice; count orbits by Burnside. Gives the
number of non-planar shuffles, which is what `Ω` (as opposed to `Ω_p`) sees.
(`extensiones_I_reticulo.tex`, `scripts/shuffle_poset.py`.)
Lean: `lean/ShuffleBurnside.lean` (admissible-set side: action well defined,
Burnside's lemma, orbit quotient is a partial order, fixed ideals = ideals of
the quotient, table rows as `native_decide` examples) and
`lean/ShuffleBurnside2.lean` (`|Fix g| = |J(P/⟨g⟩)|` as a general theorem,
`fixCount_eq_quot`, `fix_quot_bijection`; `prop_burnside` is the paper's
formula with `P = V(S)^op × V(T)`) and `lean/ShuffleBurnsideDendroidal.lean`
(round 10, dendroidal side: relabelling action `tact` of `Aut S × Aut T` on
shuffles as trees, `br_tact`, `vact`, `tact_eq_vact`,
`prop_burnside_dendroidal`, `burnside_relabel`; vertex-path encoding).
Not formalised: literal identification with `prop_burnside`'s encoding
(via `vmap`/`prn`), and `Aut S → Aut V(S)` onto for reduced trees ([HM] Cor 4.5).

## 4. n-fold shuffles and non-associativity  [x]

Update: `extensiones_V_asociatividad.tex` §"Shuffles de varios árboles" now also has, for
`λ_L = Σ_{R'∈Sh(S,T)} sh(R',U)` and `λ_R`: the three-term recursions
(`Lcount_rec`, `shk_rec3`) and a shuffle-free recursion (`lam2`); `λ_L ≤ sh`
for `U` without stumps, with equality iff `S = η`, `T = η` or `U` linear
(`Lcount_eq_shk_iff`); three corollas (`2^m+2^n+2^p`, `2+2^m+2^n`,
`2+2^n+2^p`); minimality of `(L_1, L_1, C_2)`; the stump remark corrected
(for `(L_1, L_1, C_2[C_0,C_0])`: 35 triple shuffles, all vacuously
consistent, 33 with maximal paths, 27 distinct iterated, sum 28). Lean:
`lean/ShuffleAssoc.lean`; script `scripts/shuffle_assoc.py`.
[x] New (§`sec:aislamiento`–`sec:abierto`): monotonicity and strict growth of
`λ_L` when adding root leaves to `S`; isolation of the coincidences
`λ_L = λ_R` (`teo:aislamiento`); `conj:asoc` for `S`, `U` corollas
(`corol:conjcorolas`, uses `prop:iterado`, paper only); the infinite family
`(C_2[L_k,η], C_2, C_2)` with `λ_L = λ_R = (k+2)(k+3)(2k+5)/3`
(`teo:familia`), whose size distributions differ (`teo:familiaformas`, paper
only: minimum size `k+7`, 4 in L vs 2 in R). Lean `lean/ShuffleAssoc2.lean`;
script `scripts/shuffle_assoc2.py` (≈5.4M triples, 22 non-trivial
coincidences, all with different size distributions).
[x] New (§`sec:assoc3`–`sec:assoc3abierto`): for `U = C_p`, `L(S,T,C_p)` is
the fixed-point set of any transitive group of leaf permutations of `C_p`
(`teo:fijos`), hence a sublattice of the exchange order (`corol:subreticulo`;
not convex, `obs:noconvexo`), and mod-`p` congruences of all invariant
statistics (`corol:congruencias`); for `(S, C_n, C_p)`, formulas for `P_L`,
`P_R` (`teo:formulas`, `corol:trespartes`) and separation criteria
(`teo:criterios`, `corol:aridades`, `corol:L1`). Lean
`lean/ShuffleAssoc3.lean` (`Lcount_CC`, `Rcount_CC`, `assoc_CC_iff`,
`Phi_mod`, `Rcount_CC_mod`, `shk_C_mod`, `fermat2/3/5/7`); script
`scripts/shuffle_assoc3.py` (88 coincidences; the 273 of the exploratory run
are not all reproduced independently).
[ ] Open: conjecture `conj:asoc` (shape multisets of the two bracketings agree
iff `η` among the three, `S ≅ U`, or `S`, `U` linear; checked on 1322
small triples (5750 in an exploratory run, not in the repo), and on the 22
coincidences of the search) and its strengthening `conj:tamanos` (size
polynomials differ); description of the triples with `λ_L = λ_R`
(`preg:coinciden`; `conj:tamanos` proved for `n = p` (`teo:tamnp`, §`sec:tam`: all `(S, C_p, C_p)` and `(C_p, C_p, U)`; Lean `ShuffleAssoc4.lean`, script `scripts/shuffle_assoc4.py`), open for `n ≠ p` and in general (extended search `scripts/shuffle_assoc4_big.py`: 457 coincidences, all separated); is `L(S,T,U)` always a sublattice, and is
there an analogue of `teo:fijos` for non-corolla `U`?; the corolla pattern of the eight small examples does not
persist, e.g. 616 for `(C_1[C_2[L_2,η]], L_1, C_1[C_2[L_1,η]])`); identification
with maximal dendrices beyond the `(L_1,L_1,C_2)` example (starting point:
Heuts–Moerdijk Prop. 4.30, which states that the comparison map is a normal
mono, proof left as an exercise). The example `ex:noasoc` is Heuts–Moerdijk
Ex. 4.27; pinpoints verified.
[x] New (round 4, §`sec:kgraduado`): q-recursions for `inv`, `coinv`, `κ` on
k-fold shuffles (`prop:kqrec`, `corol:kqprop`), two-variable inversion law
(`prop:kinversion`), constant `N = inv + coinv` iff all arities equal
(`teo:kN`); exchange order: bounded partial order, exchanges are covers,
self-dual under reversal, blocks are intervals (`prop:korden`,
`prop:kbloques`); graded iff all trees linear or `k = 3` with constant
arities `p`, `p+m-1`, `m` (`teo:kgraduado`, rank `κ`); linear case is the
Bennett–Birkhoff multinomial lattice. Lean `lean/ShuffleKRank.lean`
(polynomial side only); script `scripts/shuffle_krank.py`.
[x] Proved (round 5): `teo:kreticulo` (former `conj:kreticulo`): the exchange
order is always a lattice; order = inclusion of branch inversion sets, join =
lazy shuffle (`prop:kfamilias`, `defi:kperezoso`, `lema:kperezoso`,
`lema:kclave`, `corol:kmultinomial`, `obs:kproducto`, `obs:kpares`), after
Björner's inversion-set proof for the weak order. Lean:
`lean/ShuffleKLattice.lean` (abstract `GreedySystem`; 8 `native_decide`
examples) and `lean/ShuffleKLatticeTrees.lean` (`exchange_isLattice` for
actual k-fold shuffles, no `native_decide`); script `scripts/shuffle_klattice.py`.
`lean/ShuffleKOrder.lean` adds `prop:korden` (ii)-(iv) (`step_isCover`,
`rmin_le`, `le_rmax`, `inv_empty_iff`, `inv_full_iff`, `reverse_antiIso`),
meet by reversal (`meetRev_isGLB`) and `prop:kfamilias` (i)/(ii)
(`word_agree`, `consistent_iff_word`).
`lean/ShuffleKOrderLinear.lean` (round 9) adds `prop:korden` (v) (`isSh_iff_word`,
`korden_v_iso`, `words_isLattice`, `graded_by_inv`) and `cover_iff_step`.
`lean/ShuffleRemarks.lean` (round 11) certifies `obs:kproducto`
(`kproducto_product_join`, `kproducto_not_image`, `kproducto_join`) and
`obs:kpares` (`kpares`, word-level reading) by `decide`/`rfl`.
`lean/ShuffleTreeModel.lean` (round 12): Sh terms = trees with k-tuple
edges (`ShTree ts`, 11 conditions; `bijection ts`, any list of trees incl.
stumps and η; reading choices in §`sec:verificacion`); the
exchange order is not transported to `ShTree`.
Paper only: the ideal wording of `obs:kpares`.


Define `k`-fold shuffles, prove the recursion
`sh(S_1,…,S_k) = Σ_i ∏_j sh(S_1,…,S_i^{(j)},…,S_k)`, show that the iterated
binary product `(S⊗T)⊗U` only sees the 3-fold shuffles that are
pairwise-consistent on `(S,T)`, and exhibit the smallest asymmetric example
(`L_1, L_1, C_2`: 8 triple shuffles, 6 reachable from `(S⊗T)⊗U`, 8 from
`S⊗(T⊗U)`). Found on the way: for k ≥ 3 the leaf edges *do* change the
count (`sh(L_1,L_1,C_1) = 6` but `sh(L_1,L_1,C_2) = 8`), so the vertex-poset
encoding is only valid for k = 2; this is why `shk` in Lean lives on trees
with leaves. (`extensiones_V_asociatividad.tex`, `scripts/nfold_shuffles.py`.)

## 5. Homotopical filtration  [-]

Use a linear extension of the shuffle lattice to filter `Ω[S] ⊗ Ω[T]` and
show each step is a pushout of horn inclusions (Hoffbeck–Moerdijk §4,
Heuts–Moerdijk). Deferred: it needs the Cisinski–Moerdijk model structure,
which is outside the thesis' scope. `extensiones_0_resumen.tex` (§"Trabajo futuro") states what would be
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
- [~] Symmetric `F`: proved that `F` palindromic ⇔ `F_{S,T} = F_{T,S}`,
  sufficiency (`S = T`, both linear), `c_1 = w_S`,
  `c_2 = C(w_S,2) + a_S + w_S r_T`, the resulting necessary conditions, and
  the full classification when one tree is linear or a star `St_m`, `m ≥ 2`
  (`extensiones_II_rangos.tex` §"Simetría"; Lean `lean/ShuffleSymmetry.lean`,
  `palindromic_chain_iff`, `palindromic_star_iff`). General conjecture
  (`conj:simetria`: only `V(S) ≅ V(T)` or both linear) checked exactly up to 9
  vertices per tree and by a rigorous modular test up to 13
  (`scripts/shuffle_symmetry.py` up to 12; `scripts/shuffle_symmetry2.py
  --hash13`, a generated C program, up to 13). Open in general.
  [x] New (§`sec:primeradif`): small ideals only see the top of `S` and the
  bottom of `T` (`lema:local`, `cor:truncacion`); first-difference theorem
  `teo:primeradif` and criterion `cor:criterio`; stems (`teo:tallos`), same
  top with different stems (`cor:mismacopa`), brooms (`prop:escobas`, `m ≥ 2`),
  `c_3` (`prop:c3`), `Y` vs `C_2[L_2,L_c]` (`prop:Yaranas`); the conjecture
  holds for caterpillars, spiders and mixed pairs (`teo:orugas`,
  `teo:aranas`, `teo:mixto`, `cor:orugasaranas`); mean rank gives no order.
  Lean `lean/ShuffleSymmetry2.lean` (truncation, root step, stems,
  non-palindromicity in `cor:mismacopa` and `prop:Yaranas`; the poset-level
  results are paper only).
  [x] New (§`sec:segundadif`): second stem coefficient (`teo:tallo2`),
  second-order difference (`teo:segunda`, `cor:segunda`), chain tops
  (`lema:multicadenas`); the family `C_1^{k-1}[C_2[L_a,L_b]]` vs
  `C_1^{k'-1}[C_2[L_k,L_k]]` closed (`prop:famBlejos`, `lema:E`,
  `prop:famBcerca`), hence the conjecture for stemmed spiders
  (`teo:aranastallo`); brooms `C_1^k[St_m]` closed for `k ≤ 2`
  (`prop:escobas2`, `cor:escobas12`), checked up to 21 vertices for all `k`.
  Lean `lean/ShuffleSymmetry3.lean` (`rankPolyT`, `eqBelow_rankPolyT`,
  `not_palindromic_famB2`, `not_palindromic_famB3`); script
  `scripts/shuffle_symmetry3.py`.
  [x] New (§`sec:escobas`): brooms closed for every stem, `teo:escobas3`
  (`lema:tallo3`, `lema:clase`, `corol:Es`, `prop:reduccion`,
  `lema:integral`, `lema:fondo`, `prop:grande`, `corol:medio`,
  `prop:pequeno`, `obs:cercanos`, `obs:simevid4`); computer-assisted: the
  small regime `m ≤ 7` (`prop:pequeno`) is a finite search in
  `scripts/shuffle_symmetry4.py`. Lean `lean/ShuffleSymmetry4.lean` (stem
  stabilisation, uniqueness of `k`, `ideals_B1..B6`, `trunk2/5/6_impossible`,
  `not_palindromic_E1/E2`). [ ] Open: `conj:simetria` in general;
  formalising the search and the combinatorial part of `teo:escobas3`.
  [x] Round 14 (§`sec:tallolargo`): `teo:aranastallo2` (one tree with at
  most one branching vertex suffices), `corol:w2` (w ≤ 2), `teo:largos`
  (`C_1^k[X]`, `k ≥ n_X-1`; `lema:desc`, `cor:desc`); `scripts/shuffle_symmetry5.py`,
  `lean/ShuffleSymmetry5.lean`. [ ] Open: `C_1^k[X]` with `k ≤ n_X-2`; case (B)
  for tops with `ν_2(X)=0` that are not stars; separation beyond 14 vertices.
  [x] Round 18 (§`sec:tallolargo`): `teo:sim6B` (case (B) never occurs: factorisation
  `lema:sim6fact`, levels 3..7, by hand), `cor:sim6largos` (`conj:simetria` for `C_1^k[X]`,
  `k ≥ n_X-1`, `n_X ≤ 16`), `cor:sim6umbral` (`k ≥ max(μ_X+1,6)`: companions are `C_1^k[Z]`),
  `obs:sim6escobas` (`teo:escobas3` by hand except nine pairs `(m,k)`); `scripts/shuffle_symmetry6.py`,
  `lean/ShuffleSymmetry6.lean`. [ ] Open: case (A) for `n_X ≥ 17`; case (a) of `prop:reduccionX`
  for `max(μ_X+1,6) ≤ k ≤ n_X-2`; the nine broom pairs.
- [x] Maximal chains = linear extensions of `V(S)^op × V(T)`; hook-length
  formula for linear trees checked; 4 634 056 for the annex example. Lean:
  `lean/ShuffleFamilies.lean` proves that covers add one cell and the
  chain/linear-extension correspondence (`linExt_maxChain`,
  `maxChain_linExt`); `lean/ShuffleSemantics.lean` proves
  `maxChainCount_eq_linExtCount`.
- [x] New chain results (`extensiones_III_cadenas.tex` §"Cadenas maximales",
  `scripts/shuffle_chains.py`): `e(S,T) = e(T,S)`, Knuth's hook formula for
  `e(S,C)`, product lower bounds, existence of `γ(S) = lim e(S,L_n)^{1/n}`
  with `e(S,C) ≤ γ(S) ≤ n_S^{n_S}`; walk model `e(St_a, L_n) = |Exc_a(n)|`,
  hence Catalan (`a = 1`) and Kreweras (`a = 2`); `e(St_a, L_2) = 2^a (a!)^2`
  (Lean `lean/ShuffleChains.lean`, `linExtCount_St_L1`).
  [x] Proved: `γ(S) = n_S^{n_S}` (Thm. `teo:gamma`, staircase of words;
  `e(S,L_n) = n_S^{n_S n - O(√n log n)}`) and
  `e(S,T) ≥ e(S,C)^{n_T} e(T,C)^{n_S}` (Prop. `prop:cadenasprod`, formerly Thm., induction on
  forests); `scripts/shuffle_growth.py`. Lean: `lean/ShuffleGrowth.lean`
  (word model, integer bounds), `lean/ShuffleChains2.lean` (symmetry, hook
  formula, product bounds, supermultiplicativity, walk model, word-model link
  `linExtCount_L_word`, `linExtCount_L_growth`), `lean/ShuffleChainBounds.lean`
  (`prop:cadenasprod`: `linExtCount_ge_prod`, `forest_ge_prod`; `lema:bosques`).
  `lean/ShuffleLimits.lean` (round 10): `fekete`, `gamma` (`γ(S) = n_S^{n_S}`
  in ε–N form over `Rat`, word model; tree link `linExtCount_L_word` cited).
  `lean/ShuffleRemarks.lean` (round 11): the uniform estimate with explicit
  error term, `gamma_error` (`m^{mn-E(n)} ≤ e(n) ≤ m^{mn}`, `m ≥ 2`,
  `n ≥ max(1,D)`, `E(n) = m(⌊√n⌋+2)(2D+1+⌈log_m(mn+1)⌉)`; word model).
  Not formalised: Kreweras closed forms.
  [x] Proved (round 4): positive correlation `e(S,T) ≥ (n_S n_T)!/∏ h_v h_w`
  (`cor:correlacion`; `preg:correlacion` removed) from `teo:correlacion`
  (`e(X^op × Q)/(Nm)! ≥ ∏ u_a^{-m} (e(Q)/m!)^N` for any finite posets, by a
  change of variables in the order polytope; `lema:volumen` = Stanley 1986)
  and its q-refinement `prop:qcorrelacion`. Credit: with `|Q| = 1` these are
  Björner–Wachs (JCTA 1989, Thm 6.3) and Reiner's inequality (Chan–Pak–Panova,
  SIDMA 2023, Thm 5.1), same proof as Chan–Pak arXiv:2311.02743 Thm 6.4/Cor 6.5.
  `teo:cadenasprod` demoted to `prop:cadenasprod` (subsumed). Lean
  `lean/ShuffleCorrelation.lean` (the injection) and
  `lean/ShuffleChainBounds.lean` (the coefficientwise count of
  `prop:qcorrelacion` for any finite posets: `qcorrelacion`,
  `qcorrelacion_tree`); paper only: `t → 1^-`, volume argument; script
  `scripts/shuffle_correlation.py`.
  [x] Proved (round 5): correlation of rows and columns for two arbitrary
  finite posets, `teo:correlacion2` (`e(X×Q)/(nm)! ≥ (e(X)/n!)^m (e(Q)/m!)^n`),
  via the discrete `teo:correlacion2disc` (Shepp 1980 method:
  Ahlswede–Daykin, Karlin–Rinott marginals, monotone Rosenblatt map, K → ∞).
  Lean `lean/ShuffleCorrelation2.lean` (combinatorial steps + three
  certified non-forest pairs) and `lean/ShuffleLimits.lean` (round 10: the
  step K → ∞, `correlacion2_of_discrete`, with `teo:correlacion2disc` and the
  `lema:polorden` expansion as hypotheses); script `scripts/shuffle_correlation2.py`.
  `lean/ShuffleCorrelationFull.lean` (round 11): `correlacion2disc` and
  `correlacion2` fully formalised for all finite posets (encoded as relations
  on `{0..p-1}`), with `AD_box` (`lema:AD` on `[K]^j`), `marginales`,
  `dominancia`, `polorden`, `ebar_top`; column-by-column coupling
  (`main_ind`, `col_step`, `quant_fiber`, `lim_d`) instead of the continuous
  transport. `lean/ShuffleCorrelationTrees.lean` (round 12):
  `correlacion2_op` (`X^op × Q` form), `linExtCount_eq_lin`
  (`e(S,T) = e(V(S)^op × V(T))`), `correlacion_trees` (second form of
  `cor:correlacion`), `obs:correlacion2b` (i) equality for m = 1 / n = 1 and
  symmetry, (iv) antichain equality, 4/3 example. Not formalised: AD for
  arbitrary lattices, continuous `lema:transporte`, `obs:correlacion2b` (i) comparison with BW, (ii), (iii),
  (iv) multiplicativity / 970-pair minimum / strictness.
  [x] Round 13: hook form of `cor:correlacion` in Lean
  (`lean/ShuffleCorrelationHooks.lean`: `correlacion_hooks(_rat)`,
  `correlacion_hooks_poset`); last clause of the corollary reworded (only
  the second form extends to an arbitrary poset `Q`).
  [x] Round 15: symmetric discrete version
  `Ω_{X×Q}(K)K^{nm} ≥ Ω_X(K)^m Ω_Q(K)^n` (`eq:simetrica3`) proved when X or Q
  is arborescent (`teo:simetrica3`, `cor:arboles3`: Rosenblatt-free proof of
  `teo:correlacion2` for these pairs; `teo:acotada3`, `lema:harris3`,
  `lema:riemann3`, `lema:PM3`, `lema:estrella3`, `lema:dual3`); evidence
  `obs:evid3`, q-version `obs:q3` (computed). `lean/ShuffleCorrelation3.lean`
  (`riemann`, `star_bound`, `simetrica_star`, `simetrica_C2`);
  `scripts/shuffle_correlation3.py`.
  [x] Round 17 (`scripts/shuffle_correlation4.py`, `lean/ShuffleCorrelation4.lean`): `eq:simetrica3`
  for all K when |X|,|Q| <= 5 or |X| <= 6, |Q| <= 4 (`teo:pequenosC4`: 620 pairs, certificates
  `lema:certC4`; N×N, N×K_{2,2}, K_{2,2}×K_{2,2} in Lean); (M) for posets with <= 11 elements
  (`corol:MC4`, `lema:bloquesC4`); class of (S)+(M) closed under the operations of F
  (`prop:cierreC4`); failed generalisations `obs:fallosC4` ((R_{r,k}) false for k >= 2);
  `conj:monotonaC4` (implies `conj:simetrica3`).
  [ ] Open: `conj:simetrica3` for connected posets with neither maximum nor minimum
  (N, K_{2,2}, ... beyond the ranges above), `conj:monotonaC4`; (M)
  for all posets; the q-version (`obs:q3`); equality cases (antichain only,
  in the tested range); the polynomial correction exponent `n^{-α}`.
- [x] Sperner property holds on all 160 small cases checked (obs:sperner).
  [x] Answered negatively (Thm. `teo:nosperner`, splitting lemma
  `lema:separa`): `(C, T*)` (12 vertices; not ours: `T* = T_3` of Vince–Wang,
  Order 24 (2007), whose antichain for m = 3 is our `A_{y;7,8}`; probably also
  the distributive lattice of Jacobson–Kézdy–Seif, Order 12 (1995), not read) and the
  new `(L_2, T_10)`, `(L_2, T'_10)` (the latter with unimodal F). Minimum
  `n_S + n_T = 12`; positive families
  (`prop:spernerfam`). `scripts/shuffle_sperner.py`; Lean
  `lean/ShuffleSperner.lean` (`not_sperner_*`, `sperner_L2_T6`, `sperner_L2_T6b`,
  kernel `decide`).
  [x] Part 2 (§`sec:sperner2`, `scripts/shuffle_sperner2.py`, Lean
  `lean/ShuffleSperner2.lean`: `not_sperner_L2_T11a`, `not_sperner_L2_T11b`):
  the 19 large pairs at 12 are Sperner by order-matchings (Stanley, Topics,
  Prop. 4.4), so the list at 12 is complete (`teo:sperner12`, computed);
  n_S + n_T = 13: 11181/11185 pairs checked, non-Sperner only (C, T*) and 15
  (L_2, T) (`obs:sperner13`; 4 huge pairs unchecked). S = L_2: counts 0, 2, 15,
  54, 158 for n_T <= 9..13 (`obs:L2datos`); proved `lema:separaideal`,
  `lema:L2`, `prop:hojaraiz`, `lema:tallo`, `prop:tallosL2` ((L_2, C_1^m[T_10])
  not Sperner for 0 <= m <= 13; Sperner computed for 14..22).
  [x] Round 13 (§`sec:estrellas`, `scripts/shuffle_stars.py`, Lean
  `lean/ShuffleStars.lean`; round 14: general Lean proof for all a in
  `lean/ShuffleStarsGeneral.lean`): `teo:L2estrella` ((L_2, St_a) Sperner for all a,
  width = central trinomial coefficient; hence (St_1, St_a)); `lema:coordestrellas`
  coordinates, `lema:mitadsuperior`; computed (L_m, St_a) a <= 15 and (St_a, St_b)
  up to (St_2, St_10) (`obs:estrellasnuevas`).
  [x] Round 14 (§`sec:cubos`, `scripts/shuffle_stars2.py`, Lean
  `lean/ShuffleStars2.lean`): (L_3, St_a) Sperner for a <= 400 (two-cube statement:
  slicing reduction to the top values `corol:reduccion` + exact symmetrized flow,
  `teo:calculo`); `teo:unimodal` (N_K largest level, all a >= 5); `obs:mgeneral`
  ((L_m, St_a) Sperner for m <= 10, small a).
  [x] Round 15 (§`sec:cubos`, `scripts/shuffle_stars3.py`, Lean
  `lean/ShuffleStars3.lean`): (L_3, St_a) Sperner for ALL a (`teo:L3todo`: cascade
  `teo:cascada` + analytic lemma `lema:analitica`, given only the computed
  base cases a <= 28; the product theorem `teo:producto` (Harper; Hsieh-Kleitman) is now
  proved in the paper and `teo:productocadenas` is its corollary).
  [x] Round 15 star-star line (§`sec:estrellasestrellas`, `scripts/shuffle_stars4.py`,
  Lean `lean/ShuffleStars4.lean`): (St_a, St_b) = two glued products (`lema:pegado`);
  (St_2, St_b) Sperner for b <= 400 (`teo:reduccionSt2` two-layer reduction +
  `corol:reduccion2` + computed top values, `teo:St2calculo`; closed for all b in Round 16); (St_a, St_b) computed
  b <= 60, 14, 7 for a = 2, 3, 4 (`obs:Stab`).
  [x] Round 16 (§`sec:estrellasestrellas`, `scripts/shuffle_stars5.py`, Lean
  `lean/ShuffleStars5.lean` and `lean/ShuffleProduct.lean`): (St_2, St_b) and (St_b, St_2)
  Sperner for EVERY b (`teo:St2todo`: cascade `teo:cascadaD` on D^b = (B_2 + top)^b +
  analytic lemma `lema:analiticaD`, constants checked in exact rational arithmetic;
  given computed: PEN + LC of D^3, D^4, D^5, Delta(8,.) and top values 9 <= b <= 87);
  `teo:St2calculo` (b <= 400) is now an independent check. `teo:producto` proved in
  Lean in general (`ShuffleProduct.lean`).
  Open: `conj:nmp` and `conj:nmp2` (no longer needed); general m; `preg:sperner2`
  (every S has a non-Sperner partner? a pair with n_S, n_T >= 3? `(St_a, L_n)` for
  n >= 6?), `conj:L2` (spiders, <= 2 leaves; infinitely many T), `conj:estrellas` for
  (L_m, St_a) with m >= 6, a >= 2 (`conj:Dmbis`) and (St_a, St_b) with a >= 3 beyond the computed ranges.
  [x] Round 17 (§`sec:L4`, `scripts/shuffle_stars6.py`, `lean/ShuffleStars6.lean`): (L_4, St_a) and
  (St_a, L_4) Sperner for EVERY a (`teo:L4todo`: `lema:capas`, `teo:induccion`, displacement
  `teo:desplazamiento`, `lema:analitica4`; computed a <= 8, 212 exceptional pairs, criterion
  81 <= a <= 419). Open: (L_m, St_a) for m >= 5 (`conj:Dm`).
  [x] Round 18 (§`sec:L4`, `scripts/shuffle_stars7.py`, `lean/ShuffleStars7.lean`): (L_5, St_a) and (St_a, L_5)
  Sperner for EVERY a (`teo:L5todo`, given `teo:L4todo` and the computed cases: `teo:cascadalarga` long cascade
  with profile, `lema:familias`, `lema:analitica5`, `corol:criterio5todo`, 262 max-flows). `prop:m7`: `D_m` fails
  in the lower band for m >= 7, so `conj:Dm` is restricted to 3 <= m <= 6 (false for m = 7, 8); `conj:Dmbis`
  (j-layer version, `obs:capasj`) is open. [ ] Open: (L_m, St_a) for m >= 6.
- [x] Lean: `lean/ShuffleRank.lean` proves `sum_rankPoly` (= `sh`),
  `length_rankPoly` and the reversal law `rankPoly_reverse`; the annex
  sequence is checked by `#eval`. `lean/ShuffleSemantics.lean` proves that
  the coefficients of `rankPoly` are the level sizes
  (`coeff_rankPoly_height`) and that `upCounts` lists `|↑A|` over the ideals
  (`upList_perm_upCounts`).
- [ ] Unimodality: no characterisation; no characterisation of Sperner pairs either.

## 7b. Shuffle series (Ahmad, Dolores-Cuenca, Shabbir)  [x]

Their arXiv:2311.08717 answers "linear tree against arbitrary tree" with
the shuffle series `SH(S)(x) = Σ sh(S, L_n) x^n`, computed on
series-parallel posets by Hadamard product and `f (1-x) g`. This is the
`T` linear case of our lattice theorem (`sh(S, L_n) = Ω_{V(S)}(n+1)`).
`scripts/shuffle_series.py` implements their calculus and checks it against
our order polynomial on all trees ≤ 7 vertices; `extensiones_I_reticulo.tex` has an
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
- [x] Figures integrated in `extensiones_I_reticulo.tex` (section "El retículo dibujado");
  the document compiles (42 pages after integrating the 2026-12 results) with no warnings.
