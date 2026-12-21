# Lean checks

`ShuffleCount.lean` is a core-Lean-4 file (no Mathlib) that defines trees by
their vertex poset, the shuffle-count recursion `sh`, and proves:

- `sh_comm`: symmetry of the count;
- `sh_L_L`: linear trees give binomial coefficients;
- `sh_St_St`: two stars give `(1+2^b)^a + (1+2^a)^b`;
- `sh_d`: `sh(S, L_1)` counts root-containing subtrees;
- the thesis examples (6 and 296) and Hoffbeck–Moerdijk's 14 by evaluation.

Build everything with the toolchain installed through `elan` (Lean 4.36,
pinned in `lean-toolchain`):

    cd lean && lake build

A successful build means every theorem checked (see "Structure" below). The counting content of the lattice
theorem is formalised in `ShuffleLattice.lean` (below); the bijection with
shuffles as terms is in `ShuffleDendroidal.lean`, and the equivalence of
those terms with the paper's trees with tuple-labelled edges in
`ShuffleTreeModel.lean` (both below).

## Structure (Lake project)

`lean/` is a Lake project (`lakefile.toml`, `lean-toolchain`; core Lean 4.36,
no Mathlib). The files `ShuffleX.lean` cited by the paper are its modules
`ShuffleX`. They used to be standalone, each with literal copies of the
definitions and lemmas it needed from other files (in its own namespace); those
copies are gone. Every declaration now has exactly one source: a cited file
imports the cited files it builds on (e.g. `ShuffleKOrder` imports
`ShuffleKLatticeTrees`, `ShuffleSymmetry3` imports `ShuffleSymmetry2`) and the
shared modules in `Shuffle/` (`Shuffle/Count.lean`, `Shuffle/Theorems.lean`,
`Shuffle/Lattice.lean`, …). A module `Shuffle/X.lean` holds, unchanged, the part
of `ShuffleX.lean` that other files had copied when importing all of
`ShuffleX` was not possible (it would bring a clashing variant, e.g. a second
`Tree.size`); its header lists the files that use it. What remains in a cited
file is the material written for it, after its imports.

Namespaces. Because the copies are now shared, the per-file namespaces
(`ShuffleLattice`, `ShuffleSemantics`, `ShuffleGrowth`, `ShuffleDendroidal`,
…) are dropped: `ShuffleLattice.Tree.lattice_theorem` is now
`Tree.lattice_theorem`, `ShuffleGrowth.e_upper` is `e_upper`, and so on.
Unqualified names are unchanged, as are the inner namespaces (`Tree`, `PTree`,
`KLattice`, `GreedySystem`, `Dendro`, `FinGroup`, `Corr`, …). Exceptions: the
own material of `ShuffleBounds.lean` and `ShuffleCorrelation2.lean` keeps the
namespaces `ShuffleBounds` and `ShuffleCorrelation2` (their `Trans` and `Inv`
would clash with Lean core), and `ShuffleTreeModel.lean` (namespace
`TreeModel`) shares nothing and is unchanged.

Checks. `scripts/check_all.sh` builds the project and prints the messages of
each module; `scripts/lean_axiom_audit.sh` reports, for every module, the
theorems it defines and their axioms (and, for a cited file, also those of
everything it imports from the project). `scripts/lean_decl_compare.sh`
compares every declaration (name, type, and the value of each def, up to the
dropped namespaces) with the standalone files of commit `924baba`.

`ShuffleTheorems.lean` is a second core-Lean-4 file:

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
proved in `ShuffleSemantics.lean` (below).

The following files build on the ones above (wherever `L n` appears it has
`n+1` vertices, so `L 1` is the paper's `L_2`). Where a description says that a
file "copies" material from another one, the material is now imported (see
"Structure" below). None uses `sorry` or axioms beyond
`propext`, `Classical.choice`, `Quot.sound`; `native_decide` occurs only in
`example`s.

`ShuffleSemantics.lean` connects the recursive definitions to the lattice.
`cntLen_shuffles` proves that coefficient `k` of `rankPoly T S` is the number
of admissible sets (Lean orientation: down-closed in `S`, up-closed in `T`) of
size `k`, and `coeff_rankPoly_height` that coefficient `k` of `rankPoly S T`
is the number of shuffles of height `k` (paper, Prop. `prop:qrec`).
`ideals S` enumerates the ideals of `V(S)` (`ideals_sound`, `ideals_complete`,
`length_ideals`), `upList_perm_upCounts` shows that `upCounts S` is, as a
multiset, the list of `|↑A|`, hence `sh_S_St_ideals`; and
`maxChainCount_eq_linExtCount` proves that the computable count of maximal
chains of the enumerated lattice equals the count of linear extensions.

`ShuffleBinary.lean` treats complete binary trees (Lean `B p` is the paper's
`B_{p+1}`, `beta p q` is `β(p+1,q+1)`, `betaη` is the paper's `β`): the
recursion and symmetry, the inequalities `beta_sq_le_succ_right`,
`beta_diag_succ`, `beta_diag_mono`, `beta_le_two_mul_max_sq`,
`beta_le_two_pow`, the monotone integer sequences `diag_lower` and
`antidiag_step`, the kernel-checked certificates `cert_lower`, `cert_upper`
(numbers of about 6.5 million bits, `decide +kernel`) and the final enclosure
`betaη_enclosure`. Taking logarithms and the limit is done on paper (no reals).

`ShuffleBounds.lean` formalises §"Conteo": `sh_eq_D` (`sh(S,T)` is the number
of ideals of `V(S)^op × V(T)`), the monotonicity lemma (`lema_mono_induced`,
`D_le_of_embed`, `lema_mono_fewer`, for finite preorders), the bounds
`teo_cotas_lower1`, `teo_cotas_lower1_binom`, `teo_cotas_lower2`,
`teo_cotas_two_pow`, `teo_cotas_upper`/`teo_cotas_upper'` (for every chain
partition), `teo_cotas_upper_canonical`, `teo_cotas_eq_linear`, the comparisons
with Hoffbeck–Moerdijk `hm_lower_le`, `hm_lower_strict` (strict when
`h_S < n_S`), `hm_final_comparison` (for the particular partitions `chainP`,
each vertex joining its first child's chain), `sh_le_hmFinal`, `hm_eq_linear`,
and the abstract argument `no_formula` (natural-valued `F`).

`ShuffleCoarse.lean` disproves the former conjecture that
`n, w, d` (number of vertices, width, number of ideals) of both trees
determine `sh(S,T)` up to a bounded factor: the amplification lemma
(`sh_rep_L`, `sh_rep_L1`, `size_rep`, `width_rep`, `height_rep`, `d_rep`,
`stats_rep_congr`), the gadgets `P, Q, P', Q'`, the bounds `ratio_PQ_pow`,
`ratio_PQ_lin` (and primed versions), and `no_coarse_formula`,
`no_coarse_formula_h` (with heights too) and `no_coarse_approx`
(no natural-valued `F` with `a·F ≤ q·sh ≤ b·F`, `a, q > 0`).

`ShuffleSymmetry.lean` studies when `rankPoly S T` is palindromic:
`palindromic_iff_comm`, sufficiency (`palindromic_self`,
`palindromic_chain_chain` via `gauss_rec2`, `gauss_comm`), the low
coefficients `coeff_rankPoly_one` (`c₁ = w_S`) and `coeff_rankPoly_two`
(`c₂ = d₂(S) + w_S r_T`, `d2_eq`), the necessary conditions
`palindromic_leaves`, `palindromic_ones`, `palindromic_rootDeg`,
`palindromic_ones_eq`, and the classification when one tree is linear
(`palindromic_chain_iff`) or a star with `m ≥ 2` (`palindromic_star_iff`).
The general converse is a conjecture (checked up to 12 vertices per tree by
`scripts/shuffle_symmetry.py`, up to 13 by `scripts/shuffle_symmetry2.py
--hash13`); it is proved on paper for caterpillars and spiders (paper,
`cor:orugasaranas`), for trees with at most one branching vertex (paper,
`teo:aranastallo`) and when one tree is a broom `C_1^k[St_m]` (paper,
`teo:escobas3`, computer-assisted), see `ShuffleSymmetry2.lean`,
`ShuffleSymmetry3.lean` and `ShuffleSymmetry4.lean` below for the formal part.

`ShuffleChains.lean` proves `linExtCount_St_L1 : linExtCount (St a) (L 1) =
2^a * (a! * a!)`, i.e. `e(St_a, L_2) = 2^a (a!)^2` maximal chains, via
`linExtFrom_unique`, `linExtFrom_St_L1` and the arithmetic `E3_closed`,
`E3_back`, `E2_back`, `E2_closed`. The symmetry, the hook formula, the
bounds and the walk model are in `ShuffleChains2.lean` (below); the Kreweras
closed form is not formalised.

`ShuffleAssoc.lean` works on trees with leaves (`PTree`, `C m` the corolla
with `m` leaves) and compares `shk [S, T, U]` with the two bracketing counts
`Lcount`, `Rcount` (`Σ_{R'} sh(R', U)`, `Σ_{R'} sh(S, R')`): the recursions
`shk_rec3`, `Lcount_rec`, `Lcount_eq_lam2`; `Lcount_le_shk` and
`Lcount_eq_shk_iff` (for `S, T ≠ η` and `U` without stumps, equality iff `U`
is linear); `Rcount_eq_Lcount_rev`, `Rcount_eq_shk_iff`; `Lcount_prune`;
three corollas (`shk_C`, `Lcount_C`, `Rcount_C`, `C_Lcount_eq_shk_iff`,
`C_Rcount_eq_shk_iff`, `C_Lcount_eq_Rcount_iff`); `assoc_of_leaf`,
`assoc_of_lin`, `minimal_noassoc`, `noassoc_L1_L1_C2` (6 vs 8) and
`stump_breaks_le`. That `Lcount` counts the triple shuffles consistent on
`(S,T)` (for trees without stumps) is proved on paper only (paper, Prop.
`prop:iterado`) and checked by enumeration in `scripts/shuffle_assoc.py`; the
identification with maximal dendrices of the iterated products is shown on
paper only for `(L_1, L_1, C_2)`.

`ShuffleGrowth.lean` formalises the word model of the growth of maximal
chains (paper, Lemma `lema:palabras` and Thm. `teo:gamma`) for an arbitrary
constraint list `cs` on `m` letters: `paths cs m f x d` counts the paths of
valid states (`ok cs x`: `x b ≤ x a` for `(a, b) ∈ cs`) from `x` to `d` in `f`
unit steps (meaningful when `f = Σ (d i - x i)`), `e cs m n` those from `0` to
`(n,…,n)`, `multi m k` the unconstrained ones. It proves `paths_concat`,
`paths_box`, `free_closed`, `multi_closed`, the upper bounds `e_upper`,
`e_upper_multinomial`, the supermultiplicativity `e_superadd`, the staircase lower bound `growth_lower`
(`multi m k ^ N ≤ e cs m (k * (N + D))` for any `h ≤ D` strictly decreasing
along the constraints), `binom_step`, `pow_le_multi`
(`m^(mk) ≤ (mk+1)^(m-1) · multi m k`), their combination `growth_lower_pow`,
and `growth_natural` (naturally labelled posets). Examples (`native_decide`)
check 2, 16, 192, Catalan, 24444 and 91. The limit `γ(S) = n_S^{n_S}` and
Fekete's lemma are in `ShuffleLimits.lean` (ε–N form over `Rat`, below).

`ShuffleChains2.lean` copies the word model of `ShuffleGrowth.lean`
and the definitions of `ShuffleSemantics.lean`, and
proves, for genuine maximal chains (`linExtCount S T = e(S,T)`, counted on
`V(S) × V(T)^op`; `L k` has `k+1` vertices): `linExtCount_comm`
(`e(S,T) = e(T,S)`), `hook_formula`, `hook_formula_div` (Knuth's hook formula
for `e(S,C)`), `linExtCount_ge_rows`, `linExtCount_ge_cols` (the product lower
bounds), `linExtCount_L_supermul`, `linExtCount_L_lower`,
`linExtCount_L_upper`, `linExtCount_L_upper_multinomial`, the walk model
`linExtCount_St_L`, `linExtCount_L_St` (`e(St_a, L_n) = |Exc_a(n)|`), the link
`linExtCount_L_word : linExtCount S (L k) = e (chainCs S) n_S (k+1)` with the
word model (`chainCs S` = all strict ancestor–descendant pairs, ancestor
first), and `linExtCount_L_growth`
(`n_S^(n_S k N) ≤ (n_S k+1)^((n_S-1) N) · e(S, L_{k(N+Δ_S)})`, `k, N ≥ 1`, with Δ_S = `depthMax S` the maximal depth).
Not formalised here: limits (Fekete and `γ(S) = n_S^{n_S}` are in
`ShuffleLimits.lean` below, on the word model), the Kreweras closed forms;
`e(S,T) ≥ e(S,C)^{n_T} e(T,C)^{n_S}` (Prop. `prop:cadenasprod`) is in
`ShuffleChainBounds.lean` below.

`ShuffleBurnside.lean` formalises Prop. `prop:burnside` on the admissible-set
side: Burnside's lemma in counting form for a finite group given as a list
(`burnside`); `G = Aut V(S) × Aut V(T)` maps ideals to ideals of the same size
(`actSet_isIdeal`, `length_actSet`); fixed ideals are the unions of
`⟨g⟩`-orbits that are ideals of the orbit quotient, and that quotient relation
is a partial order (`fixed_shuffle_iff`, `quotient_order`);
`burnside_shuffles`. The table (22, 42, 108, 20, 35, 66, 99 orbits) is
evaluated by `native_decide` in `example`s, the orbit counts via the proved
lemma. In this file the count `|Fix g| = |J(P/⟨g⟩)|` is checked on those
examples only (it is a general theorem in `ShuffleBurnside2.lean` below); the
dendroidal side (shuffles as trees) is in `ShuffleBurnsideDendroidal.lean`
below, and the reduction to reduced trees is not formalised.

`ShuffleBurnside2.lean` (copies §1–§5 of `ShuffleBurnside.lean` literally,
without `quotIdealCount` and the table) proves
`|Fix g| = |J(P/⟨g⟩)|` in general. For a finite group acting by automorphisms
on a finite relation (`PosetAction`), `orbit`/`quot`/`quotLe` build the
paper's quotient `P/⟨g⟩` (orbits of `g^k`, `orbRel_symm`, `orbRel_trans`);
`toQuot`/`ofQuot` are mutually inverse maps between fixed ideals and ideals of
the quotient (`fix_quot_bijection`), giving `fixCount_eq_quot`;
`burnside_quot` (`|G| · #orbits = Σ_g |J(P/⟨g⟩)|`) and `orbitCount_eq_div`.
For trees: `fixCount_shuffles`, `burnside_shuffles_quot` and `prop_burnside`
(the formula of `prop:burnside` with the paper's `P = V(S)^op × V(T)`, via
`quotLe_flip` and `length_ideals_flip`). The quotient is noncomputable, so the
table stays in `ShuffleBurnside.lean`. No `native_decide`. The dendroidal
side is in `ShuffleBurnsideDendroidal.lean` below.

`ShuffleSperner.lean` answers the Sperner question (paper, §`sec:sperner`)
negatively. It copies `Tree`…`SetEq` literally from `ShuffleLattice.lean`; its
admissible sets are the complements of the paper's ideals `B_R` (the dual
lattice: complementation preserves antichains and maps levels to levels).
Generic part: `encode` (rows as Boolean vectors), `encode_inj`,
`length_eq_total`, `encode_mem_cands` (encodings lie in the finite list
`cands`), and the two certificates `level_bound_of_check` (`levelOK VS VT m`
bounds every level by `m`) and `antichain_bound_of_chains` (`chainsOK VS VT cs`,
a chain cover, bounds every antichain by `cs.length`). Instances:
`not_sperner_C_Tstar` (antichain of 22, levels ≤ 21), `not_sperner_L2_T10`
(35 vs ≤ 34), `not_sperner_L2_T10b` (`T'₁₀`, unimodal; 80 vs ≤ 79), and
`sperner_L2_T6`, `sperner_L2_T6b` (the non-unimodal pairs of
`prop:nounimodal`: a level of 9, resp. 8, and every antichain ≤ 9, resp. 8).
All finite checks are kernel `decide` (`decide +kernel`), no `native_decide`.
Not formalised: the splitting lemma in general, exact widths of the
counterexamples, the exhaustive searches, and `prop:spernerfam` (i)–(ii).

`ShuffleSperner2.lean` (paper, §`sec:sperner2`) copies the definitions and the
generic checker (`encode` … `level_bound_of_check`, `chainsOK`,
`antichain_bound_of_chains`) literally from `ShuffleSperner.lean`, changing only
the namespace, and certifies two more non-Sperner pairs with `n_S + n_T = 13`:
`not_sperner_L2_T11a` (`(L_2, C_1[T_10])`, the case `m = 1` of
`prop:tallosL2`: antichain of 35, levels ≤ 34) and `not_sperner_L2_T11b`
(`(L_2, T_11)`, unimodal rank sequence; antichain of 71 inside the two largest
levels, levels ≤ 70). Kernel `decide` only, no `native_decide`. Not formalised:
`lema:separaideal`, `lema:L2`, `lema:tallo`, `prop:hojaraiz`, `prop:tallosL2`
for `m ≠ 1`, and the computations (`teo:sperner12`, `obs:sperner13`,
`obs:L2datos`, `obs:estrellas`).

`ShuffleSymmetry2.lean` continues `ShuffleSymmetry.lean` (copied literally)
with the coefficient-level part of paper §`sec:primeradif`. `EqBelow n p q`
(`p ≡ q mod q^n`) is preserved by sums, products and shifts
(`eqBelow_polyMul`, `eqBelow_polyProd_map`, `eqBelow_shiftBy`), and
`coeff_polyProd_diff` gives the first differing coefficient of two products of
polynomials with constant term 1. With `trunc m T = T_{(m+1)}` and
`level k T = δ_{k+1}(T)` (root at depth 0): `eqBelow_trunc`,
`coeff_trunc_next` (paper `cor:truncacion` (i)–(ii)); of (iii) only the root
step `eqBelow_root`, `eqBelow_single` and its iteration along a stem
`eqBelow_stem` (`stem a X = C_1^a[X]`), not the product over the components
of a top part; `palindromic_stem_coeff` (coefficient form of `teo:tallos`);
`not_palindromic_stem`, `not_palindromic_stem_lt` (non-palindromicity in
`cor:mismacopa`, not the coefficient equalities or the value of the
difference); `not_palindromic_Y_spi` (`prop:Yaranas`, non-palindromicity for
every `c ≥ 1`, `spi b = C_2[L_2, L_{b+1}]`: full `F` for `c ≤ 4`, and for
`c ≥ 5` the values `c_5 = 38`, `35` (`coeff_Y_spi3`, `coeff_spi4_Y`) with
`coeff_Y_spi_stable`, `coeff_spi_Y_stable`; the values 21/20 and 34 are not
stated). Kernel computations use the fuel-based `rankPolyF` (`rankPolyF_eq`)
and `decide +kernel`, no `native_decide`. Paper only: the small-ideals lemma,
the first-difference theorem and criterion, the stem/hook-series lemmas,
brooms, `c_3`, caterpillars, spiders and the mixed case.

`ShuffleSymmetry3.lean` copies `ShuffleSymmetry2.lean` literally up to
`not_palindromic_Y_spi` and formalises two parts of paper §`sec:segundadif`.
`rankPolyT K k S T` is the `q`-recursion truncated modulo `q^K` after every
sum and product (fuel `k`); `eqBelow_rankPolyT` proves `rankPolyT K k S T ≡
F_{S,T} (mod q^K)` when `k ≥ |V(S)| + |V(T)|` (`coeff_rankPolyT`
coefficientwise). It is structurally recursive, so the kernel evaluates it
(`decide +kernel`). With `legs a b = C_2[L_{a+1}, L_{b+1}]`, `famS a b =
C_1[legs a b]`, `famT c = C_1^c[C_2[L_2, L_2]]`, the leg-length stabilisation
is `chain_stable`, `famS_congr`, `trunc_famS`, `trunc_chain_le`,
`coeff_famS_left`, `coeff_famS_right`. `not_palindromic_famB2`: `F_{S,T}` is
not palindromic for `S = C_1[C_2[L_A, L_B]]`, `A, B ≥ 3`, `T =
C_1^c[C_2[L_2, L_2]]`, `c ≥ 2` (the whole family of `prop:famBlejos` /
`prop:famBcerca` for `k = 2`); `not_palindromic_famB3`: the same for `S =
C_1^2[C_2[L_6, L_B]]` and its mirror, `B ≥ 7`, against `C_1^3[C_2[L_3, L_3]]`
(the `k = 3` case not covered by `prop:famBcerca`(iii)). Non-palindromicity
only, not the values of the first difference. `native_decide` only in the
final `example`s. Paper only: `teo:tallo2`, `teo:segunda`, `cor:segunda`,
`lema:multicadenas`, `lema:espinas`, `lema:E`, `prop:famBlejos` and
`prop:famBcerca` beyond these two cases, `teo:aranastallo`, `prop:escobas2`,
`cor:escobas12`, and the evidence (`scripts/shuffle_symmetry3.py`).

`ShuffleSymmetry4.lean` copies `ShuffleSymmetry3.lean` literally up to
`coeff_rankPolyT` (plus `leaves_chain`, `eqBelow_symm`, `trunc_chain_ge`,
`not_pal_of_coeff`) and formalises part of paper §`sec:escobas` (brooms,
`teo:escobas3`). With `stem k X = C_1^k[X]` and `broom k m = C_1^k[St_m]`:
`coeff_stem_left_stable`, `coeff_stem_right_stable` (the coefficients `c_j`,
`j ≤ k + 1`, of `F_{stem k X, U}` and `F_{U, stem k X}` do not change when the
stem is lengthened) and `not_palindromic_stem_of_coeff` (an asymmetric `c_j`,
`j ≤ k + 1`, rules out every longer stem); `palindromic_stem_low`,
`palindromic_stem_next` (the cases `s ≤ 1` of `prop:reduccion` for any `X`:
`c_j = h_j(U)` for `j ≤ k + 1`, written `c_j(U, chain j)`, and
`c_{k+2} = h_{k+2}(U) + w_U (r - 1)`); `palindromic_stem_unique` (root of `X`
with ≥ 2 children) and `broom_palindromic_unique` (`m ≥ 2`): at most one `k`
per `U`; `ideals_B1` … `ideals_B6` (kernel ideal counts of the six bottoms of
`lema:fondo`, via `rankPolyT`); `trunk2_impossible`, `trunk5_impossible`,
`trunk6_impossible` (the three quadratic identities of `prop:grande`, over
`Nat`); `not_palindromic_E1`, `not_palindromic_E2` (the trees `W_1`, `W_2` of
`obs:cercanos` against `C_1^k[St_4]`, `C_1^k[St_6]`, non-palindromic for every
`k ≥ 3`: kernel certificates for a few `k` plus stem stabilisation; they show
that the certified coefficients are asymmetric, not that they are the first
difference). `native_decide` only in the final `example`s. Paper only: the
stem formula (`lema:tallo3`, `corol:Es`), `lema:clase`, the integrality lemma
`lema:integral`, the combinatorial half of `lema:fondo` (the bottoms are
exactly `B1`…`B6`), the reduction of `prop:grande` to the three identities,
`corol:medio`, and the finite search of `prop:pequeno`, which is done by
`scripts/shuffle_symmetry4.py` and is not formalised; so `teo:escobas3`
itself is not in Lean.

### `ShuffleSymmetry5.lean`

Paper §`sec:tallolargo` (long stems). General lemmas: `crownPoly`,
`eqBelow_crownPoly` (`cor:truncacion`(iii): `F_{S,T} ≡ ∏_K F_{K,T}` mod `q^{m+1}`
over the components of the crown) and `eqBelow_stem_eqLegs`; the arithmetic
`caseC_ineq`, `caseB_far_pos`, `caseB_eq_first/second`, `caseB_split`. Certificates:
`not_palindromic_caseC_family` (paper's case (b); 16 + 1 kernel computations),
`not_palindromic_Bfar` (case (e), all `k ≥ 3`), `not_palindromic_F2`, `not_palindromic_T23`.
Paper only: `lema:desc`, `cor:desc`, the case analysis; evidence in `scripts/shuffle_symmetry5.py`.

### `ShuffleSymmetry6.lean`

Paper §`sec:tallolargo`, `teo:sim6B` (case (B) of `teo:largos` for any top). The arithmetic
of the levels as general statements: `sim6_delta3_pos`, `sim6_delta3_zero`, `sim6_level_sigma`,
`sim6_level5`, `sim6_level6`, `sim6_level7a`, `sim6_level7b`. Kernel certificates, for all `k ≥ 6`
at once: `not_palindromic_sim6a`, `not_palindromic_sim6b`, `not_palindromic_sim6broom` (one tree
per case). Paper only: the factorisation `lema:sim6fact` and the level equations; evidence in
`scripts/shuffle_symmetry6.py` (`--nx`).

`ShuffleAssoc2.lean` continues `ShuffleAssoc.lean` (copied literally):
`lam2_nil_pos`, `Lcount_pos`; monotonicity `lam2_mono_cons`,
`Lcount_mono_cons`, `Lam_mono_cons`; strict growth `Lcount_lt_cons_leaf`,
`Lcount_addLeaves_lt`, `Lcount_addLeaves_inj`, `Lcount_C_inj`
(`addLeaves j ss = S^{+j}`); isolation `prune_addLeaves`,
`assoc_addLeaves_unique`, `assoc_C_right_unique`, `assoc_C_left_unique`,
`CTC_assoc_iff` (`|L(C_m,T,C_p)| = |R(C_m,T,C_p)| ↔ m = p`, `T ≠ η`); the
family `assoc_family` (`λ_L = λ_R` for `S_k = C_2[L_k, η]`, `T = U = C_2`),
`assoc_family_value` (`λ_R = 2 · sumSq (k+2)`; the closed form
`(k+2)(k+3)(2k+5)/3` is paper only), `Sk_ne_C2` (`S_k ≠ C_2` as terms and not
linear, `k ≥ 1`), with auxiliary values `sh_C2_Lk`, `sh_Lk_C1`, `sh_Sk_C1`,
`sh_Sk_C2`, `sh_B2_Sk`, `sh_B2_Lk`, `shk_Lk_C2_C1_succ`, `shk_Sk_C2_C1`,
`family_key`. Paper only: everything about shapes and sizes of triple
shuffles (`prop:iterado`, hence `corol:conjcorolas` beyond its numerical
content `CTC_assoc_iff`; `lema:corola`; `teo:familiaformas`) and the searches
(`scripts/shuffle_assoc2.py`).

`ShuffleAssoc3.lean` copies `ShuffleAssoc2.lean` literally up to `sh_CC_C`
and proves the numerical part of paper §§`sec:assoc3`–`sec:criterios`:
`J`, `sh_C_eq_J` (`sh(A, C_q) = J(A)`, the number of ideals); `Phi`,
`sh_B_eq_Phi` (`sh(A, C_k[C_q,…,C_q]) = Φ_k(A)`); `Psi`, `Lcount_CC`,
`Rcount_CC`, `assoc_CC_iff` (`λ_L(S, C_n, C_p) = Ψ_n(S)`, `λ_R = Φ_n(S) +
Φ_p(S)`: `teo:formulas` at `x = 1`, for all trees); `Theta`, `Phi_mod`
(`Φ_p ≡ Θ mod p`), `Rcount_CC_mod`, `shk_C_mod` (`sh(S, T, C_p) ≡ λ_L(S, T,
C_p) mod p`), all under the hypothesis `∀ a, a^p ≡ a (mod p)`, proved for
`p = 2, 3, 5, 7` by `fermat2`, `fermat3`, `fermat5`, `fermat7`; instances
`shk_C_mod2`, `shk_C_mod3`, `shk_C_mod5`, `shk_C_mod7`. Paper only: the
`Aut(C_p)` action, `teo:fijos`, `corol:subreticulo`, the size polynomials
(`lema:Fcorola`, `corol:trespartes`), `teo:criterios` and corollaries, and
the searches (`scripts/shuffle_assoc3.py`). `native_decide` only in the
`example`s.

`ShuffleCorrelation.lean` (copies the tree/vertex/`ext`/`Qr`/`cells`/`hookProd`
block of `ShuffleChains2.lean` literally) formalises the injection behind the
positive correlation of paper §`sec:cadenas` (`prop:qcorrelacion`): for any
finite poset `(V, le)` given as a duplicate-free list with a Boolean relation,
`lift V le g v q = Σ_{a ∈ V, a ≤ v} g a q`; `lift_mono` (order-preserving rows
`g a` give an order-preserving map on the product), `lift_row_strict`,
`lift_col_strict`, `lift_weight` (`Σ_v lift g v q = Σ_a |{v : a ≤ v}| g a q`),
`lift_inj` (Möbius inversion); tree instances `lift_mono_tree`,
`lift_weight_tree`, `lift_inj_tree`; `hookProd_eq` is `rfl` (by definition
`hookProd S = ∏_a |{v : a ≤ v}|`). Four `native_decide` examples check
`(n_S n_T)! ≤ e(S,T) (∏h_v)^{n_T} (∏h_w)^{n_S}` for `(L_2,L_2)`, `(St_2,L_3)`,
`(St_2,St_2)`, `(St_3,L_2)` (`L k` is `L_{k+1}`). The counting step of
`prop:qcorrelacion` is in `ShuffleChainBounds.lean` below. Paper only: the
limit `t → 1`, the volume lemma and the volume argument, hence
`teo:correlacion` (both forms of `cor:correlacion` are in Lean:
`correlacion_trees` in `ShuffleCorrelationTrees.lean`, and the hook form in
`ShuffleCorrelationHooks.lean`).

`ShuffleChainBounds.lean` (copies trees, `linExtCount`, `ext` and §A–§D, the
`Abstract4` section of §G, `choose`, `ext_pre_map` from `ShuffleChains2.lean`
and the `Lift` section of `ShuffleCorrelation.lean`, namespace `Corr`)
proves `prop:cadenasprod`: `linExtCount_ge_prod`
(`e(S,C)^{n_T} · e(T,C)^{n_S} ≤ e(S,T)` for any two trees), `forest_ge_prod`
(forests), `ext_ge_prod` (any duplicate-free vertex list on the `S` side);
`lema:bosques`: (i) `bosques_i_cells`, `bosques_i_C` (two components,
factorials multiplied out), (ii) `multinom_pow_le` with `multinom_mul_fact`,
`choose_mul_le`, `choose_pow_le`, (iii) `bosques_iii`. The induction splits a
forest into its first tree and the rest (`bound_append`, `binom_fact_le`).
It also proves the count of `prop:qcorrelacion`: `qcorrelacion` (for finite
posets `X`, `Q` given as duplicate-free lists and every `k`, the coefficient
of `t^k` in `∏_a A_Q(t^{u_a})`, `seriesProd`, is `≤` that of `A_{X×Q}(t)`,
`coefA`, via `length_fams`, the injection `liftFam` and `length_le_of_inj`),
`qcorrelacion_trunc` (degrees `≤ N`), `qcorrelacion_tree` (`X = V(S)`,
`Q = V(T)`). `native_decide` only in three `example`s. Paper only: the limit
`t → 1`, the volume argument (`teo:correlacion`); Fekete
is in `ShuffleLimits.lean` below.

`ShuffleKRank.lean` (copies `ShuffleTheorems.lean` and `ShuffleRank.lean`
definitions literally) is the polynomial side of paper §`sec:kgraduado`:
`shkq w` (with `shkqAux`) is the k-fold recursion `shk` weighted by `w` on the
list of earlier non-unit trees; weights `invW` (number of vertices) and
`kapW` (`Σ_l n_l ∏_{l'<l} ℓ_{l'}`, `leaves`). `sum_shkq` (q = 1 gives `shk`,
any weight); `shkq_pair`, `rankPolyP_prune`, `shkq_invW_pair`,
`shkq_kapW_pair` (k = 2 gives `rankPoly` of the pruned trees);
`coeff0_shkq_invW`, `coeff0_shkq_kapW` (constant coefficient 1);
`invW_eq_kapW_lin`, `shkq_congr_lin`, `shkq_kapW_lin`, `shkq_lin_pair`
(Gaussian binomial, exact lists, `qbinom`), `shkq_lin_multinomial` (the
q-multinomial evaluated at every natural `x`, via `tsum_succ`). Four
`native_decide` examples give the polynomials of `ex:kpolis`, `ex:kcorolas`.
Paper only (for this file): k-fold shuffles as trees (in
`ShuffleTreeModel.lean` below), the identification of
`shkq` with the distributions of `inv` and `κ`, the inversion law, `teo:kN`,
and the exchange order (`prop:korden`, `prop:kbloques`, `lema:kdelta`,
`teo:kgraduado`, `corol:krango`); the lattice property is in
`ShuffleKLatticeTrees.lean` and `prop:korden` (i)–(iv) in
`ShuffleKLatticeTrees.lean`/`ShuffleKOrder.lean` below.

`ShuffleCorrelation2.lean` (namespace `ShuffleCorrelation2`)
formalises the combinatorial steps of `teo:correlacion2` (rows and columns of
`X × Q` are positively correlated for any finite posets, paper
§`sec:cadenas`): `cdf_dom` (`lema:dominancia`: pointwise TP2 gives dominance
of distribution functions), `mono_max`, `mono_min` (sublattice part of
`lema:marginales`), `quant_mono_level`, `quant_mono_dist`, `seqT_mono`
(`lema:transporte`(iii), rational levels `r_k/d`, abstract in the conditional
weights `W`), `transport_cols`, `seqT_cols` (last step of
`teo:correlacion2disc`); kernel-`decide` certificates `ext_N_N`,
`ext_N_K22`, `ext_K22_K22` (via the layered DP `ext_eq_of_run`) and
`corr_N_N`, `corr_N_K22`, `corr_K22_K22` (the inequality for three pairs of
non-forests). No `native_decide`. Not in this file: Ahlswede–Daykin
(`lema:AD`) and hence the log-supermodularity in `lema:marginales`, the law
of `T` (`lema:transporte`(ii)), the probability computation, the expansion of
`lema:polorden`; `teo:correlacion2disc` and `teo:correlacion2` themselves are
proved in `ShuffleCorrelationFull.lean` below (coupling organised column by
column). The step `K → ∞` is in `ShuffleLimits.lean`.

`ShuffleLimits.lean` (copies sections
A–F of `ShuffleGrowth.lean` verbatim) states limits in ε–N form over core
Lean's `Rat` (no reals, roots or limits in core): "`f(n)^{1/n} → γ`" means
(U) `f(n) ≤ γ^n` for all `n` and (L) for every rational `0 ≤ q < γ` there is
`N₀` with `q^n ≤ f(n)` for all `n ≥ N₀` (each result also in `ℕ` with
`q = a/b`, `a^n ≤ b^n f(n)`). Proves `exp_beats_poly` (Bernoulli),
`eventually_of_blocks`, **`fekete`**/**`fekete_rat`** (supermultiplicative
`f ≥ 1` from `D` on: `q^k < f(k)` for some `k ≥ 1` gives `q^n ≤ f(n)`
eventually; with `e_superadd`, `e_pos` for `e cs m n`), **`gamma`**/
**`gamma_rat`**/`gamma_natural` (`teo:gamma`(iii): (U) `e cs m n ≤ (m^m)^n`,
(L) for every rational `q < m^m`), `omegaPoly_bounds` (asymptotic part of
`lema:polorden`: `c_p (K-p)^p ≤ Ω(K) p! ≤ c_p K^p + C K^{p-1}`), `lead_le`,
`limit_transfer`, **`correlacion2_of_discrete`** (the step `K → ∞` of
`teo:correlacion2`, hence of the second form of `cor:correlacion`, taking the
discrete inequality `teo:correlacion2disc` and the expansion of
`lema:polorden` as hypotheses). The link `e(S, L_n) = e cs m n` is
`linExtCount_L_word` (in `ShuffleChains2.lean`) (with `chainCs_graded`), cited, not
re-proved here. `native_decide` only in one `example`. The two hypotheses
of `correlacion2_of_discrete` (expansion of `lema:polorden`,
`teo:correlacion2disc`) are proved in `ShuffleCorrelationFull.lean` below; the
uniform estimate `n_S^{n_S n - O(√n log n)}` is in `ShuffleRemarks.lean`
below. Paper only: the `t → 1` step and volume argument of
`teo:correlacion`, the binary-tree constant `c` (needs completeness of `ℝ`).

`ShuffleKLattice.lean`, Part 1: the abstract `GreedySystem` (inv, step with
`step_mono`, `step_strict`, `step_rank`, `greedy` with `greedy_cover`,
`greedy_descent`) and its consequences `greedy_le`, `greedy_single`,
`le_iff_subset`, `greedy_isLUB`, `greedy_nil_le`, `le_antisymm`,
`exists_join`, `exists_meet`, `isLattice`. Part 2: an executable model of
k-fold shuffles (`allSh`, `up`, `invOf`, `greedyOf`, `checkAll`); its eight
`example`s use `native_decide` (compiler-trusted, outside the axiom audit)
and are superseded by the next file.

`ShuffleKLatticeTrees.lean` (copies Part 1 and the needed Part 2 definitions
of `ShuffleKLattice.lean` literally) proves `teo:kreticulo` for actual k-fold
shuffles of any list of stump-free trees: `system ts` is a `GreedySystem`, and
`exchange_isLattice` (join and meet for `exLe ts`, the closure of the
ascending exchanges `Step`), `exLe_iff_inv_subset`, `exLe_iff_invW_subset`
(Thm (i), Cor `corol:kmultinomial` first part), `lazy_inv_self`,
`lazy_isLUB` (Thm (ii); about Lean's `greedyF`, which equals the paper's
`G(X)` a posteriori since both are the join), `descent` (`lema:kclave`, Step 1
= `blocked_restr` + `choice_eq`), `greedyF_cover`, `root_not_blocked`
(`lema:kperezoso`), `step_inv` (`prop:korden`(i)), `inv_injective`,
`word_injective`. Faithfulness: `mem_allSh_iff` (`IsSh` = the executable
generator), `step_iff_up` (`Step` = executable `up`), `inv_iff_invW` (`Inv` =
the word definition of branch inversions). No `native_decide`, no examples.
Paper only (for this file): `prop:kfamilias` (i)/(ii) as stated,
`prop:korden` (ii)–(v), the meet via coordinate reversal, the explicit
`R_min`; all but `prop:korden` (v) are in `ShuffleKOrder.lean` below, (v) in
`ShuffleKOrderLinear.lean`.

`ShuffleKOrder.lean` (copies `ShuffleKLatticeTrees.lean` literally and adds a
Part 3; same hypotheses `hsf : ∀ t ∈ ts, t.SF`, same order `exLe ts`) proves:
`prop:korden`(ii) `step_isCover` (each ascending exchange is a cover, via
`step_unique`); (iii) `rmin`/`rmax` (cross the first/last nontrivial tree in
each state), `rmin_le`, `le_rmax`, `inv_empty_iff` (`R_min` is the only
shuffle with empty `Inv`), `inv_rmax_iff`, `inv_full_iff` (`Inv(R_max) =
Gall`, and only it), `lazy_nil_eq_rmin` (`G(∅) = R_min`), `rmax_eq_rev_rmin`;
(iv) `revSh`, `revOf`, `exLe_rev_iff`, `reverse_antiIso` (reversal is an
order-reversing bijection, via `RevRel` and `rev_step`); the meet via
reversal `meetRev`, `meetRev_isGLB` (`teo:kreticulo`(iii)); `prop:kfamilias`
(i) `word_agree`, `word_chainShuffle`, (ii) `exists_of_consistent`,
`existsUnique_of_consistent`, `consistent_iff_word` (image of
`R ↦ (W_λ(R))_λ` = the consistent families, `corol:kmultinomial`). No
`native_decide`; three `example`s by `rfl`. Paper only (for this file):
`prop:korden`(v) (in `ShuffleKOrderLinear.lean` below), `obs:kproducto`,
`obs:kpares` (in `ShuffleRemarks.lean` below), and the identification of `Sh` terms with trees with k-tuple
edges (in `ShuffleTreeModel.lean` below).

`ShuffleKOrderLinear.lean` (copies `ShuffleKOrder.lean` literally and adds a
Part 4) proves `prop:korden`(v) for any list `ts` of linear trees
(`hlin : ∀ t ∈ ts, ∃ n, t = lin n`, `lin n` = `L_n`; letters are indices
`0, …, k-1`): `isSh_iff_word` (the k-fold shuffles are exactly the
`ofWord w` with `IsWord ts w`, i.e. `n_l` letters `l`), `ofWord_injective`,
`step_ofWord_iff` (an ascending exchange turns `u i j v` into `u j i v`,
`i < j`, and nothing else); `korden_v_iso` (`toSh` is a bijection from the
words onto `ShOf ts` and `exLe` corresponds to `WLe`, inclusion of the
inversion sets `WInv` of the labelled words `lab w`), `words_isLattice`;
`graded_by_inv` (`invK` = `inv` of `defi:kstat` is 0 at `R_min`,
`Σ_{i<j} n_i n_j` (`pairSum`) at `R_max`, +1 along every cover; saturated
chains `CChain` from `R_min` to `R_max` exist and all have that length),
with `invK_eq_winv`, `winv_swap`, `rmin_word`, `rmax_word`, `word_ofWord`.
Also, for any stump-free trees, `cover_iff_step` (covers of `exLe` = the
ascending exchanges; converse of `step_isCover`). BB94 is not used: inclusion
comes from `exLe_iff_invW_subset`, the lattice from `exchange_isLattice`. No
`native_decide`; nine `example`s by `rfl`/`decide`. The identification of
`Sh` terms with trees is in `ShuffleTreeModel.lean` below (the exchange order
is not transported to that model); `obs:kproducto`, `obs:kpares` are in
`ShuffleRemarks.lean` below.

`ShuffleDendroidal.lean` (copies `ShuffleKOrder.lean` up to `step_isCover`,
i.e. `ShuffleKLatticeTrees.lean` plus `step_unique`, `step_isCover`, plus `Gall`/`inv_gall`, and
`ShuffleLattice.lean` up to `lattice_theorem`; new part in
namespace `Dendro` of `ShuffleDendroidal.lean`) proves the dendroidal half of `teo:reticulo` with
`k = 2`, `ts = [S, T]`: `Copy`, `BR S T R` (the paper's `B_R` on vertex paths
`VPath`), `IsIdeal S T B` (ideals of `V(S)^op × V(T)`); `reticulo S T`
(`brt_isIdeal`, `brt_injective`, `brt_surj`: `R ↦ B_R` is a bijection from
the `IsSh [S, T]` terms onto the ideals; no hypotheses, stumps and `η`
allowed), `root_black_iff`; `br_iff_inv`, `inv_shape`, `br_iff_exists_inv`
(`B_R` vs branch inversions `Inv`). `cor:reticulo` for stump-free `S`, `T`:
(i) `exLe_iff_br_subset`; (ii) `isCover_iff_step` (any k), `step_br_add`,
`isCover_iff_add_one`; (iii) `step_card`, `card_le_card`, `card_le_pairs`.
Count (`S, T ≠ η`, stumps allowed): `prn`, `vmap` (order-preserving vertex
bijection), `toA`/`toB` (ideals vs `ShuffleLattice` admissible sets, which
are complements), `exists_enum_sh`, `card_shuffles_eq_sh` (every
duplicate-free list of the shuffles has length `sh (prn S) (prn T)`), from
`lattice_theorem`. `lema:dicotomia` is not used. Not stated: the maximal-chain
length `n_S n_T` as such, `cor:reticulo`(iv), and which pair `step_br_add`
adds. The identification of `IsSh` terms with trees whose edges are pairs
is `bijection2` of `ShuffleTreeModel.lean` below (independent file; the
composite with `reticulo` is not written). No `native_decide`, no
examples.

`ShuffleBurnsideDendroidal.lean` (copies all of `ShuffleDendroidal.lean` and
§1–§4′ of `ShuffleBurnside2.lean` verbatim; new part in namespace
`ShuffleBurnsideDendroidal`) proves the dendroidal side of `prop:burnside`.
Edges are paths (`elist`); `Aut S` = `autT S` (edge permutations preserving
"lies below" and "is a vertex output", i.e. automorphisms in `Ω`: `IsAut`,
`IsAut.nil`, `IsAut.snoc`, `IsAut.arity`), `Aut V(S)` = `autVP S`. The
relabelling action `tact` of `Aut S × Aut T` on shuffles (`tact_isSh`,
`copy_rel`, `tact_one`, `tact_mul`); equivariance `B_{(α,β)R} = (α×β)(B_R)`
(`br_tact`); the action `vact` of `G = Aut V(S) × Aut V(T)` through
`reticulo` (`br_vact`, `vact_one`, `vact_mul`) and `tact_eq_vact` (tree
automorphisms act through their image in `G`); transport of orbits and fixed
points (`Equivariant.orbit_iff`, `Equivariant.fix_iff`); conclusions
`prop_burnside_dendroidal` (there is a list with one shuffle per `G`-orbit, of length
`(Σ_{g ∈ G} |J(P/⟨g⟩)|) / (|Aut V(S)| |Aut V(T)|)`, `P = V(S)^op × V(T)`),
`fix_shuffles_dendroidal`, and for the relabelling action `burnside_relabel`,
`fix_relabel`. `native_decide` only in the `example`s of §8 (`|Aut St_2| = 2`,
22 relabelling orbits on the 50 shuffles of `St_2, St_2`, 50 for
`C_2[C_1,C_2]`). Vertices use the path encoding of `ShuffleDendroidal.lean`.
Not formalised: the literal identification with `ShuffleBurnside2`'s
`prop_burnside` (transport of `G` and the quotient along `vmap`/`prn`), and
the surjectivity of `Aut S → Aut V(S)` for reduced trees ([HM] Cor. 4.5).
Shuffles are `IsSh` terms (in bijection with trees with pair-labelled edges
by `ShuffleTreeModel.lean` below); the relabelling is not transported to
`ShTree`.

`ShuffleTreeModel.lean` (standalone, namespace `TreeModel`; copies `PT`, `Sh`, `tr`, `descend`,
`upd`, `IsSh` and the size lemmas of `ShuffleKLatticeTrees.lean` verbatim)
formalises the paper's definition of k-fold shuffle (for k = 2 the thesis'
definition) and proves it equivalent to the root-decomposition model. Edges
of a tree are paths from the root (`PT.above`); a k-tuple is `Tup` =
`Nat → List Nat` (coordinates `≥ k` are `[]`, the edge of `η`). `ShTree ts`
is a set of edges `E` and of vertices `V e i` (colour `i`, output `e`,
inputs `IsIn`) with 11 conditions: `edge_valid`, `root_mem`,
`root_not_input`, `vert_edge`, `vert_unique`, `vert_colour`,
`vert_inputs`, `parent`, `parent_unique`, `leaves`, `leaves_all`
(finiteness and connectedness follow, via `dep`). Main theorem:
**`bijection ts : Bij (ShOf ts) (ShTree ts)`** for every list of trees
(stumps and `η` allowed), with `treeOf` (`EdgeOf`, `VertOf`), `shOfTree`,
`shOfTree_treeOf`, `treeOf_shOfTree`, `treeOf_injective` (`vertOf_inj`),
`treeOf_surjective` (`ShTree.restr`, `ShTree.root_split`); k = 2:
`bijection2`, `colour_two` (colour 0 white, 1 black). Reading choices
(§`sec:verificacion` of `latex/extensiones/extensiones_0_resumen.tex`): edges are their labels
(a subset of `E(S_1) × … × E(S_k)`), so the bijection is with labelled data,
not isomorphism classes; a vertex is its output edge and colour; input order
is inherited from `v_i`; the leaf condition is an equality of sets;
`shOfTree` uses `Classical.choice`. No `native_decide`, no examples. Not
written: composites with `reticulo`, the exchange order or the Burnside
actions (other files are independent).

`ShuffleCorrelationFull.lean` (copies `cdf_dom` and the quantile
lemmas of `ShuffleCorrelation2.lean` and the `K → ∞` step of
`ShuffleLimits.lean` verbatim) proves `teo:correlacion2disc` and
`teo:correlacion2` for all finite posets. A poset on `{0,…,p-1}` is a
relation `r` (the order is the one it generates; no hypothesis that `r` is an
order — a cycle gives `e = 0`); `Om r p K` = `Ω_P(K)`, `lin r p` = `e(P)`
(order-preserving injections), `ebar r p s` = `ē_s(P)`; `X × Q` is
`{0,…,nm-1}` with `(x,q) ↔ xm+q` and `prodRel` (generates the product order).
Results: `two_point`, `AD_box` (`lema:AD` on `[K]^j`, the only lattice used),
`marginales`, `dominancia` (`lema:marginales`, `lema:dominancia` in counting
form), `polorden`, `ebar_top` (`lema:polorden`: `Ω_P(K) = Σ_s ē_s(P) C(K,s)`,
`ē_p = e`), **`correlacion2disc`** (`Ω_X(K)^m e(Q)^n ≤ Ω_{X×Q}(K) (m!)^n`),
**`correlacion2`** (`e(X)^m e(Q)^n (nm)! ≤ e(X×Q) (m!)^n (n!)^m`,
`n, m ≥ 1`). Proof differs from the paper: instead of the continuous
transport `T`, `main_ind` adds one column at a time (rows' prefixes are
monotone in `q`, so by `dominancia` + `cdf_dom` the next column's laws are
stochastically increasing); one column is `col_step` (discrete levels
`(ρ+1)/d` sent to quantiles, `quant_mono_level`, `quant_mono_dist`,
`quant_fiber` replacing `lema:transporte`(ii); weakly monotone level families
counted by `Ω_Q(d) ≥ e(Q) C(d,m)`; then `lim_d`, `d → ∞`). `native_decide`
only in `example`s. Not formalised: `lema:AD` for arbitrary finite
distributive lattices, `lema:transporte` in continuous form,
the probabilistic reading; the `X^op × Q` form, the link to the tree
encoding and the exact parts of `obs:correlacion2b` are in
`ShuffleCorrelationTrees.lean` below.

`ShuffleCorrelationTrees.lean` (copies `ShuffleCorrelationFull.lean`
and, from `ShuffleChains2.lean`, the trees, `linExtCount`, `ext` and section B
up to `linExtCount_eq_ext` and `ext_append_indep`, verbatim). `X^op`:
`opRel`, `lin_op` (`e(X^op) = e(X)`), `prodRel_op`, `lin_prodRel_op`
(`e(X^op × Q) = e(X × Q^op)`), **`correlacion2_op`** (`teo:correlacion2` for
`X^op × Q`). `ext_eq_lin` (recursive `ext r xs` = `lin` on positions, for
duplicate-free `xs`; via `lin_split`). Trees: `relV S` (order of `V(S)` on
positions of `vertices S`), **`linExtCount_eq_lin`**
(`e(S,T) = e(V(S)^op × V(T))`, paper orientation), `linExtCount_C_eq_lin`
(`e(S,C) = e(V(S))`), **`correlacion_trees`** (second form of
`cor:correlacion`, any two trees). `obs:correlacion2b`: (i)
`correlacion2_m_one`, `correlacion2_n_one` (equality for `m = 1`, `n = 1`),
`lin_prodRel_swap` (`e(X×Q) = e(Q×X)`); (iv) `lin_copies`,
`correlacion2_antichain_X`, `correlacion2_antichain_Q` (equality for an
antichain); `example` (`native_decide`) for the ratio 4/3 of `L_2 × L_2`.
Not formalised: the hook-product first form of `cor:correlacion`
(`hook_formula` of `ShuffleChains2.lean` not copied); in
`obs:correlacion2b`, (i)'s comparison with `teo:correlacion` (Björner–Wachs),
(ii), (iii) (conjecture), and in (iv) multiplicativity under disjoint sums,
the minimum over the 970 pairs and strictness (computations).

`ShuffleRemarks.lean`. Part I (copies `ShuffleKOrder.lean`
verbatim) certifies by `decide`/`rfl`: `obs:kproducto` for `(C_2, L_1, L_1)`,
`R = a(bc|cb)`, `R' = ba(c|c)` — `kproducto_product_join` (join `(bac, cba)`
in `M_λ × M_μ`), `kproducto_not_image` (no `Sh` term has those words; not
consistent), `kproducto_join` (`cba = R_max` is the only upper bound in
`Sh(S)`, strictly above the product join), via `allSh`/`mem_allSh_iff`,
`exLe_iff_inv_subset`, `inv_iff_invW`; `obs:kpares` for `(L_1, L_1, C_2)`,
`R = c(ab|ba)` — `kpares` (word-level reading: no `Sh` term `Q` has as branch
words the restrictions of `W_λ(R)` to `S_1, S_2`; the wording with ideals of
`V(S_i)^op × V(S_j)` is not formalised). Part II (copies sections A–F of
`ShuffleGrowth.lean` and `e_pos` of `ShuffleLimits.lean`): the error term of
`teo:gamma`(iii) in the word model — `e_blocks`, `e_sqrt`, `clog`/`clog_spec`
(`⌈log_b x⌉` by search), **`gamma_error`**: for `m ≥ 2`, `n ≥ max(1, D)`,
`m^{mn - E(n)} ≤ e cs m n ≤ m^{mn}`,
`E(n) = m (⌊√n⌋ + 2)(2D + 1 + ⌈log_m(mn+1)⌉)` (`errE`), i.e.
`O(√n log n)`; tree link `linExtCount_L_word` of `ShuffleChains2.lean`, cited.
`native_decide` only in two `example`s.

All files are compiled by `scripts/check_all.sh` (through `lake build`), and
`scripts/lean_axiom_audit.sh` checks the axioms of every theorem, module by
module.
`example`s (some use `native_decide`) are not named theorems and are not
covered by the audit.

### `ShuffleCorrelationHooks.lean`

Hook form of `cor:correlacion`: `correlacion_hooks_rat` is
`e(S,T) ≥ (n_S n_T)! / ∏_{v,w} h_v h_w` for all trees (`cellHookProd` is the
literal product over cells, `cellHookProd_eq` its factorisation);
`correlacion_hooks` is the same in `Nat`; `correlacion_hooks_poset` is the
mixed form with `V(T)` replaced by any finite poset `Q` (`S` a tree). Derived
from `correlacion_trees` and `hook_formula`. Forests `S`: paper only.

### `ShuffleCorrelation3.lean`

Paper §`sec:correlacion`, `teo:simetrica3` (symmetric discrete correlation, one
factor arborescent). `riemann` (`lema:riemann3`, general, over `ℚ`), `apow_mono`
(`eq:Mestrella3`), `harris_tau` (`lema:harris3` as used, from `AD_box`),
`star_bound` (`lema:estrella3` with `P(j)=j^r`, i.e. `teo:acotada3` for `Q=Λ_r`),
`simetrica_star` (`Q=Λ_r`, left side `∑_g |L_{≤g}|^r`) and `simetrica_C2` (`m=2`).
Paper only: `eq:hom3`, `lema:PM3`, `lema:estrella3` with general `Π`, the recursion.

### `ShuffleStars.lean`

Paper §`sec:estrellas`. Imports `ShuffleSperner` (namespace `Tree`) and
certifies, with one chain per element of a largest level (kernel `decide`, no
`native_decide`), that these pairs of linear trees and stars are Sperner:
`sperner_L2_St3`, `sperner_L2_St4`, `sperner_L2_St5`, `sperner_L3_St3`,
`sperner_L3_St4`, `sperner_L4_St3`, `sperner_St2_St2`, `sperner_St2_St3`.
Not formalised: `conj:estrellas`, and the computations of `obs:estrellasnuevas`.

### `ShuffleStarsGeneral.lean`

`teo:L2estrella` for every `a` (namespace `StarsGen`): `sperner_L2_St`
(`2 ≤ a`: an antichain of `T a` admissible sets of size `a`, and every antichain
has at most `T a` elements), `sperner_St1_St`, `sperner_L2_St1`; the lemmas
`coord_L2_St` (`lema:coordestrellas`(i), `m = 2`), `SCD.prod`
(`lema:scdproducto`), `scd_singular`, `trinomial`, `antichain_le_of_matchings`
(order-matchings ⇒ width bound), `unimodal_M`. Paper only: the dual pairs
`(St_a, L_2)`, the closed form of `T_a` (values for `a ≤ 8` checked).

### `ShuffleStars2.lean`

Namespace `Cubos`: the reduction of the two-cube statement `D(a,e)` (matching
`[0,2]^a_e ⊔ [0,3]^a_{e-1} → [0,2]^a_{e+1} ⊔ [0,3]^a_e`) of `sec:cubos` to the
top values of `e`, for all `a`: `slicing` (`lema:cortes`), `trivial_range`
(`lema:trivial`), `slicingH`, `copy_all` (`lema:copia`), `step`,
`reduction_upto`, `reduction` (`corol:reduccion`). The classical injections of
the symmetric chain decompositions (de Bruijn et al.) enter as hypotheses. Paper
only: the link with `M_{3,a}` and Sperner, unimodality, the computation (`scripts/shuffle_stars2.py`).

### `ShuffleStars3.lean`

Namespace `Cubos.Cascada`: the strata lemma of `lema:estratos` (`sec:cubos`) for all `a`
(`count_lowers_drop`, `owner_eq`, `star_one_three`, `three_up`, `lowers_strata`, with
`mem_lowers` tying the covered vectors to `Cubos.Cov`) and the final `assembly`: from the
computed base cases `a ≤ 28`, `H(a,e)` at the top values for `a ≥ 29` and the classical
injections below the middle, `D(a,e)` for all `a ≥ 5` (uses `Cubos.copy_all`, `Cubos.reduction`).
The inequality `eq:estrella` for `29 ≤ a ≤ 99` is checked by `native_decide`. Paper only:
the cascade theorem (fractional flows), the analytic lemma, the product theorem of chains.

### `ShuffleStars4.lean`

Namespace `StarStar`: the reduction of the two-layer statement for `(St_2, St_b)`
(`sec:estrellasestrellas`), for all `b` and with `p` an arbitrary function with `n ≤ p n`:
`slicing` (`lema:cortes2`, cutting by the first coordinate), `trivial_range` (`lema:trivial2`),
`copy_all` (`obs:copia2`(i)) and `reduction_upto` / `reduction` (`corol:reduccion2`). The
injections below the centre of `B_{2n}` and those of `D^n` below `p_n` enter as hypotheses
(the hypothesis `hp` is unused, harmless). Paper only: everything else (glued products,
lower part, product theorem, `Δ(b,e)` computations in `scripts/shuffle_stars4.py`).

### `ShuffleStars5.lean`

Namespace `StarStar.Cascada`: the strata lemmas of `lema:estratosD` for `D^b` (`sum_le_count`,
`twelves_ge`, `lowers_strata`, `count_lowers_drop`, `owner_eq`, `star_one_top`, `count_star`,
`top_up`) and `assembly` (`teo:St2todo`: from the computed cases, `H_2` at the top values for
`b ≥ 88` and the layer injections, `Δ(b,e)` for all `b ≥ 8`). `native_decide` examples check
`p_b = ⌊(7b+1)/5⌋` and `(★)` for `88 ≤ b ≤ 1000` (and the failure at `(87,122)`). Paper only:
the cascade `teo:cascadaD` (fractional flows), `lema:analiticaD`; `scripts/shuffle_stars5.py`.

### `ShuffleStars6.lean`

Namespace `Cubos.LmSt`: `(L_m, St_a)` for all `m`. `copy_low` (`lema:capas`), `extend` and `assembly`
(`teo:induccion`) give order-matchings of `M_{m+1,a}` below `K(m+1,a)` from those of `M_{m,a}`, the
classical injections of `[0,m+1]^a` and `D_m`; `ordmatch_L4` is `m = 3` (with `teo:L3todo`), order-matchings
only, below `K`. Strata facts for an arbitrary top value: `lowers_strata_gen`, `count_lowers_drop_gen`,
`owner_eq_gen`, `top_up_gen`, `sum_le_top2/3`. `native_decide` examples: criterion for `81 ≤ a ≤ 419`.
Paper only: displacement cascade, analytic lemma, upper half; `scripts/shuffle_stars6.py`.

### `ShuffleStars7.lean`

Namespace `Cubos.LmSt` (imports `ShuffleStars6`): `(L_5, St_a)`. `ordmatch_L5` is the assembly of `teo:L5todo`
(order-matchings of `M_{4,a}` below `K(4,a)`, the injections of `[0,5]^a` and `D_5` on the band give those of
`M_{5,a}` below `K(5,a)`). `not_DT_low` (`prop:m7`, all `m ≥ 4`, pigeonhole) and `not_DT_seven` (`D_7(a,3a+1)`).
Arithmetic: `cover_poly`, `cover_a` (`corol:criterio5todo`), `disp_q`, `disp_top` (`corol:desplaz5`);
`native_decide` example: slack `200 ≤ a ≤ 400`. Paper only: `teo:cascadalarga`, `lema:familias`,
`lema:analitica5`, max-flows; `scripts/shuffle_stars7.py` (about 100-120 s; `--big` about 5 min, outside `check_all.sh`).

### `ShuffleStars8.lean`

Namespace `Cubos.LmSt` (imports `ShuffleStars7`): `(L_6, St_a)`. `DT_cut` is the cut lemma `lema:cortesm` for every `m`
(slices by the first coordinate); `slices6` is the arithmetic of `corol:cortes6`, `ordmatch_L6` the assembly of `teo:L6todo`
from `D_6` on the band, `ell3_six` and `cover6` the arithmetic of `corol:desplaz6` and `corol:criterio6todo`;
`native_decide` example: slack `300 ≤ a ≤ 400`. Paper only: cascade, `lema:analitica6`, criteria, max-flows;
`scripts/shuffle_stars8.py` (about 4 min; `--big` about 12 min, outside `check_all.sh`).

### `ShuffleStars9.lean`

Namespace `StarStar3` (no imports): `(St_3, St_b)`. `vdowns_length_le`, `vups_length_ge` (`lema:st3grados`: degrees
of `D_3^b`), `one_letter_rank` (rank of a one-letter vector `≤ b`), `rank_le_counts` (`|y| ≤ b + n_2 + 2 n_3`),
`reduction` (`corol:st3reduccion`, abstract induction). `native_decide` examples: `p_b = ⌊(16b+2)/9⌋` and the peak
`N_{p_b+3}` / `N_{p_b+4}`, `b ≤ 300`. Paper only: flows, cascade, analytic lemma, max-flows; `scripts/shuffle_stars9.py`
(about 40 s; `--big` about 95 s).

### `ShuffleCorrelation4.lean`

Namespace `Cor4`: polynomial certificates for `conj:simetrica3` beyond the arborescent class. Integer
polynomials as coefficient lists (`evalP`, `addP`, `shift1`, `shiftN`, `evalP_shift1`), and the principle
`cert_nonneg` (`lema:certC4`): if `p(1+z)` has nonnegative coefficients then `p(K) ≥ 0` for all `K ≥ 1`;
`cert_nonneg_shift` (shift `k`, values `p(1),…,p(k-1)`). Instances: `D·F_{X,Q} ≥ 0` for
`N×N`, `N×K_{2,2}`, `K_{2,2}×K_{2,2}` (`FNN`, `FNK`, `FKK`; `native_decide`), checked against brute force at
`K = 1, 2`. Paper/script only: the interpolation giving `F_{X,Q}`, the `5`- and `6`-element pairs, the rest of
`teo:pequenosC4`; `scripts/shuffle_correlation4.py`.

### `ShuffleProduct.lean`

`teo:producto` in general (namespace `Product`): `teo_producto` — if two
graded posets have normalized flows between consecutive levels and
log-concave Whitney numbers (no internal zeros), so does their product, with
the convolved Whitney numbers; `corol_productocadenas` (products of chains,
unconditional); `pen_of_flow` (`lema:flujonormal`, flow ⇒ PEN); `cube_flow`
(the starting flow of `teo:cascada` on `Cubos.Box`/`Cubos.Cov`). Paper only:
PEN ⇒ flow (Hall), and `W d = c_d` of `Cascada.cube4`.

### `ShuffleAssoc4.lean`

`teo:tamnp` (`sec:tam`), the inequalities only (core Lean 4, no Mathlib).
`low`, `top` define the extreme-size recursions of `lema:tamgrados` on open
trees; `tam_key` is `(1+K)^p + 2K^p <= 2^p K^p + 2` (`lema:tamelem`);
`low_inv`, `top_inv`, `delta_low_nonneg`, `delta_top_nonneg` give
`phi >= kappa^p >= 1`, `psi >= 2 phi` (and `psi' >= 2^(p+1) phi'` if `nu >= 1`)
for every `p >= 2` (`prop:tambajo`, `prop:tamalto`). Paper only: that the
recursions equal the min/max over ideals and the polynomial coefficients, the
zero sets `Z_lo`, `Z_hi`, `lema:tamunario`. Checks: `scripts/shuffle_assoc4.py`.

### `ShuffleUnimodal.lean`

`prop:n2ventana`, `prop:n3amplitud` (core Lean 4, no Mathlib): `sumF_signs` (a sum of
sequences of differences with a sign change at a threshold changes sign between the least and
the greatest threshold), `unimodal_of_signs`, `unimodal_of_spread` (amplitude `<= 1` gives
unimodal). `native_decide` only in examples (`prop:nounimodal`, trees `<= 4` vertices, top
`1,1,1+r`, `ex:n3contra(i)`). Paper only: the asymptotics. Checks: `scripts/shuffle_unimodal.py`.

### `ShuffleSpiders.lean`

Core Lean 4, no Mathlib: `n5:diag` in general (`nxt_cover`, `nxt_mem`, `tp_inj`, `unmarked_iff`,
`copy_tp`, with `rank_eq`, `pos_le`) and the centre arithmetic of `n5:cajas`(iii) (`box_centre`).
Paper only: `n5:trinomial`, `n5:caja`, `n5:esquina`, the layer-1 bound `o_t+1+s <= K-1`, the rest.
Checks: `scripts/shuffle_spiders.py` (about 60 s; `--big` about 42 min in parts, outside `check_all.sh`).

### `ShuffleQSeries.lean`

Core Lean 4, no Mathlib: `rankPoly_L_succ` in general (the paper's `eq:qrec` with `T = L_m`, `m >= 2`; Lean's `L (n+1)` is `L_{n+2}`).
`native_decide` examples: vanishing of the `x^p`, `x^{p+1}` numerator coefficients, `W_{St_3}` up to `x^2`, `F_{L_n,St_a}`, `F_{St_a,St_b}`. Rest: paper.
Checks: `scripts/shuffle_qseries.py` (about 5 s).

### `ShuffleBurnside3.lean`

Core Lean 4, no Mathlib: the arithmetic of `n9:StaLn` in general: `sum_rising` (telescoping `(a+1) sum_j j^(a rising) = N^((a+1) rising)`),
`pow_le_sum` (`N^(a+1) <= (a+1) sum_j j^a`), `R_upper`, `R_lower` (the bounds on `R` in integer form). Paper only: the Burnside identification of `R`, the rest of N9.
Checks: `scripts/shuffle_burnside3.py` (about 4 s).
