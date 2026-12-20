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
proved in `ShuffleSemantics.lean` (below).

The following files are self-contained as well (each copies, literally, the
definitions it needs from the files above; wherever `L n` appears it has
`n+1` vertices, so `L 1` is the paper's `L_2`). None uses `sorry` or axioms beyond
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
`scripts/shuffle_symmetry.py`).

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
check 2, 16, 192, Catalan, 24444 and 91. The limit `γ(S) = n_S^{n_S}` (Fekete,
roots) is done on paper.

`ShuffleChains2.lean` copies the word model of `ShuffleGrowth.lean`
(namespace `ShuffleGrowth`) and the definitions of `ShuffleSemantics.lean`, and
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
Not formalised: Fekete and the limits, the Kreweras closed forms, and
`e(S,T) ≥ e(S,C)^{n_T} e(T,C)^{n_S}` (paper, Thm. `teo:cadenasprod`).

`ShuffleBurnside.lean` formalises Prop. `prop:burnside` on the admissible-set
side: Burnside's lemma in counting form for a finite group given as a list
(`burnside`); `G = Aut V(S) × Aut V(T)` maps ideals to ideals of the same size
(`actSet_isIdeal`, `length_actSet`); fixed ideals are the unions of
`⟨g⟩`-orbits that are ideals of the orbit quotient, and that quotient relation
is a partial order (`fixed_shuffle_iff`, `quotient_order`);
`burnside_shuffles`. The table (22, 42, 108, 20, 35, 66, 99 orbits) is
evaluated by `native_decide` in `example`s, the orbit counts via the proved
lemma. The general count `|Fix g| = |J(P/⟨g⟩)|` is checked on those examples
only, and the dendroidal side (shuffles as trees, reduction to reduced trees)
is not formalised.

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

All files are compiled by `scripts/check_all.sh`, and
`scripts/lean_axiom_audit.sh` checks the axioms of every theorem.
