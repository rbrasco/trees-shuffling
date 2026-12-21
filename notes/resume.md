# Resume point (2026-12-20)

> Since 2026-12-21 the paper is split into an overview and parts I–V per language
> (`latex/extensiones/extensiones_0_resumen.tex`, `extensiones_I_reticulo.tex`, ...,
> English `extensions_*_en.tex`; see REBUILD_NOTES.md). Mentions of `extensiones.tex` /
> `extensions_en.tex` below are historical; the labels they cite are unchanged and live in the part files.

Done and pushed (main, up to 69f0b5a): all review findings fixed; Lean files for
semantics, binary constant, bounds, coarse disproof, rank symmetry, maximal chains,
associativity, growth; paper integrated and validated (8588e79); check_all passes.

Round 2 status: item 1 and the Chains2/Burnside/HeM parts of 2 are integrated
into extensiones.tex (growth theorems, ShuffleGrowth/ShuffleChains2/ShuffleBurnside
in §Verificación, HeM pinpoints). Sperner: preg:sperner answered negatively
(1867b2a: lean/ShuffleSperner.lean, scripts/shuffle_sperner.py) and integrated
into extensiones.tex §sec:sperner (teo:nosperner, lema:separa, prop:spernerfam,
preg:sperner2; validator findings N1-N3 applied: S = C credited to JKS95, whose
paper we have not read). Round 2 is done; pending: validator audit of the
Sperner diff, `bash scripts/check_all.sh`, push. If JKS95 becomes available,
check whether it contains (C, T*) explicitly.

Round 3 (symmetry2 + assoc2): drafts (now `teo:primeradif`, `sec:primeradif`)
(Lean `ShuffleSymmetry2.lean`, script `shuffle_symmetry2.py`) and assoc2 (`teo:aislamiento`, `teo:familia`)
(Lean `ShuffleAssoc2.lean`, script `shuffle_assoc2.py`) committed (6b39e1d,
845ba3a), validated (round-3 findings S1-S4, A1-A4) and integrated into
extensiones.tex: new subsection `sec:primeradif` after `obs:simevid` (evidence
now up to 13 vertices), new subsections `sec:aislamiento`, `sec:familia`,
`sec:abierto` after `sec:coinciden` (Pregunta moved there as
`preg:coinciden`), §Verificación, Computación, Trabajo futuro, abstract, "Lo
nuevo"; lean/README.md and roadmap updated. Pending: validator audit of the
integration diff, `bash scripts/check_all.sh`, commit and push.

Round 4 (correlation + k-fold grading): drafts correlation (`teo:correlacion`)
(Lean `ShuffleCorrelation.lean`, script `shuffle_correlation.py`) and
krank (`sec:kgraduado`) (Lean `ShuffleKRank.lean`, script `shuffle_krank.py`)
validated (findings C1-C7, K1-K5) and integrated into extensiones.tex:
correlation in §`sec:cadenas` (`lema:volumen`, `teo:correlacion` for any
finite posets, `cor:correlacion` answers the former `preg:correlacion`,
`obs:correlacion2`, `prop:qcorrelacion`; credited as the product extension of
Björner–Wachs / Reiner with the Chan–Pak proof; `teo:cadenasprod` demoted to
`prop:cadenasprod`); new subsection `sec:kgraduado` before `sec:parentesis`
(`conj:kreticulo`); abstract, "Lo nuevo", §Verificación, Computación,
Trabajo futuro, lean/README.md, roadmap updated; new bibitems BW89, CPP23,
CP23, Sta86, BB94, Gre88. Pending: validator audit of the integration diff,
`bash scripts/check_all.sh`, commit and push.

Round 5 (Sperner part 2): draft sperner2 (`sec:sperner2`) (+ Lean
`ShuffleSperner2.lean`: `not_sperner_L2_T11a`, `not_sperner_L2_T11b`; script
`shuffle_sperner2.py`, long runs behind `--big12`, `--sweep12`, `--l2n13`,
`--sweep13 N`, `--stars`) committed (742b15f) and integrated into
extensiones.tex as new subsection `sec:sperner2` after `prop:spernerfam`
(`lema:separaideal`, `teo:sperner12`, `tab:sperner12`, `obs:sperner13`,
`lema:L2`, `prop:hojaraiz`, `lema:tallo`, `prop:tallosL2`, `obs:familiasL2`,
`obs:L2datos`, `conj:L2`, `obs:estrellas`, `conj:estrellas`; `preg:sperner2`
moved to its end and merged with the draft's `preg:sperner3`);
`obs:spernerbusqueda` (no more "19 unchecked"), abstract (one clause), "Lo
nuevo", §Verificación, Computación, Trabajo futuro, lean/README.md, roadmap
updated. JKS95 credit unchanged. Pending: validator audit of the integration
diff, `bash scripts/check_all.sh`, commit and push.

Round 5b (correlation for any posets + k-fold lattice): drafts
correlation2 (`teo:correlacion2`) (Lean `ShuffleCorrelation2.lean`, script
`shuffle_correlation2.py`) and klattice (`teo:kreticulo`) + its Lean note
(Lean `ShuffleKLattice.lean`, `ShuffleKLatticeTrees.lean`, script
`shuffle_klattice.py`) validated (validation_round5: C1-C3, W1-W4, K1-K7) and
integrated into extensiones.tex: `teo:correlacion2`, `teo:correlacion2disc`,
`lema:AD`, `lema:marginales`, `lema:dominancia`, `lema:transporte`,
`lema:polorden`, `obs:correlacion2b` at the end of §`sec:cadenas`
(`obs:correlacion2`(ii) updated; credit Shepp 1980/1982, Karlin–Rinott 1980,
Rosenblatt 1952, Rüschendorf 1981, Müller–Stoyan 2002 §3.10; not an instance of
Winkler's universal correlation); `conj:kreticulo` replaced by `teo:kreticulo`
with `prop:kfamilias`, `defi:kperezoso`, `lema:kperezoso`, `lema:kclave`,
`corol:kmultinomial`, `obs:kproducto`, `obs:kpares`, `obs:kevidret`,
`obs:kleanret` in §`sec:kgraduado`; abstract, "Lo nuevo", §Verificación,
Computación, Trabajo futuro, lean/README.md, roadmap updated; new bibitems
AD78, She80, She82, KR80, Ros52, Rus81, MS02, Win83, Bri85, Fis92, Bj84,
BjBr05. Pending: validator audit of the integration diff,
`bash scripts/check_all.sh`, commit and push.

Round 6 (symmetry3 + assoc3 + literature): drafts symmetry3 (`teo:segunda`)
(Lean `ShuffleSymmetry3.lean`, script `shuffle_symmetry3.py`; commit 242e3fa)
and assoc3 (`sec:assoc3`) (Lean `ShuffleAssoc3.lean`, script
`shuffle_assoc3.py`; commit fa50d6b) validated (validation_round6: A1-A6,
B1-B4, C1-C4) and integrated into extensiones.tex: new subsection
`sec:segundadif` after `sec:primeradif` (`teo:tallo2`, `teo:segunda`,
`cor:segunda`, `lema:multicadenas`, `lema:espinas`, `teo:aranastallo`,
`prop:famBlejos`, `lema:E`, `prop:famBcerca`, `prop:escobas2`,
`cor:escobas12`, `obs:simevid3`); new subsections `sec:assoc3`, `sec:clase`,
`sec:criterios`, `sec:assoc3abierto` after `sec:abierto` (`teo:fijos`,
`corol:subreticulo`, `corol:congruencias`, `teo:formulas`,
`corol:trespartes`, `teo:criterios`, ...). Literature (literature_round6):
`(C, T*)` credited to Vince–Wang 2007 (T* = T_3, antichain A_{y;7,8}; Fig. 1
caption says 11 vertices, drawing has 12), JKS95 "probably"; Winkler /
Brightwell / Fishburn sentence rewritten from abstracts and zbMATH. Exploratory
counts not reproduced in full are labelled (273/242/31, 349/275, 77 616).
Abstract, "Lo nuevo", §Verificación, Computación, Trabajo futuro,
lean/README.md, roadmap updated. Still open: `conj:simetria` in general
(brooms k >= 3), `conj:tamanos` in general (also n = p), sublattice for
non-corolla U. Pending: validator audit of the integration diff,
`bash scripts/check_all.sh`, commit and push.

Round 7 (brooms): draft brooms (`teo:escobas3`) (Lean `ShuffleSymmetry4.lean`,
script `shuffle_symmetry4.py`; commit c9504e5) validated (validation_round7:
R7-1..R7-8, no mathematical error) and integrated into extensiones.tex and
extensions_en.tex: new subsection `sec:escobas` after `sec:segundadif`
(`teo:escobas3`: for k >= 0, m >= 2, F_{C_1^k[St_m],T} palindromic iff
V(T) = V(S); computer-assisted through the finite search `prop:pequeno`;
`lema:tallo3`, `lema:clase`, `corol:Es`, `prop:reduccion`, `lema:integral`,
`lema:fondo`, `prop:grande`, `corol:medio`, `obs:cercanos`, `obs:simevid4`).
Findings applied: c_{theta+1} from 15 vertices, c_{k+4} and c_8 only above 21
(26-vertex c_8 example added); obs:simevid3 now says which k its statistic
uses (no "correction"); local symbols renamed (kappa -> theta, eps -> xi,
lambda_0/z_0/z_1 -> mu_0/mu_1/mu_2, e(u) -> e'(u), trees E1/E2 -> W_1/W_2,
ell_T -> chi_T); prop:pequeno phrased on the extended tree t' and matched to
the script's "beyond depth 7,4,5,6,6"; lema:clase parenthetical; "Lo que queda
abierto" of sec:primeradif/sec:segundadif and the sec:segundadif intro
updated. Abstract, "Lo nuevo", §Verificación, Computación, Trabajo futuro,
lean/README.md, roadmap updated; both PDFs rebuilt. Not done (lean/ is
("first asymmetric" for E2/cert_E1_k3). Still open: `conj:simetria` in
general. Pending: validator audit of the integration diff, English title
footnote hash, `bash scripts/check_all.sh`, commit and push.

Round 8 (Lean gap closing): three new Lean files, (notes integrated into `sec:verificacion`): `ShuffleBurnside2.lean` (136e0ad;
`|Fix g| = |J(P/<g>)|` in general, `prop_burnside` = the paper's formula),
`ShuffleChainBounds.lean` (255a69e; `prop:cadenasprod` with `lema:bosques`,
coefficientwise `prop:qcorrelacion` for finite posets), `ShuffleKOrder.lean`
(35e9c95; `prop:korden` (ii)-(iv), meet via reversal, `prop:kfamilias` (i)/(ii)).
Integrated into extensiones.tex and extensions_en.tex: abstract Lean-scope
sentence, remark after `prop:burnside`, `prop:cadenasprod` paragraph, "Una
versión discreta", "Antecedentes", `obs:kleanret`, `obs:klean`, §Verificación
(new paragraphs for the three files; Chains2/Burnside/Correlation/KLatticeTrees
"not formalised" sentences updated), Trabajo futuro; lean/README.md, roadmap
updated; both PDFs rebuilt. Still paper only: dendroidal side of Burnside,
`prop:korden` (v), `t -> 1^-` and volume argument (`teo:correlacion`,
`cor:correlacion`), Fekete. Pending: validator audit of the integration diff,
`bash scripts/check_all.sh`, commit and push.

Round 9 (dendroidal half + linear k-fold order): two new Lean files, (notes integrated into `sec:verificacion`):
`ShuffleDendroidal.lean` (faf3e02; `teo:reticulo` dendroidal half `reticulo`,
`cor:reticulo` (i)-(iii), count `card_shuffles_eq_sh`) and
`ShuffleKOrderLinear.lean` (87a5ae1; `prop:korden` (v), `cover_iff_step`).
Integrated into extensiones.tex and extensions_en.tex: abstract Lean-scope
sentence, sentence after `teo:reticulo` and new `obs:reticulolean` after
`cor:reticulo`, `obs:kleanret`, `obs:klean`, §Verificación (ShuffleLattice
"not formalised" sentence replaced; new paragraphs for both files; k-fold "No
formalizado" now only `obs:kproducto`, `obs:kpares`, term identification),
Trabajo futuro (formalisation item removed); lean/README.md, roadmap updated;
both PDFs rebuilt. Still paper only: maximal-chain length `n_S n_T` as such,
`cor:reticulo` (iv), IsSh terms = trees, dendroidal side of Burnside.
Pending: validator audit of the integration diff, `bash scripts/check_all.sh`,
commit and push.

Round 10 (Burnside on shuffle trees + limits): two new Lean files, (notes integrated into `sec:verificacion`):
`ShuffleBurnsideDendroidal.lean` (92cea57; `tact`, `br_tact`, `vact`,
`tact_eq_vact`, `prop_burnside_dendroidal`, `fix_shuffles_dendroidal`,
`burnside_relabel`, `fix_relabel`) and `ShuffleLimits.lean` (c3994f8;
ε–N limits over `Rat`: `fekete`, `gamma`/`gamma_rat`/`gamma_natural`,
`omegaPoly_bounds`, `lead_le`, `limit_transfer`, `correlacion2_of_discrete`).
Integrated into extensiones.tex and extensions_en.tex: abstract Lean-scope
sentence, remark after `prop:burnside`, Lean-scope paragraph after
"Antecedentes" (teo:gamma/teo:correlacion), "Formalización y comprobaciones"
of teo:correlacion2, §Verificación (new paragraphs for both files;
Chains2/Burnside/Burnside2/ChainBounds/Correlation2 "not formalised"
sentences updated), Trabajo futuro (maximal-chains item); lean/README.md,
roadmap updated; both PDFs rebuilt. Still paper only: literal identification
of the two Burnside encodings, `Aut S -> Aut V(S)` onto for reduced trees,
expansion of `lema:polorden`, `teo:correlacion2disc`, `t -> 1^-` and volume
argument, uniform estimate of `teo:gamma`(iii), binary constant `c`.
Pending: validator audit of the integration diff, `bash scripts/check_all.sh`,
commit and push.

Round 11 (correlation fully formalised + remarks): two new Lean files, (notes integrated into
`sec:verificacion`):
`ShuffleCorrelationFull.lean` (3a640b9; `correlacion2disc`, `correlacion2`
for all finite posets as relations on `{0..p-1}`; `AD_box` on `[K]^j`,
`marginales`, `dominancia`, `polorden`, `ebar_top`; column-by-column coupling
`main_ind`/`col_step`/`quant_fiber`/`lim_d`) and `ShuffleRemarks.lean`
(416f2d9; `kproducto_product_join`, `kproducto_not_image`, `kproducto_join`,
`kpares` by decide/rfl; `gamma_error` with `e_blocks`, `e_sqrt`, `clog`).
Integrated into extensiones.tex and extensions_en.tex: abstract Lean-scope
sentence, new sentence after the proof of `teo:gamma`, Lean-scope paragraph
(uniform estimate), "Formalización y comprobaciones" of `teo:correlacion2`
(rewritten), `obs:kproducto`, `obs:kpares`, `obs:kleanret`, §Verificación
(new paragraphs for both files; Correlation2/Limits/k-fold "not formalised"
sentences updated), Trabajo futuro (maximal-chains item); lean/README.md,
roadmap updated; both PDFs rebuilt. Still paper only: `lema:AD` for arbitrary
lattices, continuous `lema:transporte`, `obs:correlacion2b`, `X^op × Q` form
and link to trees (`cor:correlacion` via `V(S)`), ideal wording of
`obs:kpares`, IsSh terms = trees, `t -> 1^-` and volume argument, binary
constant `c`. Pending: validator audit of the integration diff,
`bash scripts/check_all.sh`, commit and push.

Round 12 (shuffles as trees + correlation for trees): two new Lean files, (notes integrated into
`sec:verificacion`):
`ShuffleTreeModel.lean` (ecc36e7; `ShTree ts`, trees with k-tuple edges, 11
conditions; `bijection ts : Bij (ShOf ts) (ShTree ts)` for any list of trees
incl. stumps and η, `treeOf_injective`, `treeOf_surjective`, `bijection2`,
`colour_two`) and `ShuffleCorrelationTrees.lean` (924baba; `lin_op`,
`correlacion2_op`, `lin_prodRel_op`, `ext_eq_lin`, `relV`,
`linExtCount_eq_lin`, `linExtCount_C_eq_lin`, `correlacion_trees`;
`obs:correlacion2b` (i) `correlacion2_m_one`/`_n_one`, `lin_prodRel_swap`,
(iv) `correlacion2_antichain_X`/`_Q`, 4/3 example). Integrated into
extensiones.tex and extensions_en.tex: abstract Lean-scope sentence,
`obs:reticulolean`, `obs:kleanret`, Lean-scope paragraph after `cor:correlacion`
proofs, "Formalización y comprobaciones" of `teo:correlacion2`, `shkq`
remark, §Verificación (new paragraphs for both files; KRank, Correlation,
ChainBounds, KLatticeTrees, Dendroidal, BurnsideDendroidal, CorrelationFull
sentences updated), Trabajo futuro (maximal-chains item); lean/README.md,
roadmap updated; both PDFs rebuilt. Still paper only: composites of
`bijection2` with `reticulo`/exchange order/Burnside actions (independent
files), hook form of `cor:correlacion`, `obs:correlacion2b` (i) comparison
with BW, (ii), (iii), (iv) multiplicativity/minimum/strictness, `lema:AD` for
arbitrary lattices, continuous `lema:transporte`, ideal wording of
`obs:kpares`, `t -> 1^-` and volume argument, binary constant `c`. Pending:
validator audit of the integration diff, `bash scripts/check_all.sh`, commit
and push.

Round 2 (original plan):
1. [done] Validate `teo:gamma` (growth) + `lean/ShuffleGrowth.lean`
   (gamma(S) = n_S^{n_S}, e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S}). Key check: the Lean
   word model `e cs m n` is now linked to e(S, L_n) (`linExtCount_L_word`). Then integrate into
   the maximal-chains subsection (conj:cadenas becomes theorems; obs:correlacion new).
2. Unfinished, unreviewed, uncommitted work in `wip/` (git-ignored):
   - [done, in lean/] `ShuffleSperner.lean`: preg:sperner answered negatively (counterexamples + families).
   - [done, in lean/] `ShuffleChains2.lean`: Lean for e(S,T)=e(T,S), hook formula, lower bounds, walk model.
   - [done, in lean/] `ShuffleBurnside.lean`: Burnside formalisation (prop:burnside).
   - [done, applied] `hem_citations.md`: attempt to verify Heuts-Moerdijk section 4.4 pinpoints.
   Restart each agent from its file (re-check before trusting), move to lean/ only
   once it compiles and `scripts/lean_axiom_audit.sh` is clean.
3. Protocol: research agent -> validator -> writer integrates -> validator audits diff
   -> `bash scripts/check_all.sh` -> push.
