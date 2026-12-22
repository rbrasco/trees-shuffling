# Roadmap: extending the thesis

> **Paused (2026-12-21):** new research rounds are paused at the user's request. See latex/articulos/nota_tutor.pdf (Spanish, 2 pp.) for the three strongest candidates and their risks; next step is the tutor's feedback. Unfinished, unvalidated round-22 work (N4 self-dual, N7 k-fold Möbius) is in wip/round22/ (gitignored) and the untracked lean/ShuffleKMobius.lean, scripts/shuffle_kmobius.py.
>
> **Next goals (start only after the tutor's feedback; no new research rounds until then):**
> - P1 Literature check (first pass done 2026-12-22): nothing found for `III-teo:correlacion2` / `III-teo:simetrica3`, but Shepp, Winkler, Fishburn, Sidorenko originals unread (paywalled; library access needed).
> - P2 Done (2026-12-22): part (i) of `I-teo:n12caras` is Heuts–Moerdijk's thinness remark (Prop. 4.10); Cisinski–Moerdijk Lemma 1.2 covers S linear; credited in Part I. Open: does the Euler characteristic follow from Bašić–Nikolaus stable equivalences?
> - P3 Short-paper drafts for all three topics, each independently AI-reviewed: `latex/articulos/{dendrices,correlacion,sperner}.tex` (build `scripts/build_articles.sh`). Next: tutor picks one; rewrite by hand, AI use disclosed; arXiv first. Author TODO in sperner.tex: check Engel §4 for a known non-Sperner distributive lattice.
> - P4 Shorten the extension document (target ≤ 150 pp. in total) once the paper topic is fixed.
> - P5 Decide whether round-22 work (N7: k-fold lattices are spheres or contractible; N4: self-dual case) is worth validating.

Add genuine mathematics on top of the submitted thesis (*El producto tensorial de conjuntos
dendroidales*, UB 2022) without touching it. Paper: `latex/extensiones/` = overview
`extensiones_0_resumen.tex` + parts `extensiones_{I_reticulo,II_rangos,III_cadenas,IV_sperner,
V_asociatividad}.tex` (English twins `extensions_*_en.tex`; build `scripts/build_papers.sh`).
Code: `scripts/` (all run by `scripts/check_all.sh`), Lean: `lean/` (`lean/README.md` maps files
to labels). Round-by-round history is in `git log`; this file is only the current state.
Labels below are those of the part files (cite across parts as `II-teo:...`).

## Status by area

### 1. Lattice and counting — Part I (`extensiones_I_reticulo.tex`)
- Proved: `teo:reticulo`, `cor:reticulo` (`Sh(S,T) = J(V(S)^op × V(T))`; one percolation = one
  cover; graded; maximal chains of length `n_S n_T`); bounds `teo:cotas` from `lema:mono`, vs
  Hoffbeck–Moerdijk `obs:compHM`; no tight bound in `(n,h,w)` (`prop:imposible`) nor up to a
  bounded factor with `d` added (`teo:noF`, amplification `lema:amplif`); families `prop:dp`,
  `cor:estrella` (`sh(S,St_m) = Σ_{A∈J(V(S))} |↑A|^m`), complete binary trees `prop:binarios`
  (`log₂ β(p,p) ~ c·4^p`); orbits of `Aut V(S) × Aut V(T)` by Burnside `prop:burnside`;
  link with the shuffle series of Ahmad–Dolores-Cuenca–Shabbir `obs:series`; drawings `sec:dibujos`.
- Open: growth of the worst ratio (`obs:coarse`); closed form of `c = 0.38799589…`.
- Lean: `ShuffleLattice`, `ShuffleDendroidal`, `ShuffleTreeModel`, `ShuffleBounds`, `ShuffleCoarse`,
  `ShuffleFamilies`, `ShuffleBinary` (enclosure of `c`), `ShuffleBurnside{,2,Dendroidal}`.
  Gaps: chain length `n_S n_T` as such, `cor:reticulo`(iv), composite `bijection2 ∘ reticulo`,
  `Aut S → Aut V(S)` onto for reduced trees.

### 2. Rank symmetry — Part II (`extensiones_II_rangos.tex`)
- Proved: q-recursion `prop:qrec`, inversion `cor:inversion`; neither symmetric nor unimodal in
  general (`prop:nounimodal`, minimum `n_S+n_T = 8`). Symmetry: `lema:simconm`, `prop:simsuf`,
  `prop:coefbajos`, `cor:simnec`; difference machinery `teo:primeradif`, `teo:segunda`.
  `conj:simetria` (symmetric iff `V(S) ≅ V(T)` or both linear) proved when one tree is linear or a
  star (`teo:simcasos`), for caterpillars/spiders (`cor:orugasaranas`), when one tree has ≤ 1
  branching vertex (`teo:aranastallo2`) or ≤ 2 leaves (`corol:w2`), for brooms (`teo:escobas3`,
  computer-assisted; by hand except nine `(m,k)`, `obs:sim6escobas`), for long stems
  `C_1^k[X]`, `k ≥ n_X−1`, `r_X ≥ 2`, `n_X ≤ 16` (`teo:largos`, `teo:sim6B`, `cor:sim6largos`).
  Evidence: all pairs up to 13 vertices per tree (exact up to 9; `obs:simevid`).
- Open: `conj:simetria`; `C_1^k[X]` with `k ≤ n_X−2`; case (A) for `n_X ≥ 17`; the nine broom
  pairs by hand; any characterisation of rank-unimodality.
- Lean: `ShuffleRank`, `ShuffleSymmetry{,2,…,6}`; not formalised: the combinatorial part of
  `teo:escobas3` and its finite search (`prop:pequeno`).

### 3. Maximal chains and correlation — Part III (`extensiones_III_cadenas.tex`)
- Proved: chains = linear extensions (`prop:cadenas`), `prop:cadenasgen` (symmetry, hook formula for
  `e(S,C)`, products); walk model `teo:caminos` (Catalan, Kreweras `cor:kreweras`);
  `e(St_a,L_2) = 2^a (a!)^2` (`teo:estrellaL2`); `γ(S) = n_S^{n_S}` (`teo:gamma`; any finite poset,
  `obs:gammageneral`(i)); `prop:cadenasprod`; row/column correlation `teo:correlacion`,
  `cor:correlacion`, q-version `prop:qcorrelacion` (with `|Q| = 1`: Björner–Wachs, Reiner);
  any two finite posets `teo:correlacion2` via `teo:correlacion2disc`; symmetric discrete form
  `eq:simetrica3` for an arborescent factor (`teo:simetrica3`), for all `|X|,|Q| ≤ 5` or
  `≤ 6 × ≤ 4` (`teo:pequenosC4`), (M) up to 11 elements (`corol:MC4`), closure `prop:cierreC4`.
- Open: `conj:simetrica3` (N, K_{2,2}, … beyond those ranges) and `conj:monotonaC4` (implies it);
  q-version (`obs:q3`, `obs:correlacion2b`(i)); equality cases (`obs:correlacion2b`(iv));
  correction exponent `n^{-α}` (`obs:gammageneral`(ii)); a general formula for `e(S,T)`.
- Lean: `ShuffleChains{,2}`, `ShuffleGrowth`, `ShuffleLimits`, `ShuffleChainBounds`,
  `ShuffleCorrelation{,2,3,4,Full,Trees,Hooks}`; not formalised: `t → 1^-` and the volume argument
  of `teo:correlacion`, Kreweras closed forms, `lema:AD` for arbitrary lattices, `lema:transporte`.

### 4. Sperner — Part IV (`extensiones_IV_sperner.tex`)
- Proved: not Sperner in general (`teo:nosperner`, `lema:separa`; `(C,T*)` is Vince–Wang's `T_3`,
  new `(L_2,T_10)`, `(L_2,T'_10)`); complete list for `n_S+n_T ≤ 12` (`teo:sperner12`, computed);
  `n_S+n_T = 13` all but 4 pairs (`obs:sperner13`); `prop:spernerfam`, `prop:tallosL2`. For all
  `a`: `(L_2,St_a)` (`teo:L2estrella`, width = central trinomial), `(L_3,St_a)` (`teo:L3todo`),
  `(L_4,St_a)` (`teo:L4todo`), `(L_5,St_a)` (`teo:L5todo`), `(L_6,St_a)` (`teo:L6todo`), and `(St_2,St_b)`, `(St_3,St_b)` for
  all `b` (`teo:St2todo`, `teo:St3todo`); `L_3`–`L_6`, `St_2`, `St_3` given computed base cases. Tools: product theorem
  `teo:producto` (Harper; Hsieh–Kleitman) and `corol:productocadenas`, cascades `teo:cascada`,
  `teo:cascadalarga`, `teo:cascadaD`, displacement `teo:desplazamiento`. `prop:m7`: `D_m` fails
  for `m ≥ 7`, so `conj:Dm` (proved for `3 ≤ m ≤ 6`) is superseded by `conj:Dmbis`.
- Open: `conj:estrellas` — `(L_m,St_a)`, `m ≥ 7` (`conj:Dmbis`; `(L_6,St_a)` done; what is missing: `obs:mseis`) and `(St_a,St_b)`, `a ≥ 4` (computed `b ≤ 7` for `a = 4`; `obs:Stab`;
  `a = 4` has the same two-layer shape as `a = 3`, `μ_4 = 37/17 > 2`, `obs:st3general`; `a ≥ 5` needs three layers); `preg:sperner2`; `conj:L2`; `conj:nmp`, `conj:nmp2` (no longer needed); a
  characterisation of Sperner pairs.
- Lean: `ShuffleSperner{,2}`, `ShuffleStars{,General,2,…,7,9}`, `ShuffleProduct` (`teo:producto`).

### 5. Several trees and associativity — Part V (`extensiones_V_asociatividad.tex`)
- Proved: k-fold recursion `prop:reck` (leaf edges matter for `k ≥ 3`, `obs:hojas`); iterated
  products see the pairwise-consistent shuffles (`prop:iterado`); `ex:noasoc` = Heuts–Moerdijk
  Ex. 4.27; `teo:comparacion`, `prop:minimal`; isolation `teo:aislamiento`; infinite family
  `teo:familia`, `teo:familiaformas`; `corol:conjcorolas`; `U = C_p`: fixed points `teo:fijos`,
  sublattice `corol:subreticulo` (not convex, `obs:noconvexo`), `corol:congruencias`;
  `(S,C_n,C_p)`: `teo:formulas`, `corol:trespartes`, `teo:criterios`, `corol:aridades`,
  `corol:L1`; `conj:tamanos` for `n = p` (`teo:tamnp`). k-fold grading `prop:kqrec`,
  `prop:kinversion`, `teo:kN`, `prop:korden`, `teo:kgraduado` (graded iff all linear, or `k = 3`
  with arities `p, p+m−1, m`); the exchange order is a lattice (`teo:kreticulo`, join = lazy
  shuffle), embedded in a product of multinomial lattices (`corol:kmultinomial`).
- Open: `conj:asoc`; `conj:tamanos` (`n ≠ p`: `sec:tamnnp`, 457 coincidences all separated);
  `preg:coinciden`; sublattice / analogue of `teo:fijos` for non-corolla `U`
  (`sec:assoc3abierto`); identification with maximal dendrices (start: HeM Prop. 4.30,
  `obs:categorico`).
- Lean: `ShuffleAssoc{,2,3,4}`, `ShuffleKRank`, `ShuffleKLattice{,Trees}`, `ShuffleKOrder{,Linear}`,
  `ShuffleRemarks`, `ShuffleTreeModel`.

### 6. Homotopical filtration — overview, Trabajo futuro (i)  [deferred: needs the CM model structure]
Filtration of `Ω[S] ⊗ Ω[T]` by a linear extension of the lattice (HHM; HeM Lemma 6.24, Cor. 6.26).
Its combinatorial core is goal N6.

### 7. Tooling and Lean
- `scripts/check_all.sh` runs the paper's scripts (default ranges) and `lake build` of `lean/`;
  long runs sit behind flags (`--big`, …) or in `*_big.py`. Axioms: `scripts/lean_axiom_audit.sh`.
- Lean 4.36 Lake project: 53 `lean/ShuffleX.lean` files over shared modules in `lean/Shuffle/`;
  formalisation gaps are listed under "Lean" in each area (none blocks the paper).

## Open conjectures: priority targets
1. `conj:Dmbis` for `m = 6` (II→IV): `obs:mseis`(i) lists the missing pieces (analytic lemma for
   `[0,6]^a`, exact criterion in a moderate range, max-flows for small `a`). M.
2. `(St_3,St_b)` for all `b` (`conj:estrellas`): extend `teo:cascadaD` to `D_3^b`
   (`obs:Stab`(ii)–(iii): `corol:Dab` gives the top layer for `b ≥ 5`). M–L.
3. `conj:tamanos` for `n ≠ p` (`sec:tamnnp`): needs a less local size invariant. M–L.
4. `conj:simetrica3` for `X = N` or `K_{2,2}` and all `Q` (then via `conj:monotonaC4`). L.
5. `conj:simetria`: `C_1^k[X]` with `k ≤ n_X−2`, then case (A) without size bound. L.

## Nuevos objetivos / New goals
Beyond the open problems of the paper. Difficulty: S (a round), M (2–3 rounds), L (open-ended).
Quick check (2026-12-21, not in repo): with the q-recursion, `F_{S,L_n}` is unimodal for all
`S` with ≤ 7 vertices and `n ≤ 12` except `n = 2` for `T`, `T'` of `prop:nounimodal` and
`C_1[T]`, `C_1[T']`; and `F_{S,S}` is unimodal for all `S` with ≤ 7 vertices.
- **N1. q-shuffle series. DONE** (`II-sec:n1`: `teo:n1serie`, `prop:n1calculo`, `cor:n1gancho`, `teo:n1reciprocidad`, `teo:n1palindromo` (known, Stanley; direct proof), `prop:n1familias`, `obs:n1invariante` (computed); Lean `ShuffleQSeries.lean`; `scripts/shuffle_qseries.py`, ~5 s, in `check_all.sh`). *Open:* `preg:n1L2` (does `F_{S,L_2}` determine `S`?). Original plan: *Statement:* `Σ_n F_{S,L_n}(q) x^n = W_S(q,x) / ∏_{i=0}^{n_S}(1 − x q^i)`,
  with `W_S = Σ_{σ ∈ L(V(S))} x^{des σ} q^{maj σ}` (suitable labelling); give `W_S` for forests and
  q-versions of `cor:estrella`, `prop:dp`. *Why:* q-refines the shuffle series of ADS (`obs:series`)
  and the order-polynomial formula; `W_S(q,1)` is Björner–Wachs's q-hook formula, already used in
  `prop:qcorrelacion`. *Approach:* ideals of `V(S)^op × [n]` = `V(S)`-partitions with parts ≤ n
  (Stanley EC1 §3.15); test the q-Hadamard calculus on series-parallel posets in `shuffle_series.py`. S.
- **N2. Limit laws for the rank. DONE** (`II-sec:n2ley`, `IV-teo:n2TCL`, `IV-lema:n2holgura`;
  `scripts/shuffle_ranklaw.py`, ~12 s, in `check_all.sh`). *Proved:* exact `P`-partition mixture
  `F_{S,L_n}` (`prop:n2ppart`), mean/variance asymptotics with the shape term `c(S) <= 0`
  (`teo:n2momentos`), Irwin–Hall limit with explicit `O(1/n)` bounds (`teo:n2IH`, given Davenport),
  central window of width `(p-1)^2/4` outside which `F_{S,L_n}` is monotone (`prop:n2ventana`), FKG
  (`prop:n2FKG`), uniform CLT for `(L_m,St_a)`, error `23/sqrt(a)` (`IV-teo:n2TCL`, given the
  Berry–Esseen constant; local part via Petrov). *Sketch:* `IV-lema:n2holgura` (limits only, not the
  explicit constants of the Part IV lemmas). *Cited:* `teo:n2Lgrande` (CLT for `n >> n_S^{3/2}`)
  rests on Höglund (original text not consulted). *Open:* `conj:n2TCL` (CLT for `min(n_S,n_T) -> oo`),
  `preg:n2varianza` (`Var H <= C n_S n_T (n_S+n_T)`?). **N3 input:** non-unimodality can only occur
  in the central window `|k - pn/2| <= (p-1)^2/8`, so N3 reduces to the `O(p^2)` central
  coefficients (`obs:n2ventana`).
- **N3. Eventual unimodality. DONE** (`II-sec:n3`: `teo:n3eventual`, `prop:n3certificado`,
  `teo:n3clasif`, `teo:n3LC`, `teo:n3tallos`; Lean `ShuffleUnimodal.lean` (sign/amplitude argument);
  checks `scripts/shuffle_unimodal.py`). *Result:* `F_{S,L_n}` is unimodal for `n ≥ n_0(S)`, effective;
  `n_0 ≤ 103, 186, 50, 63` for `p = 5..8`; for `n_S ≤ 8` unimodal except the 15 known cases
  (`n ∈ {2,4}`); no internal zeros, never log-concave; long stems `C_1^k[X]` (tail criterion,
  counterexamples `ex:n3contra`). *Open:* `preg:n3cota` — is `F_{S,L_n}` unimodal for every `S` and
  all `n ≥ 5` (or is there an `n_0` independent of `S`)? Data to 14 vertices: defects only for `n ≤ 4`.
- **N4. The self-dual case `S = T`.** *Statement:* `F_{S,S}` (palindromic, `prop:simsuf`) is
  unimodal and `Sh(S,S)` is Sperner for every `S`. *Why:* `V(S)^op × V(S)` is self-dual; `S = L_m`
  gives `L(m,m)` (Sperner by Stanley/Proctor's sl₂; symmetric chains open); `(St_a,St_a)` is the
  diagonal of `conj:estrellas`. *Approach:* compute to 9–10 vertices (max-flow widths as in
  `shuffle_sperner2.py`); seek an sl₂ pair on `J(P^op × P)` à la Proctor; `(St_a,St_a)` via N5. L.
- **N5. Sperner for `(L_m, C_a[X,…,X])`, all `a`. mostly done for `m = 2` (open: one odd leg, `a >= 3`)** (`IV-n5:L2arana`: `(L_2, spider)`
  Sperner for `a >= 2` legs with number of odd legs `!= 1`, width `[q^|λ|] ∏ [ℓ_j+2 choose 2]_q`;
  `IV-n5:L2igual`, `IV-n5:dospatas`; `scripts/shuffle_spiders.py`, `lean/ShuffleSpiders.lean` for
  `n5:diag` and the box centres). *Remains:* exactly one odd leg and `a >= 3` (computed for
  `n_T <= 14`, `IV-n5:imparuno`); `m >= 3` with `ℓ >= 2` (reduction `IV-n5:induccion` needs the
  two-layer statement `D^λ_m`; computed in a range, `IV-n5:calculos`); trees with two maximal
  vertices and stem `h >= 1` (`IV-n5:conj`). M.
- **N6. Combinatorial core of the homotopical filtration.** *Statement:* for open `S`, `T`, a linear
  extension `R_1 < … < R_N` of `Sh(S,T)` and `A_0 = ∂Ω[S] ⊗ Ω[T] ∪ Ω[S] ⊗ ∂Ω[T]` (or an inner horn),
  describe `Ω[R_i] ∩ A_{i−1}` as a union of faces of `R_i` and show each step is a sequence of
  inner-horn pushouts; decide whether every linear extension works (count them for small pairs).
  *Why:* the step HHM / HeM (Lemma 6.24, Cor. 6.26) need, in lattice terms (covers,
  `cor:reticulo`(ii)); purely combinatorial, so area 6's model-structure blocker does not apply.
  *Approach:* script faces of shuffles (`ShuffleTreeModel` encoding) for `(L_1,C_n)`, `(L_m,L_n)`
  (classical prism case), `(C_2,C_2)`; read off the new faces at each cover; conjecture, prove. M–L.
- **N7. Möbius function of the k-fold exchange lattice.** *Statement:* on `Sh(S_1,…,S_k)`
  (`teo:kreticulo`), `μ ∈ {0, ±1}`, `μ(x,y) ≠ 0` iff `y` is the join of the atoms of `[x,y]`, and open
  intervals are spheres or contractible. *Why:* trivial for `k = 2` (distributive: `μ = ±1` exactly
  on Boolean intervals); for `k ≥ 3` the analogue of Björner/Edelman for the weak order; the linear
  case is the multinomial lattice (`corol:kmultinomial`). *Approach:* compute μ with
  `shuffle_klattice.py`; semidistributivity via inversion sets; crosscuts; read Santocanale, Flath. M.
- **N8. Rank symmetry and Sperner for graded k-fold lattices.** *Statement:* in the graded cases
  of `teo:kgraduado` (all linear; `k = 3` with arities `p, p+m−1, m`), decide rank symmetry,
  unimodality and the Sperner property. *Why:* the binary theory (Parts II, IV) has no k-fold
  counterpart yet; for permutations (all `L_1`) Sperner is Gaetz–Gao (weak order, sl₂, PAMS 2020 —
  check scope), so multinomial lattices are the first target. *Approach:* rank polynomials from
  `prop:kqrec` (κ); widths by max-flow on small cases; try Gaetz–Gao's sl₂ on multiset words. M–L.
- **N9. DONE (Part I, `n9:*`: `n9:recursion`, `n9:SLn`, `n9:StaLn`, `n9:StSt`, `n9:asintStSt`, `n9:umbral`; Lean for the arithmetic of `n9:StaLn`).** Note: `(St_a,L_n)` is not asymptotically free as `a → ∞` with `n` fixed; the threshold is `a²/n → 0`; for two stars the threshold is `b ≈ 2 log_2 a`. *Original statement:* (a) orbits of
  `Aut(St_m)` on `Sh(S,St_m)` number `Σ_{A∈J(V(S))} C(|↑A|+m−1, m)` (multiset `cor:estrella`; by hand
  for `(L_1,St_2)`: 4); (b) for fixed `S`, orbits on `Sh(S,L_n)` are an exact polynomial in `n`
  (`prop:burnside`: `|J(P/⟨γ⟩)|` has degree = #`γ`-orbits on `V(S)`), `~ sh(S,L_n)/|Aut V(S)|`;
  (c) asymptotics for `(St_a,St_b)`. *Why:* this is what `Ω` (not `Ω_p`) sees. *Approach:*
  equivariance of `cor:estrella`'s bijection; degree count; Pólya cycle index for (c). S (a,b), M (c).
- **N10. DONE (Part III §5, `teo:n10integral`, `teo:n10asint`; open: `n → ∞` for fixed `a`).** `e(St_a, L_n)` for fixed `n`, `a → ∞`. *Statement:* `e(St_a,L_n) = (n(a+1))! ∫_{Δ_n}
  φ_n(t)^a dt`, where `t` is the root chain and `φ_n(t)` the volume of compatible leaf chains;
  hence by Laplace `e(St_a,L_n) ~ C_n (n(a+1))! (max φ_n)^a a^{-β_n}` (n = 2: max 1/2, β = 3/2).
  *Why:* complements `teo:gamma` (fixed `S`, `n → ∞`) in the other direction; recovers `a!` (n = 1)
  and must recover `teo:estrellaL2` (n = 2); feeds N2/N5. *Approach:* order-polytope volume
  (`lema:volumen`), leaves independent given the root chain; locate the maximiser of `φ_n`. S–M.
- **N11. Complexity of `e(S,T)`.** *Statement:* counting linear extensions of `V(S)^op × V(T)` is
  #P-complete, or polynomial; at least a polynomial algorithm for `e(L_m,T)`, `m` fixed. *Why:* the
  paper sees no product formulas beyond `(L_m,L_n)`, `(St_2,L_n)`, `(St_a,L_2)`. *Approach:* hardness
  after Brightwell–Winkler / Dittmer–Pak (dimension 2, height 2); `dim ≤ 6` here (trees: ≤ 3);
  algorithm: DP over subtrees of `T` merging `m` interleaved chains (Knuth's hook formula, `m = 1`). L.
- **N12. DONE (Part I, `n12:*`/`sec:n12`: `teo:n12caras`, `prop:n12mobius`, `teo:n12rec`, `cor:n12euler`, `prop:n12lineal`, `prop:n12corolas`; script `shuffle_dendrex.py`, no Lean). f-vector of `Ω[S] ⊗ Ω[T]`.** *Statement:* count non-degenerate dendrices of the tensor
  product (distinct faces of shuffles) by number of vertices, via a recursion like the shuffle one;
  compare with `Δ[m] × Δ[n]` (strict chains of `[m] × [n]`). *Why:* first invariant of the dendroidal
  set beyond its maximal dendrices; it is the colimit over intersections of shuffles
  (`obs:categorico`; HM §5.3, HeM Prop. 4.10). *Approach:* faces = pair-labelled trees after
  inner-edge contraction / outer-face removal; count by computer, guess, prove via `lema:dicotomia`. M.

## Cómo trabajamos / How we work
- Protocol per result: research agent (draft + script + Lean) → independent validator (re-derives,
  re-runs, lists findings) → writer integrates into the part files, ES and EN together →
  diff audit by a validator → `bash scripts/check_all.sh` → commit and push to `main`.
- Claims in the paper are labelled honestly: proved / computed (script, range) / exploratory (not
  in repo). Credit prior work precisely; unread sources are marked as such.
- Lean: light and condensed. Core Lean 4, no Mathlib; prove general theorems, not certificates of
  instances; short proofs; no `sorry`, no extra axioms (`scripts/lean_axiom_audit.sh`);
  `native_decide` only in `example`s (prefer kernel `decide` for cited finite facts).
- Paper proofs are human-readable and self-contained; computation is stated as such, with the
  script and the range; Lean files are cited in the overview's `sec:verificacion`.
