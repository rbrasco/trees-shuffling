# Resume point (2026-12-20)

Done and pushed (main, up to 69f0b5a): all review findings fixed; Lean files for
semantics, binary constant, bounds, coarse disproof, rank symmetry, maximal chains,
associativity, growth; paper integrated and validated (8588e79); check_all passes.

Round 2 status: item 1 and the Chains2/Burnside/HeM parts of 2 are integrated
into extensiones.tex (growth theorems, ShuffleGrowth/ShuffleChains2/ShuffleBurnside
in §Verificación, HeM pinpoints); pending: validator audit of that diff, Sperner.

Round 2 (original plan):
1. [done] Validate `latex/extensiones/borradores/growth.tex` + `lean/ShuffleGrowth.lean`
   (gamma(S) = n_S^{n_S}, e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S}). Key check: the Lean
   word model `e cs m n` is now linked to e(S, L_n) (`linExtCount_L_word`). Then integrate into
   the maximal-chains subsection (conj:cadenas becomes theorems; obs:correlacion new).
2. Unfinished, unreviewed, uncommitted work in `wip/` (git-ignored):
   - `ShuffleSperner.lean`: preg:sperner (wider counterexample search + families).
   - [done, in lean/] `ShuffleChains2.lean`: Lean for e(S,T)=e(T,S), hook formula, lower bounds, walk model.
   - [done, in lean/] `ShuffleBurnside.lean`: Burnside formalisation (prop:burnside).
   - [done, applied] `hem_citations.md`: attempt to verify Heuts-Moerdijk section 4.4 pinpoints.
   Restart each agent from its file (re-check before trusting), move to lean/ only
   once it compiles and `scripts/lean_axiom_audit.sh` is clean.
3. Protocol: research agent -> validator -> writer integrates -> validator audits diff
   -> `bash scripts/check_all.sh` -> push.
