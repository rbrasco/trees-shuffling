# Resume point (2026-12-20)

Done and pushed (main, up to 69f0b5a): all review findings fixed; Lean files for
semantics, binary constant, bounds, coarse disproof, rank symmetry, maximal chains,
associativity, growth; paper integrated and validated (8588e79); check_all passes.

Round 2 (stopped mid-way, to resume):
1. Validate `latex/extensiones/borradores/growth.tex` + `lean/ShuffleGrowth.lean`
   (gamma(S) = n_S^{n_S}, e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S}). Key check: the Lean
   word model `e cs m n` is only linked to e(S, L_n) by examples. Then integrate into
   the maximal-chains subsection (conj:cadenas becomes theorems; obs:correlacion new).
2. Unfinished, unreviewed, uncommitted work in `wip/` (git-ignored):
   - `ShuffleSperner.lean`: preg:sperner (wider counterexample search + families).
   - `ShuffleChains2.lean`: Lean for e(S,T)=e(T,S), hook formula, lower bounds, walk model.
   - `ShuffleBurnside.lean`: Burnside formalisation (prop:burnside).
   - `hem_citations.md`: attempt to verify Heuts-Moerdijk section 4.4 pinpoints.
   Restart each agent from its file (re-check before trusting), move to lean/ only
   once it compiles and `scripts/lean_axiom_audit.sh` is clean.
3. Protocol: research agent -> validator -> writer integrates -> validator audits diff
   -> `bash scripts/check_all.sh` -> push.
