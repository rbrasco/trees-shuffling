# The tensorial product of Dendroidal sets
Mathematic's final study done in Universitat de Barcelona.
Algorithms to shuffle two trees inspired by [Shuffle of trees](https://arxiv.org/abs/1705.03638).

The final study document can be found [here](https://github.com/rbrasco/trees-shuffling/blob/main/latex/conjuntos_dendroidales/producto_tensorial_conjuntos_dendroidales_roger_brasco.pdf)

The module is found on the `./tree_shuffle` directory. To use the module
```
PYTHONPATH=$PYTHONPATH:/path/to/trees-shuffling/tree_shuffle
export PYTHONPATH
```

## Extensions (2026)

Work on top of the submitted thesis, tracked in [`notes/roadmap.md`](notes/roadmap.md):

- **Read the extensions:** overview [`extensiones_0_resumen.pdf`](latex/extensiones/extensiones_0_resumen.pdf) (introduction, notation, summary of the parts, verification, future work) and parts [I](latex/extensiones/extensiones_I_reticulo.pdf) (lattice and counting), [II](latex/extensiones/extensiones_II_rangos.pdf) (rank symmetry), [III](latex/extensiones/extensiones_III_cadenas.pdf) (maximal chains and correlation), [IV](latex/extensiones/extensiones_IV_sperner.pdf) (Sperner property), [V](latex/extensiones/extensiones_V_asociatividad.pdf) (several trees and associativity); sources are the `.tex` files of the same names, built with [`scripts/build_papers.sh`](scripts/build_papers.sh). **English translation:** [overview](latex/extensiones/extensions_0_overview_en.pdf), parts [I](latex/extensiones/extensions_I_lattice_en.pdf), [II](latex/extensiones/extensions_II_ranks_en.pdf), [III](latex/extensiones/extensions_III_chains_en.pdf), [IV](latex/extensiones/extensions_IV_sperner_en.pdf), [V](latex/extensiones/extensions_V_associativity_en.pdf) (the Spanish version is authoritative).
- [`latex/extensiones/`](latex/extensiones/) (overview and parts I–V): the shuffle set is the
  distributive lattice of order ideals of `V(S)^op x V(T)`; closed-form bounds for `sh(S,T)`
  that improve Hoffbeck–Moerdijk; new families (tree vs star, two stars, complete binary trees);
  shuffles up to isomorphism; `k`-fold shuffles and the non-associativity of the tensor product.
- [`notes/shuffle_count.md`](notes/shuffle_count.md): the counting results in short form.
- [`scripts/`](scripts/): `shuffle_count.py` (memoised count, bounds), `shuffle_poset.py`
  (shuffles as down-sets, Hasse diagram, Burnside), `nfold_shuffles.py`, `shuffle_families.py`,
  `shuffle_rank.py` (rank polynomial, maximal chains, Sperner check), `shuffle_series.py`
  (the shuffle-series calculus of Ahmad–Dolores-Cuenca–Shabbir, cross-checked), `shuffle_poset_viz.py`
  (TikZ/SVG/3D drawings of the lattice, outputs in `latex/extensiones/figs/` and `viz/`);
  `check_all.sh` runs everything, including the Lean files.
- [`lean/`](lean/): Lean 4 proofs (no Mathlib) of symmetry, the binomial formula for linear trees,
  the two-star formula, the exponential bounds, leaf-independence of the binary count, and the
  `k`-fold recursion restricted to two trees.
