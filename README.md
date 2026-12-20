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

- **Read the extensions:** [`latex/extensiones/extensiones.pdf`](latex/extensiones/extensiones.pdf) (compiled; source [`extensiones.tex`](latex/extensiones/extensiones.tex)). **English translation:** [`extensions_en.pdf`](latex/extensiones/extensions_en.pdf) (source [`extensions_en.tex`](latex/extensiones/extensions_en.tex); the Spanish version is authoritative).
- [`latex/extensiones/extensiones.tex`](latex/extensiones/extensiones.tex): the shuffle set is the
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
