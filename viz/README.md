# Shuffle poset figures

Pictures of the poset of shuffles of two trees, generated from the down-set
description of `scripts/shuffle_poset.py` (`shuffle_lattice`, `shuffle_tree`)
with the thesis' own numbering `R_1, R_2, ...` obtained by running
`tree_shuffle.lattice.ShuffleLattice` and matching its trees.

Orientation of every figure: `R_1` (copies of `T` grafted on the leaves of `S`;
all white vertices below all black ones) is at the bottom, and the height of a
shuffle is its number of percolations from `R_1`, i.e. `n_S n_T - |A|` for the
down-set `A` of `shuffle_poset.py`. A percolation moves one level up and the
maximal shuffle `R_N` (copies of `S` on the leaves of `T`) is at the top.

## Files

- `shuffle_poset_2d.svg`: layered drawing of the 296 shuffles of the annex
  example `S = ((None,None,None),(None,None,None))`,
  `T = (((None,None),),((None,None),))`; dots coloured by height (viridis),
  929 cover relations in light grey, one row per level, nodes ordered by a
  barycentric heuristic. Hovering a dot shows `R_k` and its height.
- `shuffle_poset_3d.html`: the same poset as an interactive 3D plotly page
  (plotly is loaded from `https://cdn.plot.ly/plotly-2.35.2.min.js`, so it
  needs network access). Each level is spread on a circle of radius
  proportional to the square root of its size, z = height. Hover shows the
  name `R_k`, the height and the names of the shuffles it covers and is
  covered by; clicking a node highlights its cover relations.
- `../latex/extensiones/figs/hasse_ejemplo6.tex`: TikZ Hasse diagram, with the
  shuffle trees drawn at the nodes, of the 6 shuffles of `S = ((None,),)` and
  `T = (None,(None,))` (the README example, first example of thesis §4.2).
- `../latex/extensiones/figs/hasse_ejemplo14.tex`: the same for the 14 shuffles
  of thesis Ejemplo 4.6, `S = ((None,None),)` and `T = ((None,),(None,))`.
- `../latex/extensiones/figs/poset_anexo296.tex`: dot-style TikZ picture of the
  296-element poset (no labels).
- `../latex/extensiones/figs/niveles_anexo296.tex`: TikZ bar chart of its level
  sizes `1, 2, 5, 11, 18, 28, 37, 43, 42, 37, 29, 21, 12, 7, 2, 1`.

The TikZ files are `tikzpicture` environments to be `\input` from a document
that loads `tikz` with the libraries `calc` and `positioning`.

## Regenerating

```
python3 scripts/shuffle_poset_viz.py
```

rewrites all of the above. Arbitrary trees in the tuple notation of
`scripts/shuffle_count.py` (`None` is a bare edge, a tuple is a vertex whose
entries are its inputs) can be drawn with

```
python3 scripts/shuffle_poset_viz.py --S "((None,),)" --T "(None,(None,))" --tikz out.tex
python3 scripts/shuffle_poset_viz.py --S "((None,),)" --T "(None,(None,))" --svg out.svg --html out.html --bars bars.tex
```

`--style trees|dots` chooses between Hasse diagrams with the trees drawn at the
nodes (default up to 40 shuffles) and coloured dots. Pure standard library,
Python 3.9.

`shuffle_poset_3d.html` at the repository root is the same page with the
plotly library embedded (`--offline`, from `viz/plotly-2.35.2.min.js`), so it
opens without network access. Clicking a node rebuilds the figure with
`Plotly.react`; the earlier version restyled a WebGL trace in place and
crashed some browsers.

## Layouts of the 3D page (`--layout`)

- `disc` (default, `shuffle_poset_3d.html`): each level on a circle whose
  radius grows with the level size, nodes in barycentric order. The hollow
  shell it produces is an artefact of this layout, not of the poset.
- `cube` (`shuffle_poset_3d_cube.html`): each shuffle as its 0/1 vector in
  {0,1}^(V(S) x V(T)), i.e. the lattice as a sublattice of the Boolean
  lattice, projected on its two principal directions orthogonal to the
  height; z = height.
- `columns` (`shuffle_poset_3d_columns.html`): same projection applied to the
  vector of column heights (for each vertex v of S, how many vertices of T
  have percolated below v); z = height.
- `columns3d` (`shuffle_poset_3d_columns3d.html`, only when S has three
  vertices, as in the annex example): the three column heights are the
  coordinates, so the lattice is drawn inside the integer box [0, n_T]^3.
  The 296 shuffles occupy 91 lattice points (up to 9 shuffles share a
  point, because an ideal of V(T) is not determined by its size); the
  shared ones are spread on a small circle. Colour is still the height.
