"""Figures of shuffle posets: TikZ Hasse diagrams with the shuffle trees drawn
at the nodes, a dot-style TikZ picture and a level bar chart for the annex
example, a layered SVG and an interactive 3D plotly page.

Trees are nested tuples as in shuffle_count.py (None = bare edge, tuple =
vertex). Orientation of every figure: the thesis' R_1 (copies of T grafted on
the leaves of S, i.e. A = V(S) x V(T) in the down-set encoding) sits at the
BOTTOM and height = n_S n_T - |A| grows upwards; a percolation moves one level
up. Thesis names R_k come from running the thesis' own ShuffleLattice.

    python3 scripts/shuffle_poset_viz.py              # all default figures
    python3 scripts/shuffle_poset_viz.py --S "((None,),)" --T "(None,(None,))" --tikz out.tex
"""
import argparse
import ast
import json
import math
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_count import vertices, nverts, to_thesis_string, _load_thesis_module  # noqa: E402
from shuffle_poset import shuffle_lattice, shuffle_tree  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIGS = os.path.join(REPO, "latex", "extensiones", "figs")
VIZ = os.path.join(REPO, "viz")

EXAMPLE6 = (((None,),), (None, (None,)))                        # README / thesis 4.2
EXAMPLE14 = (((None, None),), ((None,), (None,)))               # thesis Ejemplo 4.6
ANNEX296 = (((None, None, None), (None, None, None)), (((None, None),), ((None, None),)))

VIRIDIS = [(68, 1, 84), (59, 82, 139), (33, 145, 140), (94, 201, 98), (253, 231, 37)]


# ------------------------------------------------------------------ poset ---

class ShufflePoset:
    def __init__(self, S, T):
        self.S, self.T = S, T
        self.downsets, covers = shuffle_lattice(S, T)
        self.n_cells = nverts(S) * nverts(T)
        self.height = [self.n_cells - len(A) for A in self.downsets]
        self.up = defaultdict(list)      # covers in the thesis orientation: fewer pairs = higher
        self.down = defaultdict(list)
        for i, j in covers:              # downsets[j] = downsets[i] + one pair, so j is lower
            self.up[j].append(i)
            self.down[i].append(j)
        self.covers = [(j, i) for i, j in covers]   # (lower, upper)
        self.trees = [shuffle_tree(S, T, A) for A in self.downsets]
        self.names = self._thesis_names()
        self.levels = self._levels()

    def _levels(self):
        levels = [[] for _ in range(self.n_cells + 1)]
        for i, h in enumerate(self.height):
            levels[h].append(i)
        return levels

    def level_sizes(self):
        return [len(l) for l in self.levels]

    def _thesis_names(self):
        try:
            by_tree = thesis_names(self.S, self.T)
            names = [by_tree[t] for t in self.trees]
        except Exception as exc:  # stumps or other input the thesis code rejects
            print(f"warning: thesis numbering unavailable ({exc}); numbering by height", file=sys.stderr)
            order = sorted(range(len(self.downsets)), key=lambda i: (self.height[i], sorted(self.downsets[i])))
            names = [0] * len(order)
            for k, i in enumerate(order):
                names[i] = k + 1
        bottom = self.height.index(0)
        assert names[bottom] == 1, "R_1 must be the shuffle with A = V(S) x V(T)"
        return names


def thesis_names(S, T):
    lattice, utils, operad = _load_thesis_module()
    shl = lattice.ShuffleLattice(utils.string_to_tree_space(to_thesis_string(S, "W"), operad.Operad()),
                                 utils.string_to_tree_space(to_thesis_string(T, "B"), operad.Operad()))

    def paths_by_name(t, colour):
        names, counter = {}, [0]

        def walk(node, path):
            names[f"{counter[0]}{colour}"] = path
            counter[0] += 1
            for i, c in enumerate(node):
                counter[0] += 1
                if c is not None:
                    walk(c, path + (i,))
        walk(t, ())
        return names

    paths = {**paths_by_name(S, "W"), **paths_by_name(T, "B")}

    def parse(ops_string):
        ops = [utils.extract_info(o) for o in ops_string.split("|")]
        by_trunk = {trunk: (op, branches) for op, trunk, branches in ops}
        root = next(trunk for trunk in by_trunk if not any(trunk in br for _, _, br in ops))

        def build(trunk):
            if trunk not in by_trunk:
                return None
            op, branches = by_trunk[trunk]
            return ((op[-1], paths[op]), tuple(build(b) for b in branches))
        return build(root)

    return {parse(ops): int(key[3:-1]) for key, ops in shl.get_dictionary().items()}


# ----------------------------------------------------------------- layout ---

def barycentric_order(poset, sweeps=8):
    """Order of the nodes of each level, minimising crossings heuristically."""
    order = [sorted(level, key=lambda i: sorted(poset.downsets[i])) for level in poset.levels]
    position = {}

    def refresh(level):
        for k, i in enumerate(order[level]):
            position[i] = k

    for level in range(len(order)):
        refresh(level)

    def sort_level(level, neighbours):
        def key(i):
            adjacent = [position[j] for j in neighbours[i]]
            return (sum(adjacent) / len(adjacent) if adjacent else position[i], position[i])
        order[level].sort(key=key)
        refresh(level)

    for _ in range(sweeps):
        for level in range(1, len(order)):
            sort_level(level, poset.down)
        for level in range(len(order) - 2, -1, -1):
            sort_level(level, poset.up)
    return order


def layered_positions(poset, order, slot, level_gap):
    x, y = {}, {}
    for h, level in enumerate(order):
        for k, i in enumerate(level):
            x[i] = (k - (len(level) - 1) / 2) * slot
            y[i] = h * level_gap
    return x, y


def tidy_tree(tree, dx=0.25, dy=0.25):
    """Tidy layout of a shuffle tree: leaves evenly spaced, parent centred.
    Returns vertices [(colour, x, y)], segments [((x1,y1),(x2,y2))] and the
    bounding box; the root is at the bottom."""
    verts, segments = [], []

    def place(node, depth, cursor):
        if node is None:
            return 1, cursor + 0.5, None
        (colour, _), kids = node
        if not kids:
            centre = cursor + 0.5
        else:
            centres, width = [], 0
            for kid in kids:
                w, c, kid_is_vertex = place(kid, depth + 1, cursor + width)
                centres.append((c, kid_is_vertex))
                width += w
            centre = sum(c for c, _ in centres) / len(centres)
            for c, kid_is_vertex in centres:
                top = (depth + 1) * dy if kid_is_vertex else (depth + 0.65) * dy
                segments.append(((centre * dx, depth * dy), (c * dx, top)))
        verts.append((colour, centre * dx, depth * dy))
        return (width if kids else 1), centre, True

    width, root_x, _ = place(tree, 0, 0)
    segments.append(((root_x * dx, 0), (root_x * dx, -0.65 * dy)))
    xs = [x for _, x, _ in verts] + [p[0] for s in segments for p in s]
    ys = [y for _, _, y in verts] + [p[1] for s in segments for p in s]
    bbox = (min(xs), min(ys), max(xs), max(ys))
    return verts, segments, bbox


# ------------------------------------------------------------------ colour ---

def gradient(t, anchors=VIRIDIS):
    t = min(max(t, 0.0), 1.0) * (len(anchors) - 1)
    k = min(int(t), len(anchors) - 2)
    f = t - k
    return tuple(round(a + (b - a) * f) for a, b in zip(anchors[k], anchors[k + 1]))


def level_colours(n_levels):
    return [gradient(h / max(n_levels - 1, 1)) for h in range(n_levels)]


def tikz_colour_defs(n_levels):
    return "".join(f"\\definecolor{{lvl{h}}}{{RGB}}{{{r},{g},{b}}}\n"
                   for h, (r, g, b) in enumerate(level_colours(n_levels)))


# ------------------------------------------------------------------- TikZ ---

ORIENTATION_NOTE = ("% Orientation: R_1 (copies of T on the leaves of S) at the bottom, height\n"
                    "% = number of percolations from R_1 grows upwards. Generated by\n"
                    "% scripts/shuffle_poset_viz.py; do not edit by hand.\n")


def fmt(v):
    return f"{v:.2f}".rstrip("0").rstrip(".") if abs(v) >= 0.005 else "0"


def tikz_hasse_with_trees(poset, vertex_radius="1.5pt"):
    layouts = [tidy_tree(t) for t in poset.trees]
    widths = [b[2] - b[0] for _, _, b in layouts]
    heights = [b[3] - b[1] for _, _, b in layouts]
    pad = 0.08
    label_width = 0.5
    slot = max(widths) + 2 * pad + label_width + 0.35
    level_gap = max(heights) + 2 * pad + 0.7
    order = barycentric_order(poset)
    x, y = layered_positions(poset, order, slot, level_gap)

    out = [ORIENTATION_NOTE, "\\begin{tikzpicture}[line width=0.4pt]\n"]
    for i, (verts, segments, bbox) in enumerate(layouts):
        w, h = bbox[2] - bbox[0] + 2 * pad, bbox[3] - bbox[1] + 2 * pad
        out.append(f"\\node[inner sep=0,minimum width={fmt(w)}cm,minimum height={fmt(h)}cm] "
                   f"(n{i}) at ({fmt(x[i])},{fmt(y[i])}) {{}};\n")
    for lower, upper in sorted(poset.covers):
        out.append(f"\\draw[black!45] (n{lower}.north) -- (n{upper}.south);\n")
    for i, (verts, segments, bbox) in enumerate(layouts):
        cx, cy = (bbox[0] + bbox[2]) / 2, (bbox[1] + bbox[3]) / 2
        ox, oy = x[i] - cx, y[i] - cy
        for (x1, y1), (x2, y2) in segments:
            out.append(f"\\draw ({fmt(x1 + ox)},{fmt(y1 + oy)}) -- ({fmt(x2 + ox)},{fmt(y2 + oy)});\n")
        for colour, vx, vy in verts:
            style = "fill=white" if colour == "W" else "fill=black"
            out.append(f"\\draw[{style}] ({fmt(vx + ox)},{fmt(vy + oy)}) circle ({vertex_radius});\n")
        out.append(f"\\node[font=\\tiny,anchor=west,inner sep=1pt] at ({fmt(x[i] + (bbox[2] - bbox[0]) / 2 + pad)},"
                   f"{fmt(y[i] - (bbox[3] - bbox[1]) / 2)}) {{$R_{{{poset.names[i]}}}$}};\n")
    out.append("\\end{tikzpicture}\n")
    return "".join(out)


def tikz_hasse_dots(poset, slot=0.3, level_gap=0.85, radius="1.1pt"):
    order = barycentric_order(poset)
    x, y = layered_positions(poset, order, slot, level_gap)
    out = [ORIENTATION_NOTE, tikz_colour_defs(len(poset.levels)),
           "\\begin{tikzpicture}[line width=0.2pt]\n"]
    for lower, upper in sorted(poset.covers):
        out.append(f"\\draw[black!25] ({fmt(x[lower])},{fmt(y[lower])}) -- ({fmt(x[upper])},{fmt(y[upper])});\n")
    for i in range(len(poset.downsets)):
        out.append(f"\\fill[lvl{poset.height[i]}] ({fmt(x[i])},{fmt(y[i])}) circle ({radius});\n")
    out.append("\\end{tikzpicture}\n")
    return "".join(out)


def tikz_level_bars(poset, bar_width=0.7, unit="0.7cm"):
    sizes = poset.level_sizes()
    top = max(sizes)
    y_unit = 4.0 / top
    out = [ORIENTATION_NOTE, tikz_colour_defs(len(sizes)),
           f"\\begin{{tikzpicture}}[x={unit},y={fmt(y_unit)}cm,line width=0.4pt]\n"]
    for h, size in enumerate(sizes):
        out.append(f"\\fill[lvl{h}] ({fmt(h - bar_width / 2)},0) rectangle ({fmt(h + bar_width / 2)},{size});\n")
        out.append(f"\\node[font=\\tiny,above] at ({h},{size}) {{{size}}};\n")
        out.append(f"\\node[font=\\tiny,below] at ({h},0) {{{h}}};\n")
    n = len(sizes)
    out.append(f"\\draw[->] (-0.6,0) -- ({fmt(n - 0.2)},0) node[right,font=\\small] {{altura}};\n")
    out.append(f"\\draw[->] (-0.6,0) -- (-0.6,{fmt(top * 1.12)}) node[above,font=\\small] {{shuffles}};\n")
    out.append("\\end{tikzpicture}\n")
    return "".join(out)


# -------------------------------------------------------------------- SVG ---

def svg_layered(poset, title, width=900, margin=60, level_gap=55):
    order = barycentric_order(poset)
    x, y = layered_positions(poset, order, 1.0, 1.0)
    n_levels = len(poset.levels)
    max_width = max(len(l) for l in poset.levels)
    height = margin + 40 + (n_levels - 1) * level_gap + margin
    scale_x = (width - 2 * margin) / max(max_width - 1, 1)

    def px(i):
        return width / 2 + x[i] * scale_x

    def py(i):
        return height - margin - y[i] * level_gap

    colours = level_colours(n_levels)
    sizes = poset.level_sizes()
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" font-family="Helvetica,Arial,sans-serif">\n',
           f'<rect width="{width}" height="{height}" fill="white"/>\n',
           f'<text x="{margin / 2}" y="28" font-size="16" font-weight="bold" fill="#222">{title}</text>\n',
           f'<text x="{margin / 2}" y="48" font-size="12" fill="#555">{len(poset.downsets)} shuffles, '
           f'{len(poset.covers)} cover relations, height = percolations from R1 (bottom); '
           f'level sizes: {", ".join(map(str, sizes))}</text>\n']
    for lower, upper in poset.covers:
        out.append(f'<line x1="{px(lower):.1f}" y1="{py(lower):.1f}" x2="{px(upper):.1f}" y2="{py(upper):.1f}" '
                   f'stroke="#888" stroke-opacity="0.3" stroke-width="0.7"/>\n')
    for i in range(len(poset.downsets)):
        r, g, b = colours[poset.height[i]]
        out.append(f'<circle cx="{px(i):.1f}" cy="{py(i):.1f}" r="3.5" fill="rgb({r},{g},{b})" '
                   f'stroke="white" stroke-width="0.8"><title>R{poset.names[i]} (height {poset.height[i]})</title></circle>\n')
    for h in range(n_levels):
        yy = height - margin - h * level_gap
        out.append(f'<text x="{margin / 2}" y="{yy + 4:.1f}" font-size="10" fill="#777">{h}</text>\n')
    out.append("</svg>\n")
    return "".join(out)


# ------------------------------------------------------------------- HTML ---

def disc_layout(poset, order, radius_unit=0.45):
    coords = {}
    for h, level in enumerate(order):
        m = len(level)
        radius = radius_unit * math.sqrt(m) if m > 1 else 0.0
        for k, i in enumerate(level):
            angle = 2 * math.pi * k / m
            coords[i] = (round(radius * math.cos(angle), 3), round(radius * math.sin(angle), 3), h)
    return coords


def principal_axes(vectors, k=2, iterations=200):
    """Top k principal directions of the (centred) vectors, orthogonal to the
    all-ones direction, by power iteration with deflation; pure Python."""
    n = len(vectors[0])
    mean = [sum(v[i] for v in vectors) / len(vectors) for i in range(n)]
    centred = [[v[i] - mean[i] for i in range(n)] for v in vectors]
    cov = [[sum(v[i] * v[j] for v in centred) for j in range(n)] for i in range(n)]
    basis = [[1 / math.sqrt(n)] * n]

    def orthogonalise(v):
        for b in basis:
            d = sum(x * y for x, y in zip(v, b))
            v = [x - d * y for x, y in zip(v, b)]
        norm = math.sqrt(sum(x * x for x in v)) or 1.0
        return [x / norm for x in v]

    axes = []
    for _ in range(k):
        v = orthogonalise([math.sin(i + 1 + len(axes)) for i in range(n)])
        for _ in range(iterations):
            v = orthogonalise([sum(cov[i][j] * v[j] for j in range(n)) for i in range(n)])
        basis.append(v)
        axes.append(v)
    return centred, axes


def lattice_layout(poset, vectors, scale):
    """x, y = projection of the lattice coordinates on their two principal
    directions orthogonal to the height; z = height. Nodes that share
    coordinates are spread on a tiny circle so that all remain visible."""
    centred, axes = principal_axes(vectors)
    spread = max(math.sqrt(sum(x * x for x in v)) for v in centred) or 1.0
    coords = {}
    for i, v in enumerate(centred):
        x, y = (scale * sum(a * b for a, b in zip(v, ax)) / spread for ax in axes)
        coords[i] = [x, y, poset.height[i]]
    groups = defaultdict(list)
    for i, c in coords.items():
        groups[(round(c[0], 4), round(c[1], 4), c[2])].append(i)
    for members in groups.values():
        if len(members) > 1:
            for k, i in enumerate(members):
                angle = 2 * math.pi * k / len(members)
                coords[i][0] += 0.08 * math.cos(angle)
                coords[i][1] += 0.08 * math.sin(angle)
    return {i: (round(c[0], 3), round(c[1], 3), c[2]) for i, c in coords.items()}


def cube_layout(poset, scale=3.0):
    """Each shuffle as its 0/1 vector in {0,1}^{V(S) x V(T)} (the pairs that
    have percolated), projected from the hypercube: the lattice is a
    sublattice of the Boolean lattice and this is its PCA shadow."""
    cells = [(v, w) for v in vertices(poset.S) for w in vertices(poset.T)]
    vectors = [[0.0 if c in A else 1.0 for c in cells] for A in poset.downsets]
    return lattice_layout(poset, vectors, scale)


def columns_layout(poset, scale=3.0):
    """Each shuffle as its vector of column heights: for every vertex v of S,
    how many vertices of T have percolated below v. These are the natural
    lattice coordinates (the height is their sum)."""
    VS, VT = list(vertices(poset.S)), list(vertices(poset.T))
    vectors = [[float(sum((v, w) not in A for w in VT)) for v in VS] for A in poset.downsets]
    return lattice_layout(poset, vectors, scale)


def columns3d_layout(poset, scale=1.0):
    """For a white tree with exactly three vertices the column heights are
    used directly as (x, y, z): the lattice drawn inside the integer box
    [0, n_T]^3, with coinciding shuffles spread on a small circle."""
    VS, VT = list(vertices(poset.S)), list(vertices(poset.T))
    if len(VS) != 3:
        raise SystemExit("--layout columns3d needs a white tree with exactly 3 vertices")
    coords = {i: [float(sum((v, w) not in A for w in VT)) * scale for v in VS]
              for i, A in enumerate(poset.downsets)}
    groups = defaultdict(list)
    for i, c in coords.items():
        groups[tuple(c)].append(i)
    for members in groups.values():
        for k, i in enumerate(members):
            if len(members) > 1:
                angle = 2 * math.pi * k / len(members)
                coords[i][0] += 0.12 * math.cos(angle)
                coords[i][1] += 0.12 * math.sin(angle)
    return {i: tuple(round(x, 3) for x in c) for i, c in coords.items()}


LAYOUTS = {"disc": None, "cube": cube_layout, "columns": columns_layout, "columns3d": columns3d_layout}


PLOTLY_CDN = '<script src="https://cdn.plot.ly/plotly-2.35.2.min.js" charset="utf-8"></script>'
PLOTLY_LOCAL = os.path.join(REPO, "viz", "plotly-2.35.2.min.js")


def plotly_script_tag(offline):
    if not offline:
        return PLOTLY_CDN
    with open(PLOTLY_LOCAL) as f:
        return "<script>" + f.read() + "</script>"


def html_3d(poset, title, offline=False, layout="disc"):
    if layout == "disc":
        coords = disc_layout(poset, barycentric_order(poset))
    else:
        coords = LAYOUTS[layout](poset)
    nodes = [{"id": poset.names[i], "x": coords[i][0], "y": coords[i][1], "z": coords[i][2], "h": poset.height[i],
              "down": sorted(poset.names[j] for j in poset.down[i]),
              "up": sorted(poset.names[j] for j in poset.up[i])}
             for i in sorted(range(len(poset.downsets)), key=lambda i: poset.names[i])]
    edges = [[poset.names[a], poset.names[b]] for a, b in poset.covers]
    sizes = poset.level_sizes()
    return f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>{title}</title>
{plotly_script_tag(offline)}
<style>
html,body{{margin:0;height:100%;background:#111;color:#ddd;font-family:Helvetica,Arial,sans-serif}}
#info{{position:absolute;left:12px;top:10px;z-index:2;font-size:13px;max-width:420px;background:rgba(17,17,17,.8);padding:6px 10px;border-radius:6px}}
#plot{{position:absolute;inset:0}}
code{{font-size:11px;color:#9cf}}
</style></head><body>
<div id="info"><b>{title}</b><br>{len(nodes)} shuffles, {len(edges)} cover relations, height = percolations from R<sub>1</sub> (bottom).<br>
Level sizes: {", ".join(map(str, sizes))}.<br>Hover a node for its name; click to highlight its cover relations.<div id="sel"></div></div>
<div id="plot"></div>
<script>
const nodes={json.dumps(nodes, separators=(",", ":"))};
const edges={json.dumps(edges, separators=(",", ":"))}, LEVELS={len(sizes)};
const byId={{}}; nodes.forEach(n=>byId[n.id]=n);
const ex=[],ey=[],ez=[];
edges.forEach(([a,b])=>{{const p=byId[a],q=byId[b];ex.push(p.x,q.x,null);ey.push(p.y,q.y,null);ez.push(p.z,q.z,null);}});
const fmtList=l=>l.length?l.map(k=>'R'+k).join(', '):'none';
const edgeTrace={{type:'scatter3d',mode:'lines',x:ex,y:ey,z:ez,line:{{color:'rgba(160,160,180,0.25)',width:1}},hoverinfo:'skip',name:'covers'}};
const nodeTrace={{type:'scatter3d',mode:'markers+text',x:nodes.map(n=>n.x),y:nodes.map(n=>n.y),z:nodes.map(n=>n.z),
 text:nodes.map(n=>'R'+n.id),textposition:'top center',textfont:{{size:9,color:'#ccc'}},
 marker:{{size:4,color:nodes.map(n=>n.h),colorscale:'Viridis',cmin:0,cmax:LEVELS-1,colorbar:{{title:'height',thickness:12,len:.5}}}},
 customdata:nodes.map(n=>[n.id,fmtList(n.down),fmtList(n.up),n.h]),
 hovertemplate:'<b>R<sub>%{{customdata[0]}}</sub></b>, height %{{customdata[3]}}<br>covers: %{{customdata[1]}}<br>covered by: %{{customdata[2]}}<extra></extra>',name:'shuffles'}};
const layout={{paper_bgcolor:'#111',showlegend:false,margin:{{l:0,r:0,t:0,b:0}},
 scene:{{xaxis:{{visible:false}},yaxis:{{visible:false}},zaxis:{{title:'{"column 3" if layout == "columns3d" else "height"}',color:'#aaa',gridcolor:'#333'}},bgcolor:'#111',aspectmode:'{"cube" if layout == "columns3d" else "manual"}',aspectratio:{{x:1,y:1,z:1.6}},camera:{{eye:{{x:1.6,y:1.6,z:0.6}}}}}}}};
const plot=document.getElementById('plot');
Plotly.newPlot(plot,[edgeTrace,nodeTrace],layout,{{responsive:true}});
// Highlighting rebuilds the figure with Plotly.react instead of restyling a
// WebGL line trace in place, which crashes some browsers.
function highlight(n){{
 const x=[],y=[],z=[];
 [...n.down.map(d=>[byId[d],n]),...n.up.map(u=>[n,byId[u]])].forEach(([p,q])=>{{x.push(p.x,q.x,null);y.push(p.y,q.y,null);z.push(p.z,q.z,null);}});
 const hi={{type:'scatter3d',mode:'lines',x,y,z,line:{{color:'#ffdd33',width:6}},hoverinfo:'skip',name:'selected'}};
 const sel={{type:'scatter3d',mode:'markers',x:[n.x],y:[n.y],z:[n.z],marker:{{size:9,color:'#ffdd33',line:{{color:'#fff',width:1}}}},hoverinfo:'skip',name:'selected node'}};
 Plotly.react(plot,[edgeTrace,nodeTrace,hi,sel],plot.layout,{{responsive:true}});
 document.getElementById('sel').innerHTML='<hr><b>R<sub>'+n.id+'</sub></b>, height '+n.h+'<br>covers: '+fmtList(n.down)+'<br>covered by: '+fmtList(n.up);
}}
plot.on('plotly_click',ev=>{{
 try{{
  const pt=ev.points.find(p=>p.curveNumber===1); if(!pt) return;
  highlight(nodes[pt.pointNumber]);
 }}catch(err){{console.error('highlight failed',err);}}
}});
</script></body></html>
"""


# ------------------------------------------------------------------- main ---

def write(path, text):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    shown = os.path.relpath(path, REPO) if os.path.abspath(path).startswith(REPO + os.sep) else path
    print(f"wrote {shown} ({os.path.getsize(path)} bytes)")


def tree_argument(text):
    tree = ast.literal_eval(text)
    if not (tree is None or isinstance(tree, tuple)):
        raise argparse.ArgumentTypeError("a tree is None or a tuple of trees")
    return tree


def default_figures():
    poset6 = ShufflePoset(*EXAMPLE6)
    write(os.path.join(FIGS, "hasse_ejemplo6.tex"), tikz_hasse_with_trees(poset6))
    poset14 = ShufflePoset(*EXAMPLE14)
    write(os.path.join(FIGS, "hasse_ejemplo14.tex"), tikz_hasse_with_trees(poset14))
    poset296 = ShufflePoset(*ANNEX296)
    print(f"annex example: {len(poset296.downsets)} shuffles, {len(poset296.covers)} covers, "
          f"levels {poset296.level_sizes()}")
    write(os.path.join(FIGS, "poset_anexo296.tex"), tikz_hasse_dots(poset296))
    write(os.path.join(FIGS, "niveles_anexo296.tex"), tikz_level_bars(poset296))
    write(os.path.join(VIZ, "shuffle_poset_2d.svg"),
          svg_layered(poset296, "Poset of the 296 shuffles of the annex example"))
    title296 = "Shuffle poset of the annex example (296 shuffles)"
    write(os.path.join(VIZ, "shuffle_poset_3d.html"), html_3d(poset296, title296))
    for layout in ("cube", "columns", "columns3d"):
        write(os.path.join(VIZ, f"shuffle_poset_3d_{layout}.html"), html_3d(poset296, title296, layout=layout))
    # offline copy at the repo root, usable without network access
    write(os.path.join(REPO, "shuffle_poset_3d.html"), html_3d(poset296, title296, offline=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--S", type=tree_argument, help='white tree, e.g. "((None,),)"')
    parser.add_argument("--T", type=tree_argument, help='black tree, e.g. "(None,(None,))"')
    parser.add_argument("--tikz", metavar="FILE", help="TikZ Hasse diagram of the shuffles of S and T")
    parser.add_argument("--style", choices=["auto", "trees", "dots"], default="auto",
                        help="TikZ nodes as shuffle trees or as coloured dots (auto: trees up to 40 shuffles)")
    parser.add_argument("--bars", metavar="FILE", help="TikZ bar chart of the level sizes")
    parser.add_argument("--svg", metavar="FILE", help="layered 2D SVG")
    parser.add_argument("--html", metavar="FILE", help="interactive 3D plotly page")
    parser.add_argument("--layout", choices=sorted(LAYOUTS), default="disc",
                        help="3D layout: disc (levels on circles), cube (PCA of the 0/1 vectors), "
                             "columns (PCA of the column heights per vertex of S)")
    parser.add_argument("--offline", action="store_true",
                        help="embed viz/plotly-2.35.2.min.js in the page instead of loading it from the CDN")
    args = parser.parse_args()

    if args.S is None and args.T is None:
        default_figures()
        return
    if args.S is None or args.T is None:
        parser.error("give both --S and --T")
    poset = ShufflePoset(args.S, args.T)
    print(f"{len(poset.downsets)} shuffles, {len(poset.covers)} covers, levels {poset.level_sizes()}")
    title = f"Shuffle poset of S = {args.S} and T = {args.T}"
    if args.tikz:
        style = args.style if args.style != "auto" else ("trees" if len(poset.downsets) <= 40 else "dots")
        write(args.tikz, tikz_hasse_with_trees(poset) if style == "trees" else tikz_hasse_dots(poset))
    if args.bars:
        write(args.bars, tikz_level_bars(poset))
    if args.svg:
        write(args.svg, svg_layered(poset, title))
    if args.html:
        write(args.html, html_3d(poset, title, args.offline, args.layout))
    if not (args.tikz or args.bars or args.svg or args.html):
        parser.error("choose at least one output: --tikz, --bars, --svg, --html")


if __name__ == "__main__":
    main()
