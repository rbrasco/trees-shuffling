"""Write latex/extensiones/figs/noasoc_L1L1C2.tex (fig:noasoc; trees checked by scripts/figs/figure_data.py)."""
trees = ["a(b(c(|,|)))", "a(c(b(|),b(|)))", "b(a(c(|,|)))", "b(c(a(|),a(|)))",
         "c(a(b(|)),a(b(|)))", "c(b(a(|)),b(a(|)))", "c(a(b(|)),b(a(|)))", "c(b(a(|)),a(b(|)))"]


def parse(s, i=0):
    if s[i] == '|':
        return None, i + 1
    lab = s[i]; i += 2; kids = []
    while True:
        k, i = parse(s, i); kids.append(k)
        if s[i] == ',':
            i += 1; continue
        return (lab, kids), i + 1


dy, dx, gap = 0.5, 0.5, 1.4
out = [r"""% fig:noasoc. The 8 triple shuffles of (L_1, L_1, C_2) (ex:noasoc): a, b, c
% are the vertices of S = L_1, T = L_1, U = C_2. The first six are consistent
% in (S,T) and are the maximal trees of (S (x) T) (x) U; the last two (c at the
% root, a and b in different orders on the two branches, dashed box) are not.
% All eight are maximal trees of S (x) (T (x) U). Checked with
% scripts/nfold_shuffles.py via scripts/figs/figure_data.py; written by scripts/figs/noasoc_tikz.py.
\begin{tikzpicture}[line width=0.4pt,
  vx/.style={circle,draw,fill=white,inner sep=0.6pt,minimum size=11pt,font=\scriptsize}]"""]
nodes = []


def draw(t, x, y, parent):
    if t is None:
        out.append(r"\draw (%g,%g)--(%g,%g);" % (parent[0], parent[1], x, y - 0.15))
        return
    lab, kids = t
    if parent:
        out.append(r"\draw (%g,%g)--(%g,%g);" % (parent[0], parent[1], x, y))
    nodes.append((x, y, lab))
    for j, k in enumerate(kids):
        draw(k, x + (j - (len(kids) - 1) / 2) * dx, y + dy, (x, y))


xs = [i * gap + (0.5 if i >= 6 else 0) for i in range(8)]
for x, s in zip(xs, trees):
    nodes.clear()
    out.append(r"\draw (%g,-0.4)--(%g,0);" % (x, x))
    draw(parse(s)[0], x, 0, None)
    out += [r"\node[vx] at (%g,%g) {$%s$};" % n for n in nodes]
out.append(r"\draw[decorate,decoration={brace,amplitude=4pt}] (%g,2.05)--(%g,2.05) node[midway,above=4pt,font=\scriptsize] {$(\Omega[S]\otimes\Omega[T])\otimes\Omega[U]$: $6$};" % (xs[0] - 0.45, xs[5] + 0.45))
out.append(r"\draw[decorate,decoration={brace,amplitude=4pt,mirror}] (%g,-0.6)--(%g,-0.6) node[midway,below=4pt,font=\scriptsize] {$\Omega[S]\otimes(\Omega[T]\otimes\Omega[U])$: $8$};" % (xs[0] - 0.45, xs[7] + 0.45))
out.append(r"\draw[black!50,dashed,rounded corners=3pt] (%g,-0.45) rectangle (%g,1.9);" % (xs[6] - 0.6, xs[7] + 0.6))
out.append(r"\end{tikzpicture}")
open("latex/extensiones/figs/noasoc_L1L1C2.tex", "w").write("\n".join(out) + "\n")
