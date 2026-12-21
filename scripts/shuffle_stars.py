"""Linear trees and stars: the Sperner property of J(V(S)^op x V(T)) when each of S, T
is linear or a star (conj:estrellas, sec:estrellas, teo:L2estrella, obs:estrellasnuevas in
latex/extensiones/extensiones_IV_sperner.tex).

Stdlib only (plus a C compiler: the C program C_SOURCE below is written, compiled with
cc -O2 and run, as in shuffle_sperner2.py).  Trees and the generic lattice come from
shuffle_sperner.py.  St_a has a+1 vertices, L_m has m vertices.

Coordinates (lema:coordestrellas):
  (L_m, St_a):  J  ~  {(r, x_1..x_a) : 0 <= x_j <= r <= m},  rank r + |x|;
  (St_a, St_b): J  ~  {(R, X_1..X_b) : R, X_j in D_a = B_a + top, X_j <= R},
                rank |R| + sum |X_j| (the top has rank a+1).
Default run (< 2 min, exit code 1 on any failure):
  1. the coordinate models are the shuffle lattices: explicit isomorphism with the
     generic lattice of shuffle_sperner.py (bijection and cover relations) for small
     pairs, and rank polynomials = q-recursion F(S,T) for all pairs with at most 10^6
     elements in the ranges below;
  2. the proof of teo:L2estrella, run: for 2 <= a <= 8 the order-matchings of the proof
     (lema:trinomial with the singleton SCD of lema:scdsingular) are built explicitly and
     checked to be injective maps along covers, so (L_2, St_a) is Sperner with width the
     central trinomial coefficient; for a <= 6 the map of lema:trinomial exists exactly
     for 2 <= i <= a;
  3. Sperner by order-matchings toward the first largest level (C program, Hopcroft-Karp):
     every (L_m, St_a) with 2 <= m, 1 <= a and at most LIMIT elements, every (St_a, St_b)
     with 2 <= a <= b and at most LIMIT elements (LIMIT = 2*10^6 by default); all are
     rank-unimodal and have the matchings, hence are Sperner;
  4. lema:mitadsuperior for (L_m, St_a): order-matchings N_{k+1} -> N_k inside each
     slice for all k >= K = ceil((m(a+2)-1)/2), in the same range;
  5. remarks of sec:estrellas: the normalized matching property fails for (L_3, St_2);
     the a <= 30 for which N_K is a largest level of (L_m, St_a), m = 2..5; the
     two-cube statement for m = 3 (holds for a <= e <= floor(3a/2) when 5 <= a <= 7,
     fails at e = floor(3a/2) for a = 3, 4).
Flags:
  --limit N   raise LIMIT (N = 3e7: about 18 min, < 1 GB; the ranges are printed; the
              loops stop at m = 60 for a = 1 and at m = 199 for a = 2);
  --lean      print the Lean certificates of lean/ShuffleStars.lean (chains and levels).
"""
import itertools
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
from shuffle_sperner import L, St, F, lattice, parents  # noqa: E402

FAIL = []
LEAN_PAIRS = None  # set below


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


# ------------------------------------------------------- coordinate models ---

def model_LS(m, a):
    """(L_m, St_a): elements (r, x_1..x_a); returns elements, rank, upper covers."""
    E = [(r,) + x for r in range(m + 1) for x in itertools.product(range(r + 1), repeat=a)]
    def up(e):
        r, out = e[0], []
        if r < m:
            out.append((r + 1,) + e[1:])
        for j in range(1, a + 1):
            if e[j] < r:
                out.append(e[:j] + (e[j] + 1,) + e[j + 1:])
        return out
    return E, sum, up


def D_le(x, y, top):
    return y == top or (x != top and x & ~y == 0)


def model_SS(a, b):
    """(St_a, St_b): elements (R, X_1..X_b), values 0..2^a-1 (subsets) and top = 2^a."""
    top = 1 << a
    vals = list(range(top + 1))
    rk = lambda v: a + 1 if v == top else bin(v).count("1")
    def vup(v):
        if v == top:
            return []
        if v == top - 1:
            return [top]
        return [v | 1 << i for i in range(a) if not v >> i & 1]
    E = [(R,) + X for R in vals for X in itertools.product([v for v in vals if D_le(v, R, top)], repeat=b)]
    def up(e):
        out = []
        for i in range(b + 1):
            for w in vup(e[i]):
                f = e[:i] + (w,) + e[i + 1:]
                if all(D_le(f[j], f[0], top) for j in range(1, b + 1)):
                    out.append(f)
        return out
    return E, lambda e: sum(rk(v) for v in e), up


def levels_of(E, rank):
    c = {}
    for e in E:
        c[rank(e)] = c.get(rank(e), 0) + 1
    return tuple(c.get(k, 0) for k in range(max(c) + 1))


def poly_LS(m, a):
    """F_{L_m,St_a} = sum_r q^r [r+1]_q^a."""
    res = [0] * (m * (a + 1) + 1)
    for r in range(m + 1):
        p = [1]
        for _ in range(a):
            p = [sum(p[i - j] for j in range(r + 1) if 0 <= i - j < len(p)) for i in range(len(p) + r)]
        for d, c in enumerate(p):
            res[r + d] += c
    return tuple(res)


def poly_SS(a, b):
    """F_{St_a,St_b} = sum_{s} C(a,s) q^s (1+q)^{sb} + q^{a+1} ((1+q)^a + q^{a+1})^b."""
    from math import comb
    n = (a + 1) * (b + 1)
    res = [0] * (n + 1)
    for s in range(a + 1):
        for t in range(s * b + 1):
            res[s + t] += comb(a, s) * comb(s * b, t)
    d = [comb(a, i) for i in range(a + 1)] + [1]
    p = [1]
    for _ in range(b):
        q = [0] * (len(p) + a + 1)
        for i, x in enumerate(p):
            for j, y in enumerate(d):
                q[i + j] += x * y
        p = q
    for i, x in enumerate(p):
        res[a + 1 + i] += x
    return tuple(res)


def iso_check(S, T, kind, p1, p2):
    """Explicit isomorphism between the generic lattice of shuffle_sperner.py (ideals of
    V(S)^op x V(T) as bitmasks over (v,u), index v*nT+u, preorder) and the model."""
    ideals, covers, _ = lattice(S, T)
    pS, pT = parents(S), parents(T)
    nS, nT = len(pS), len(pT)
    def column(x, u):
        return [v for v in range(nS) if x >> (v * nT + u) & 1]
    def coord(x):
        if kind == "LS":   # S = L_m: vertex v at depth v; column = {v >= m - c}
            cs = []
            for u in range(nT):
                col = column(x, u)
                c = len(col)
                if col != list(range(nS - c, nS)):
                    return None
                cs.append(c)
            return tuple(cs)
        top = 1 << p1     # S = St_a: column = set of leaves (bitmask) or everything (top)
        cs = []
        for u in range(nT):
            col = column(x, u)
            if 0 in col:
                if len(col) != nS:
                    return None
                cs.append(top)
            else:
                cs.append(sum(1 << (v - 1) for v in col))
        return tuple(cs)
    E, rank, up = (model_LS if kind == "LS" else model_SS)(p1, p2)
    co = [coord(x) for x in ideals]
    ok = None not in co and sorted(co) == sorted(E) and len(set(co)) == len(co)
    if ok:
        for i, c in enumerate(covers):
            if sorted(co[j] for j in c) != sorted(up(co[i])):
                ok = False
                break
        ok = ok and all(bin(x).count("1") == rank(co[i]) for i, x in enumerate(ideals))
    return ok


# ------------------------------------------------ the proof of teo:L2estrella ---

def rect(l, n):
    """Symmetric chain decomposition of [0,l] x [0,n] (pairs (i,j))."""
    if l <= n:
        return [[(t, j) for j in range(n - t + 1)] + [(i, n - t) for i in range(t + 1, l + 1)]
                for t in range(l + 1)]
    return [[(i, j) for (j, i) in ch] for ch in rect(n, l)]


def scd_product(A, B):
    """SCD of P x Q from SCDs A of P and B of Q (vectors as tuples): rectangles C x D."""
    out = []
    for C in A:
        for D in B:
            for h in rect(len(C) - 1, len(D) - 1):
                out.append([C[i] + D[j] for (i, j) in h])
    return out


CHAIN3 = [[(0,), (1,), (2,)]]
BASE2 = [[(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)], [(0, 1), (0, 2), (1, 2)], [(1, 1)]]
BASE3 = [[(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2)],
         [(0, 0, 1), (1, 0, 1), (2, 0, 1), (2, 1, 1), (2, 1, 2)],
         [(0, 1, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2)],
         [(0, 0, 2), (1, 0, 2), (2, 0, 2)], [(0, 1, 1), (0, 1, 2), (1, 1, 2)],
         [(0, 2, 0), (0, 2, 1), (0, 2, 2)], [(1, 1, 1)]]


def is_scd(chains, a, top=2):
    allv = [v for c in chains for v in c]
    if sorted(allv) != sorted(itertools.product(range(top + 1), repeat=a)):
        return False
    for c in chains:
        if sum(c[0]) + sum(c[-1]) != top * a:
            return False
        for x, y in zip(c, c[1:]):
            if sum(y) != sum(x) + 1 or any(p > q for p, q in zip(x, y)):
                return False
    return True


def scd_std(a):
    """de Bruijn-van Ebbenhorst Tengbergen-Kruyswijk SCD of {0,1,2}^a."""
    ch = [[()]]
    for _ in range(a):
        ch = scd_product(ch, CHAIN3)
    return ch


def scd_singular(a):
    """lema:scdsingular: SCD of {0,1,2}^a (a >= 2) in which (1,...,1) is a chain;
    a = 2s + 3t, product of copies of BASE2 and BASE3."""
    t = 1 if a % 2 else 0
    ch = [[()]]
    for _ in range((a - 3 * t) // 2):
        ch = scd_product(ch, BASE2)
    for _ in range(t):
        ch = scd_product(ch, BASE3)
    return ch


def successor(chains):
    nxt = {}
    for c in chains:
        for x, y in zip(c, c[1:]):
            nxt[x] = y
    return nxt


_PHI = {}


def phi(a, i):
    """lema:trinomial: injective map from level i-1 of {0,1,2}^a into the vectors of level
    i with some coordinate 2, each image covering its argument (a >= 2, 2 <= i <= a)."""
    if (a, i) in _PHI:
        return _PHI[(a, i)]
    dom = [y for y in itertools.product(range(3), repeat=a) if sum(y) == i - 1]
    if i == 2:
        f = {y: tuple(2 * t for t in y) for y in dom}
    elif i == a:
        nxt = successor(scd_singular(a))
        f = {y: nxt[y] for y in dom}
    else:
        f0, f1 = phi(a - 1, i), phi(a - 1, i - 1)
        psi = successor(scd_std(a - 1))
        f = {}
        for y in dom:
            z, c = y[:-1], y[-1]
            f[y] = (f0[z] if c == 0 else f1[z] if c == 1 else psi[z]) + (c,)
    _PHI[(a, i)] = f
    return f


def covers_vec(x, y):
    return sum(y) == sum(x) + 1 and all(p <= q for p, q in zip(x, y))


def check_injection(f, target_ok):
    vals = list(f.values())
    return len(set(vals)) == len(vals) and all(covers_vec(x, f[x]) and target_ok(f[x]) for x in f)


def proof_L2_star(a):
    """Build the order-matchings of teo:L2estrella for M(2,a) and check them.
    Elements: (0,0..0), (1,x) x in {0,1}^a, (2,y) y in {0,1,2}^a.  Returns the width."""
    E, rank, up = model_LS(2, a)
    lev = {}
    for e in E:
        lev.setdefault(rank(e), []).append(e)
    R = 2 * a + 2
    kstar = a + 2 if a >= 2 else 2
    bool_chains = [[()]]
    for _ in range(a):
        bool_chains = scd_product(bool_chains, [[(0,), (1,)]])
    bnext = successor(bool_chains)
    qnext = successor(scd_std(a))
    qprev = {y: x for x, y in qnext.items()}
    ok = True
    for k in range(R):
        if k < kstar:
            src, tgt = lev[k], set(lev[k + 1])
            mu = {}
            if k == 0:
                mu[src[0]] = (1,) + (0,) * a
            else:
                i = k - 1
                for e in src:
                    r, x = e[0], e[1:]
                    if 2 * i < a:      # case i < a/2: inside the slices
                        mu[e] = (r,) + (bnext[x] if r == 1 else qnext[x])
                    elif a >= 3 or i >= 2:   # case i >= a/2: copy B_i, lema:trinomial in slice 2
                        mu[e] = (2,) + x if r == 1 else (2,) + phi(a, i)[x]
                    else:              # a = 2, i = 1: explicit
                        mu[e] = {(1, 1, 0): (1, 1, 1), (1, 0, 1): (2, 0, 1), (2, 0, 0): (2, 1, 0)}[e]
        else:
            src, tgt = lev[k + 1], set(lev[k])
            mu = {e: (2,) + qprev[e[1:]] for e in src}
        vals = list(mu.values())
        ok &= len(set(vals)) == len(vals) and all(v in tgt for v in vals)
        ok &= all(mu[e] in up(e) if k < kstar else e in up(mu[e]) for e in src)
    width = len(lev[kstar])
    return ok, width, max(len(v) for v in lev.values())


def compress(v):
    out, i = [], 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and v[j + 1] == v[j] + 1:
            j += 1
        out.append(str(v[i]) if i == j else "%d..%d" % (v[i], v[j]))
        i = j + 1
    return ",".join(out)


def central_trinomial(a):
    from math import comb
    return sum(comb(a, 2 * j) * comb(2 * j, j) for j in range(a // 2 + 1))


# ------------------------------------------------------------ C program ---

C_SOURCE = r'''/* Sperner data for the shuffle lattices of linear trees and stars, in coordinates.
   Input lines:  LS m a   (pair (L_m, St_a): elements (r, x_1..x_a), 0 <= x_j <= r <= m)
                 SS a b   (pair (St_a, St_b): elements (R, X_1..X_b), R, X_j in D_a = B_a + top,
                           X_j <= R; values 0..2^a-1 are subsets, 2^a is the top, of rank a+1)
   Output, one line per input line:
     N M peak unimodal matchok levels...
   N = number of elements, M = largest level (first at rank peak), matchok = 1 if there are
   order-matchings N_k -> N_{k+1} for k < peak and N_{k+1} -> N_k for k >= peak. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int fam, P1, P2;       /* family, parameters */
static int K;                 /* number of coordinates */
static int B;                 /* radix */
static int TOPV;              /* SS: value of the top */
static long NC;               /* number of codes = B^K */
static int *pos;              /* code -> position in its level, or -1 */
static long *lev_start;       /* start of level k in codes[] */
static long *codes;           /* codes sorted by level */
static int R;                 /* max rank */

static int vrank(int v) { return fam == 0 ? v : (v == TOPV ? P1 + 1 : __builtin_popcount(v)); }
static int vle(int x, int y) { /* x <= y in the component poset */
  if (fam == 0) return x <= y;
  if (y == TOPV) return 1;
  if (x == TOPV) return 0;
  return (x & ~y) == 0;
}
static void decode(long c, int *v) { for (int i = 0; i < K; i++) { v[i] = c % B; c /= B; } }
static long encode(const int *v) { long c = 0; for (int i = K - 1; i >= 0; i--) c = c * B + v[i]; return c; }
static int valid(const int *v) {
  for (int j = 1; j < K; j++) if (!vle(v[j], v[0])) return 0;
  if (fam == 0) return v[0] <= P1;
  return 1;
}
static int rank_of(const int *v) { int s = 0; for (int i = 0; i < K; i++) s += vrank(v[i]); return s; }

/* upper (dir=1) or lower (dir=0) covers of the component value v */
static int comp_covers(int v, int dir, int *out) {
  int n = 0;
  if (fam == 0) {
    if (dir) { if (v < P1) out[n++] = v + 1; }
    else { if (v > 0) out[n++] = v - 1; }
    return n;
  }
  int full = TOPV - 1;
  if (dir) {
    if (v == TOPV) return 0;
    if (v == full) { out[n++] = TOPV; return n; }
    for (int i = 0; i < P1; i++) if (!(v >> i & 1)) out[n++] = v | (1 << i);
  } else {
    if (v == TOPV) { out[n++] = full; return n; }
    for (int i = 0; i < P1; i++) if (v >> i & 1) out[n++] = v & ~(1 << i);
  }
  return n;
}
static int nbrs(long c, int dir, long *out) {
  int v[64], w[64], cc[64], n = 0;
  decode(c, v);
  for (int i = 0; i < K; i++) {
    int m = comp_covers(v[i], dir, cc);
    for (int t = 0; t < m; t++) {
      memcpy(w, v, K * sizeof(int)); w[i] = cc[t];
      if (valid(w)) out[n++] = encode(w);
    }
  }
  return n;
}

/* Hopcroft-Karp: left = level L (positions), edges to level L' via dir */
static int *adjs, *adj, *mL, *mR, *dist, *qq, *itp;
static long nL, nR;
static int bfs(void) {
  long h = 0, t = 0; int found = 0;
  for (long i = 0; i < nL; i++) { if (mL[i] < 0) { dist[i] = 0; qq[t++] = i; } else dist[i] = -1; }
  while (h < t) {
    int u = qq[h++];
    for (int e = adjs[u]; e < adjs[u + 1]; e++) {
      int w = mR[adj[e]];
      if (w < 0) found = 1;
      else if (dist[w] < 0) { dist[w] = dist[u] + 1; qq[t++] = w; }
    }
  }
  return found;
}
static int dfs(int u) {
  for (; itp[u] < adjs[u + 1]; itp[u]++) {
    int r = adj[itp[u]], w = mR[r];
    if (w < 0 || (dist[w] == dist[u] + 1 && dfs(w))) { mL[u] = r; mR[r] = u; itp[u]++; return 1; }
  }
  dist[u] = -1;
  return 0;
}
static int match_full(int L, int dir) {
  int Lp = dir ? L + 1 : L - 1;
  nL = lev_start[L + 1] - lev_start[L]; nR = lev_start[Lp + 1] - lev_start[Lp];
  long cnt = 0; long nb[256];
  adjs = malloc((nL + 1) * sizeof(int));
  adjs[0] = 0;
  for (long i = 0; i < nL; i++) { cnt += nbrs(codes[lev_start[L] + i], dir, nb); adjs[i + 1] = (int)cnt; }
  adj = malloc((cnt + 1) * sizeof(int));
  long e = 0;
  for (long i = 0; i < nL; i++) {
    int m = nbrs(codes[lev_start[L] + i], dir, nb);
    for (int t = 0; t < m; t++) adj[e++] = pos[nb[t]];
  }
  mL = malloc(nL * sizeof(int)); mR = malloc((nR + 1) * sizeof(int));
  dist = malloc(nL * sizeof(int)); qq = malloc(nL * sizeof(int)); itp = malloc(nL * sizeof(int));
  for (long i = 0; i < nL; i++) mL[i] = -1;
  for (long i = 0; i < nR; i++) mR[i] = -1;
  long msize = 0;
  /* greedy start */
  for (long i = 0; i < nL; i++)
    for (int f = adjs[i]; f < adjs[i + 1]; f++) if (mR[adj[f]] < 0) { mR[adj[f]] = i; mL[i] = adj[f]; msize++; break; }
  while (msize < nL && bfs()) {
    for (long i = 0; i < nL; i++) itp[i] = adjs[i];
    for (long i = 0; i < nL; i++) if (mL[i] < 0 && dfs(i)) msize++;
  }
  free(adjs); free(adj); free(mL); free(mR); free(dist); free(qq); free(itp);
  return msize == nL;
}

int main(void) {
  char fs[8];
  while (scanf("%7s %d %d", fs, &P1, &P2) == 3) {
    fam = (fs[0] == 'L') ? 0 : 1;
    if (fam == 0) { K = P2 + 1; B = P1 + 1; }
    else { K = P2 + 1; TOPV = 1 << P1; B = TOPV + 1; }
    NC = 1; for (int i = 0; i < K; i++) NC *= B;
    R = fam == 0 ? P1 * K : (P1 + 1) * K;
    pos = malloc(NC * sizeof(int));
    long *cnt = calloc(R + 2, sizeof(long));
    int v[64];
    long N = 0;
    for (long c = 0; c < NC; c++) {
      decode(c, v);
      if (valid(v)) { cnt[rank_of(v)]++; N++; pos[c] = 0; } else pos[c] = -1;
    }
    lev_start = calloc(R + 3, sizeof(long));
    for (int k = 0; k <= R; k++) lev_start[k + 1] = lev_start[k] + cnt[k];
    lev_start[R + 2] = lev_start[R + 1];
    codes = malloc((N + 1) * sizeof(long));
    long *fill = calloc(R + 2, sizeof(long));
    for (long c = 0; c < NC; c++) if (pos[c] >= 0) {
      decode(c, v); int k = rank_of(v);
      pos[c] = (int)fill[k]; codes[lev_start[k] + fill[k]++] = c;
    }
    long M = 0; int peak = 0;
    for (int k = 0; k <= R; k++) if (cnt[k] > M) { M = cnt[k]; peak = k; }
    int uni = 1;
    for (int k = 0; k < peak; k++) if (cnt[k] > cnt[k + 1]) uni = 0;
    for (int k = peak; k < R; k++) if (cnt[k] < cnt[k + 1]) uni = 0;
    int ok = 1;
    for (int k = 0; k < peak && ok; k++) ok = match_full(k, 1);
    for (int k = R; k > peak && ok; k--) ok = match_full(k, 0);
    printf("%ld %ld %d %d %d", N, M, peak, uni, ok);
    for (int k = 0; k <= R; k++) printf(" %ld", cnt[k]);
    printf("\n");
    fflush(stdout);
    free(pos); free(cnt); free(lev_start); free(codes); free(fill);
  }
  return 0;
}
'''

EXE = None


def compile_c(d):
    global EXE
    src, exe = os.path.join(d, "stars.c"), os.path.join(d, "stars")
    with open(src, "w") as f:
        f.write(C_SOURCE)
    subprocess.run(["cc", "-O2", "-o", exe, src], check=True)
    EXE = exe


def run_c(jobs):
    """jobs: list of ("LS", m, a) / ("SS", a, b); returns list of (N, M, peak, uni, ok, levels)."""
    if not jobs:
        return []
    inp = "".join("%s %d %d\n" % j for j in jobs)
    res = subprocess.run([EXE], input=inp, stdout=subprocess.PIPE, text=True)
    out = []
    for line in res.stdout.splitlines():
        v = list(map(int, line.split()))
        out.append((v[0], v[1], v[2], v[3], v[4], tuple(v[5:])))
    if res.returncode != 0 or len(out) != len(jobs):
        FAIL.append("C program failed")
        return [(-1, -1, -1, 0, 0, ())] * len(jobs)
    return out


def size_LS(m, a):
    return sum((r + 1) ** a for r in range(m + 1))


def size_SS(a, b):
    from math import comb
    return sum(comb(a, s) * 2 ** (s * b) for s in range(a + 1)) + (2 ** a + 1) ** b


def jobs_in_range(limit):
    js = []
    for a in range(1, 40):
        for m in range(2, 200):
            if size_LS(m, a) > limit or (a == 1 and m > 60):
                break
            js.append(("LS", m, a))
    for a in range(2, 12):
        for b in range(a, 40):
            if size_SS(a, b) > limit:
                break
            js.append(("SS", a, b))
    return js


def downward_half(m, a):
    """lema:mitadsuperior: for k >= K_D every slice has an order-matching from level k+1-r to
    level k-r of [0,r]^a (via the de Bruijn SCD of the product of chains)."""
    KD = -(-(m * (a + 2) - 1) // 2)
    for k in range(KD, m * (a + 1)):
        for r in range(m + 1):
            d = k + 1 - r          # internal level of the source
            if 0 <= d <= r * a and d >= 1 and not 2 * d >= r * a + 1:
                return False
    return True


# ------------------------------------------------------- Lean certificates ---

def kuhn(nL, adj, nR):
    mR = [-1] * nR

    def aug(u, seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if mR[v] < 0 or aug(mR[v], seen):
                    mR[v] = u
                    return True
        return False
    ok = all(aug(u, set()) for u in range(nL))
    mL = [-1] * nL
    for v, u in enumerate(mR):
        if u >= 0:
            mL[u] = v
    return ok, mL


def chain_partition(S, T):
    """Chains through the first largest level from order-matchings (Stanley, Prop. 4.4)."""
    I, cov, req = lattice(S, T)
    rk = [bin(x).count("1") for x in I]
    lv = {}
    for i, x in enumerate(I):
        lv.setdefault(rk[i], []).append(i)
    R = max(lv)
    k0 = max(range(R + 1), key=lambda k: (len(lv[k]), -k))
    nxt = {}
    for k in range(R):
        A, B = (lv[k], lv[k + 1]) if k < k0 else (lv[k + 1], lv[k])
        posB = {y: t for t, y in enumerate(B)}
        if k < k0:
            adj = [[posB[j] for j in cov[i]] for i in A]
        else:
            down = {}
            for i in B:
                for j in cov[i]:
                    down.setdefault(j, []).append(i)
            adj = [[posB[j] for j in down.get(i, [])] for i in A]
        ok, mL = kuhn(len(A), adj, len(B))
        check(ok, "matching %s %s level %d" % (S, T, k))
        for u, v in enumerate(mL):
            nxt[A[u]] = B[v]
    # orbits of the matchings: follow them toward k0 from both sides
    owner = {c: c for c in lv[k0]}
    for k in list(range(k0 - 1, -1, -1)) + list(range(k0 + 1, R + 1)):
        for i in lv[k]:
            owner[i] = owner[nxt[i]]
    groups = {c: [] for c in lv[k0]}
    for i in range(len(I)):
        groups[owner[i]].append(i)
    out = [sorted(g, key=lambda i: rk[i]) for g in groups.values()]
    for g in out:
        for u, v in zip(g, g[1:]):
            check(I[u] & I[v] == I[u], "chain")
    return I, out, [I[c] for c in lv[k0]], k0


def lean_cert(name, S, T):
    from shuffle_sperner2 import paths
    I, chains, level, k0 = chain_partition(S, T)
    PS, PT = paths(S), paths(T)
    nS, nT = len(PS), len(PT)
    lp = lambda p: "[" + ",".join(map(str, p)) + "]"
    def comp_pairs(x):
        return [(PS[i // nT], PT[i % nT]) for i in range(nS * nT) if not x >> i & 1]
    def enc(x):
        return "[" + ", ".join("[" + ", ".join("false" if x >> (v * nT + u) & 1 else "true"
                                               for u in range(nT)) + "]" for v in range(nS)) + "]"
    lines = ["-- lattice size %d, width %d (level %d of the paper's lattice)" % (len(I), len(level), k0)]
    lines.append("def level_%s : List Shuffle := [" % name)
    lines.append(",\n".join("  [" + ", ".join("(%s, %s)" % (lp(a), lp(b)) for a, b in comp_pairs(x)) + "]"
                             for x in level) + "]")
    lines.append("")
    lines.append("def chains_%s : List (List (List (List Bool))) := [" % name)
    lines.append(",\n".join("  [" + ", ".join(enc(I[i]) for i in reversed(g)) + "]" for g in chains) + "]")
    return "\n".join(lines), len(level), nS * nT - k0


# ------------------------------------------------------ remarks of sec:estrellas ---

def nmp_levels(levels, up):
    """Normalized matching property between all consecutive levels (Edmonds-Karp)."""
    from collections import deque
    for k in range(len(levels) - 1):
        A, B = levels[k], levels[k + 1]
        nA, nB = len(A), len(B)
        idx = {v: i for i, v in enumerate(B)}
        n = nA + nB + 2
        s, t = n - 2, n - 1
        cap = {}
        g = [[] for _ in range(n)]
        def add(u, v, c):
            g[u].append(v); g[v].append(u)
            cap[(u, v)] = cap.get((u, v), 0) + c
            cap.setdefault((v, u), 0)
        for i, x in enumerate(A):
            add(s, i, nB)
            for y in up(x):
                add(i, nA + idx[y], nA * nB)
        for j in range(nB):
            add(nA + j, t, nA)
        flow = 0
        while True:
            par = {s: None}
            q = deque([s])
            while q and t not in par:
                u = q.popleft()
                for v in g[u]:
                    if v not in par and cap[(u, v)] > 0:
                        par[v] = u
                        q.append(v)
            if t not in par:
                break
            f, v = float("inf"), t
            while par[v] is not None:
                f = min(f, cap[(par[v], v)]); v = par[v]
            v = t
            while par[v] is not None:
                cap[(par[v], v)] -= f; cap[(v, par[v])] += f; v = par[v]
            flow += f
        if flow != nA * nB:
            return False
    return True


def two_cube(a, e):
    """The two-cube statement of sec:estrellas for m = 3: sources [0,2]^a_e + [0,3]^a_{e-1},
    targets [0,2]^a_{e+1} + [0,3]^a_e (covers inside each cube, copy x -> x)."""
    def lev(r, d):
        return [x for x in itertools.product(range(r + 1), repeat=a) if sum(x) == d]
    src = [("s", x) for x in lev(2, e)] + [("t", y) for y in lev(3, e - 1)]
    adj = {}
    for kind, x in src:
        r = 2 if kind == "s" else 3
        nb = [(kind.upper(), x[:j] + (x[j] + 1,) + x[j + 1:]) for j in range(a) if x[j] < r]
        if kind == "s":
            nb.append(("T", x))
        adj[(kind, x)] = nb
    tg = sorted({v for l in adj.values() for v in l})
    pos = {v: i for i, v in enumerate(tg)}
    ok, _ = kuhn(len(src), [[pos[v] for v in adj[u]] for u in src], len(tg))
    return ok


# ------------------------------------------------------------------ main ---

def main():
    t0 = time.time()
    limit = 2 * 10**6
    if "--limit" in sys.argv:
        limit = int(float(sys.argv[sys.argv.index("--limit") + 1]))
    print("1. coordinate models = shuffle lattices")
    nI = 0
    for m, a in [(1, 1), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (2, 4)]:
        check(iso_check(L(m), St(a), "LS", m, a), "iso (L_%d, St_%d)" % (m, a)); nI += 1
    for a, b in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 2), (1, 4)]:
        check(iso_check(St(a), St(b), "SS", a, b), "iso (St_%d, St_%d)" % (a, b)); nI += 1
    nF = 0
    for m in range(1, 9):
        for a in range(1, 9):
            if size_LS(m, a) <= 10**6:
                check(poly_LS(m, a) == F(L(m), St(a)), "F (L_%d,St_%d)" % (m, a)); nF += 1
    for a in range(1, 6):
        for b in range(1, 8):
            if size_SS(a, b) <= 10**6:
                check(poly_SS(a, b) == F(St(a), St(b)), "F (St_%d,St_%d)" % (a, b)); nF += 1
    for m, a in [(2, 3), (3, 3), (4, 2)]:
        E, rank, _ = model_LS(m, a)
        check(levels_of(E, rank) == poly_LS(m, a), "model levels LS")
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        E, rank, _ = model_SS(a, b)
        check(levels_of(E, rank) == poly_SS(a, b), "model levels SS")
    print("   %d explicit isomorphisms, %d rank polynomials = q-recursion" % (nI, nF))

    print("2. teo:L2estrella: the order-matchings of the proof, built and checked")
    for a in range(2, 9):
        check(is_scd(scd_singular(a), a) and [(1,) * a] in scd_singular(a), "lema:scdsingular a=%d" % a)
        for i in range(2, a + 1):
            check(check_injection(phi(a, i), lambda y: 2 in y), "lema:trinomial a=%d i=%d" % (a, i))
    for a in range(1, 9):
        ok, w, M = proof_L2_star(a)
        check(ok and w == M, "matchings of the proof, a=%d" % a)
        if a >= 2:
            check(w == central_trinomial(a), "width = central trinomial, a=%d" % a)
    for a in range(2, 7):
        Q = list(itertools.product(range(3), repeat=a))
        good = []
        for i in range(1, 2 * a + 1):
            dom = [y for y in Q if sum(y) == i - 1]
            tg = [y for y in Q if sum(y) == i and 2 in y]
            pos = {y: t for t, y in enumerate(tg)}
            adj = [[pos[y[:j] + (y[j] + 1,) + y[j + 1:]] for j in range(a)
                    if y[j] < 2 and y[:j] + (y[j] + 1,) + y[j + 1:] in pos] for y in dom]
            if kuhn(len(dom), adj, len(tg))[0]:
                good.append(i)
        check(good == list(range(2, a + 1)), "lema:trinomial optimal a=%d" % a)
    print("   a <= 8: lema:scdsingular, lema:trinomial (2 <= i <= a) and the matchings: ok; lema:trinomial exactly for 2 <= i <= a (a <= 6);"
          " widths", [proof_L2_star(a)[1] for a in range(1, 9)])

    print("3. order-matchings toward the largest level (C program), at most %d elements" % limit)
    with tempfile.TemporaryDirectory() as d:
        compile_c(d)
        js = jobs_in_range(limit)
        res = run_c(js)
    rngLS, rngSS = {}, {}
    big = 0
    for j, r in zip(js, res):
        N, M, peak, uni, ok, lv = r
        poly = poly_LS(j[1], j[2]) if j[0] == "LS" else poly_SS(j[1], j[2])
        check(lv == poly, "levels %s" % (j,))
        check(uni == 1 and ok == 1, "Sperner by matchings %s" % (j,))
        big = max(big, N)
        if j[0] == "LS":
            rngLS[j[2]] = max(rngLS.get(j[2], 0), j[1])
            if j[1] == 2 and j[2] >= 2:
                check(M == central_trinomial(j[2]) == lv[j[2] + 2], "L2 width %s" % (j,))
        else:
            rngSS[j[1]] = max(rngSS.get(j[1], 0), j[2])
    print("   %d pairs (L_m, St_a), m <= M(a):" % sum(1 for j in js if j[0] == "LS"),
          ", ".join("a=%d:%d" % kv for kv in sorted(rngLS.items())))
    print("   %d pairs (St_a, St_b), a <= b <= B(a):" % sum(1 for j in js if j[0] == "SS"),
          ", ".join("a=%d:%d" % kv for kv in sorted(rngSS.items())))
    print("   largest lattice %d elements; all unimodal with order-matchings" % big)

    print("4. lema:mitadsuperior (downward half for (L_m, St_a)) in the same range")
    nD = 0
    for j in js:
        if j[0] == "LS":
            check(downward_half(j[1], j[2]), "downward half %s" % (j,)); nD += 1
    print("   %d pairs" % nD)
    print("5. remarks: normalized matchings, position of the largest level, two cubes")
    E, rank, up = model_LS(3, 2)
    lv = {}
    for e in E:
        lv.setdefault(rank(e), []).append(e)
    check(not nmp_levels([lv[k] for k in sorted(lv)], up), "NMP fails for (L_3, St_2)")
    regime = {}
    for m in range(2, 6):
        regime[m] = []
        for a in range(1, 31):
            f = poly_LS(m, a)
            K = -(-(m * (a + 2) - 1) // 2)
            if f[K] == max(f):
                regime[m].append(a)
    check(regime[2] == list(range(2, 31)) and regime[3] == [1, 2] + list(range(5, 31))
          and regime[4] == list(range(9, 31)) and regime[5] == [9, 11] + list(range(13, 31)),
          "regime %s" % regime)
    print("   NMP fails for (L_3, St_2); N_K is a largest level of (L_m, St_a), a <= 30, exactly for",
          "; ".join("m=%d: a in %s" % (m, compress(v)) for m, v in regime.items()))
    for a in range(3, 8):
        good = [e for e in range(a, 3 * a // 2 + 1) if two_cube(a, e)]
        if a >= 5:
            check(good == list(range(a, 3 * a // 2 + 1)), "two cubes a=%d" % a)
        else:
            check(3 * a // 2 not in good, "two cubes fail a=%d" % a)
    print("   two-cube statement: holds for a <= e <= floor(3a/2) when 5 <= a <= 7, fails at "
          "e = floor(3a/2) for a = 3, 4")
    if "--lean" in sys.argv:
        for name, S, T in LEAN_PAIRS:
            txt, w, k = lean_cert(name, S, T)
            print(txt)
            print()
    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all star checks passed")


LEAN_PAIRS = [("L2_St3", L(2), St(3)), ("L2_St4", L(2), St(4)), ("L2_St5", L(2), St(5)),
              ("L3_St3", L(3), St(3)), ("L3_St4", L(3), St(4)), ("L4_St3", L(4), St(3)),
              ("St2_St2", St(2), St(2)), ("St2_St3", St(2), St(3))]


if __name__ == "__main__":
    main()
