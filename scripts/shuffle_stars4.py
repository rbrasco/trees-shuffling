"""Star against star: (St_a, St_b), and (St_2, St_b) in detail
(wip/round15/estrellas2/estrellas2.tex; companion of scripts/shuffle_stars.py and
scripts/shuffle_stars2.py).

Stdlib only.  Notation of the paper (lema:coordestrellas(ii)): D_a = B_a + top (top of rank
a+1), and J(P_{St_a,St_b}) = {(R, X_1..X_b) : R, X_j in D_a, X_j <= R}, rank
|R| + sum |X_j|.  Subsets are bitmasks 0..2^a-1, the top is 2^a (as in shuffle_stars.py).
For a = 2 the values are 0 = {}, 1 = {1}, 2 = {2}, 3 = {1,2}, 4 = top.

Default run (< 2 min, exit code 1 on any failure; prints "all star4 checks passed"):
  1. glued products (lema:pegado): Lambda(a,b) = E_b^a u D_a^b (E_b = 0 + B_b), checked as
     posets for small (a,b) against the coordinate model and the generic shuffle lattice;
     rank polynomials; N_1 = a, N_{n-1} = b, so rank-symmetric iff a = b; rank-unimodal for
     all 1 <= a <= b in the range printed;
  2. order-matchings toward the first largest level, by exact max-flow on the orbits of
     S_a x S_b (lema:simetrizacion), checked against direct matching (Kuhn) on the generic
     shuffle lattice for small pairs; ranges: a = 2, b <= 30; a = 3, b <= 10; a = 4, b <= 6;
  3. (St_2, St_b), the lower part (prop:parteinferior): the injections N_k -> N_{k+1}
     (k <= b+1) of the proof are built for b <= 6 and checked; the degree bound of
     lema:dosbrazos; the chain decomposition of D^b (lema:cadenasD);
  4. D_a^b = (B_a + top)^b: log-concave exactly for b >= 2a-1 (a <= 6, b <= 60); normalized
     matching property for the bases of the product theorem (b in [2a-1, 4a-3], a <= 4) and
     directly for small b (types of S_a wr S_b);
  5. the two-layer poset P_b = B_2^b x {0} u D^b x {1} (levels >= b+2 of (St_2, St_b)):
     its rank numbers; DD(b,e) (order-matching from level e to e+1) by flows on the
     orbits of the hyperoctahedral group Z_2 wr S_b, checked against direct matching
     (b <= 4) and the S_b-orbit computation of 2 (b <= 8); DD(b,e) for b <= e <= p_b with
     b = 8 and at the top values p_{b-1} < e <= p_b for 9 <= b <= BT (BT = 150), hence
     (corol:reduccion2, teo:St2calculo) (St_2, St_b) is Sperner for b <= BT; it fails at
     e = p_b exactly for 3 <= b <= 7; the largest level is N_{p_b+3}, unique, and the lattice is
     rank-unimodal, for 8 <= b <= 400; p_b = floor((7b+1)/5) for 3 <= b <= 400;
  6. remarks: Lambda_{2,b} is not NM (levels 3, 4; 2 <= b <= 8); conjectures: P_b has the
     normalized matching property (3 <= b <= 30); the copy-everything statement H2(b,e) holds on all of b+2 <= e <= p_b exactly for b = 9, 11
     and b >= 13 (b <= 30), and never at e = b+1.
Flags: --big  (section 2: a = 2, b <= 60; a = 3, b <= 14; a = 4, b <= 7; section 5:
       BT = 400; P_b NM for b <= 60; about 30 min).
"""
import itertools
import os
import sys
import time
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
from shuffle_sperner import St, F, lattice  # noqa: E402
from shuffle_stars import model_SS, poly_SS, scd_product  # noqa: E402
from shuffle_stars2 import deficiency  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


def kuhn(nL, adj, nR):
    """Maximum bipartite matching (iterative augmenting paths, no recursion).
    Returns (saturates the left side, left-to-right matching)."""
    mL, mR = [-1] * nL, [-1] * nR
    for u0 in range(nL):
        # greedy first
        for v in adj[u0]:
            if mR[v] < 0:
                mL[u0], mR[v] = v, u0
                break
    for u0 in range(nL):
        if mL[u0] >= 0:
            continue
        parent = {}
        stack = [(u0, iter(adj[u0]))]
        seen = set()
        found = -1
        while stack and found < 0:
            u, it = stack[-1]
            for v in it:
                if v in seen:
                    continue
                seen.add(v)
                parent[v] = u
                if mR[v] < 0:
                    found = v
                    break
                stack.append((mR[v], iter(adj[mR[v]])))
                break
            else:
                stack.pop()
        if found < 0:
            return False, mL
        v = found
        while v >= 0:
            u = parent[v]
            w = mL[u]
            mL[u], mR[v] = v, u
            v = w if u != u0 else -1
    return True, mL


def multi(ns):
    r = factorial(sum(ns))
    for n in ns:
        r //= factorial(n)
    return r


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                r[i + j] += x * y
    return r


def ppow(p, n):
    r = [1]
    while n:
        if n & 1:
            r = pmul(r, p)
        p = pmul(p, p)
        n >>= 1
    return r


def log_concave(p):
    return all(p[i] * p[i] >= p[i - 1] * p[i + 1] for i in range(1, len(p) - 1))


def unimodal(p):
    i = 0
    while i + 1 < len(p) and p[i] <= p[i + 1]:
        i += 1
    while i + 1 < len(p) and p[i] >= p[i + 1]:
        i += 1
    return i == len(p) - 1


def first_max(p):
    return max(range(len(p)), key=lambda k: (p[k], -k))


# ------------------------------------------------------ 1. glued products ---

def glued_poly(a, b):
    """(1 + q(1+q)^b)^a + q^{a+1}((1+q)^a + q^{a+1})^b."""
    E = [1] + ppow([1, 1], b)
    Da = ppow([1, 1], a) + [1]
    low, up = ppow(E, a), [0] * (a + 1) + ppow(Da, b)
    n = max(len(low), len(up))
    return tuple((low[i] if i < len(low) else 0) + (up[i] if i < len(up) else 0) for i in range(n))


def glued_model(a, b):
    """E_b^a u D_a^b: lower elements ('L', y_1..y_a), y_i in {None} u subsets of [b];
    upper ('U', X_1..X_b), X_j in D_a.  Returns elements, rank, upper covers."""
    topa = 1 << a
    Eb = [None] + list(range(1 << b))
    low = [('L',) + y for y in itertools.product(Eb, repeat=a)]
    upp = [('U',) + X for X in itertools.product(range(topa + 1), repeat=b)]
    pc = lambda v: bin(v).count("1")

    def rank(e):
        if e[0] == 'L':
            return sum(0 if y is None else 1 + pc(y) for y in e[1:])
        return a + 1 + sum(a + 1 if x == topa else pc(x) for x in e[1:])

    def up(e):
        out = []
        if e[0] == 'L':
            y = e[1:]
            for i in range(a):
                if y[i] is None:
                    out.append(('L',) + y[:i] + (0,) + y[i + 1:])
                else:
                    for j in range(b):
                        if not y[i] >> j & 1:
                            out.append(('L',) + y[:i] + (y[i] | 1 << j,) + y[i + 1:])
            if all(v is not None for v in y):     # the copy: transpose
                out.append(('U',) + tuple(sum(1 << i for i in range(a) if y[i] >> j & 1)
                                          for j in range(b)))
        else:
            X = e[1:]
            for j in range(b):
                if X[j] == topa - 1:
                    out.append(('U',) + X[:j] + (topa,) + X[j + 1:])
                elif X[j] < topa:
                    for i in range(a):
                        if not X[j] >> i & 1:
                            out.append(('U',) + X[:j] + (X[j] | 1 << i,) + X[j + 1:])
        return out
    return low + upp, rank, up


def iso_glued(a, b):
    """The map (R, X) -> lower element (y_i = None if i not in R else {j : i in X_j}) if
    R != top, upper element X if R = top, is a rank- and cover-preserving bijection."""
    topa = 1 << a
    E1, r1, u1 = model_SS(a, b)
    E2, r2, u2 = glued_model(a, b)

    def phi(e):
        R, X = e[0], e[1:]
        if R == topa:
            return ('U',) + X
        return ('L',) + tuple(None if not R >> i & 1 else
                              sum(1 << j for j in range(b) if X[j] >> i & 1) for i in range(a))
    img = {phi(e) for e in E1}
    if len(img) != len(E1) or img != set(E2):
        return False
    for e in E1:
        if r1(e) != r2(phi(e)) or sorted(map(phi, u1(e)), key=repr) != sorted(u2(phi(e)), key=repr):
            return False
    return True


# ------------------------------------- 2. symmetrized order-matchings (S_a x S_b) ---

def setup(a):
    top = 1 << a
    V = list(range(top + 1))
    rk = [bin(v).count("1") if v < top else a + 1 for v in V]
    le = lambda x, y: y == top or (x != top and x & ~y == 0)
    upc = {v: ([top] if v == top - 1 else [v | 1 << i for i in range(a) if not v >> i & 1])
           if v < top else [] for v in V}
    dnc = {v: ([top - 1] if v == top else [v & ~(1 << i) for i in range(a) if v >> i & 1])
           for v in V}
    perms = []
    for p in itertools.permutations(range(a)):
        m = [0] * (top + 1)
        for v in range(top):
            m[v] = sum(1 << p[i] for i in range(a) if v >> i & 1)
        m[top] = top
        perms.append(m)
    return top, V, rk, le, upc, dnc, perms


def canon(R, c, perms, top):
    best = None
    for m in perms:
        cc = [0] * (top + 1)
        for v in range(top + 1):
            cc[m[v]] = c[v]
        u = (m[R], tuple(cc))
        if best is None or u < best:
            best = u
    return best


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, k - 1):
            yield (i,) + rest


def ss_levels(a, b):
    """Orbits of S_a x S_b on J(P_{St_a,St_b}) by level: key (R, multiplicities)."""
    S = setup(a)
    top, V, rk, le, _, _, perms = S
    L = {}
    for R in V:
        down = [v for v in V if le(v, R)]
        for comp in compositions(b, len(down)):
            c = [0] * (top + 1)
            for v, k in zip(down, comp):
                c[v] = k
            key = canon(R, c, perms, top)
            r = rk[R] + sum(rk[v] * c[v] for v in V)
            L.setdefault(r, {})
            L[r][key] = L[r].get(key, 0) + multi(c)
    return [L[k] for k in range(max(L) + 1)], S


def ss_up(S):
    top, V, rk, le, upc, dnc, perms = S

    def nb(t):
        R, c = t
        out = []
        for v in V:
            if c[v]:
                for w in upc[v]:
                    if le(w, R):
                        cc = list(c); cc[v] -= 1; cc[w] += 1
                        out.append(canon(R, cc, perms, top))
        for R2 in upc[R]:
            out.append(canon(R2, c, perms, top))
        return out
    return nb


def ss_down(S):
    top, V, rk, le, upc, dnc, perms = S

    def nb(t):
        R, c = t
        out = []
        for v in V:
            if c[v]:
                for w in dnc[v]:
                    cc = list(c); cc[v] -= 1; cc[w] += 1
                    out.append(canon(R, cc, perms, top))
        for R2 in dnc[R]:
            if all(le(v, R2) for v in V if c[v]):
                out.append(canon(R2, c, perms, top))
        return out
    return nb


def ss_sperner(a, b):
    """(ok, j, sizes): order-matchings toward the first largest level j, symmetrized."""
    L, S = ss_levels(a, b)
    sizes = [sum(l.values()) for l in L]
    j = first_max(sizes)
    up, dn = ss_up(S), ss_down(S)
    bad = []
    for k in range(len(L) - 1):
        d = deficiency(L[k], L[k + 1], up) if k < j else deficiency(L[k + 1], L[k], dn)
        if d:
            bad.append(k)
    return not bad, j, sizes, bad


def direct_sperner(S, T):
    """Order-matchings toward the first largest level on the generic shuffle lattice
    (shuffle_sperner.lattice), Kuhn's algorithm.  Returns (ok, j, sizes)."""
    ideals, covers, _ = lattice(S, T)
    rank = [bin(x).count("1") for x in ideals]
    n = max(rank)
    lev = [[] for _ in range(n + 1)]
    for i, r in enumerate(rank):
        lev[r].append(i)
    sizes = [len(l) for l in lev]
    j = first_max(sizes)
    down = [[] for _ in ideals]
    for i, c in enumerate(covers):
        for k in c:
            down[k].append(i)
    ok = True
    for k in range(n):
        A, B = (lev[k], lev[k + 1]) if k < j else (lev[k + 1], lev[k])
        pos = {v: t for t, v in enumerate(B)}
        nbr = covers if k < j else down
        adj = [[pos[w] for w in nbr[v]] for v in A]
        ok &= kuhn(len(A), adj, len(B))[0]
    return ok, j, sizes


# ------------------------------------------ 3. (St_2, St_b): the lower part ---

def bvec_scd(n):
    ch = [[()]]
    for _ in range(n):
        ch = scd_product(ch, [[(0,), (1,)]])
    return ch


def succ_map(chains):
    nxt = {}
    for c in chains:
        for x, y in zip(c, c[1:]):
            nxt[x] = y
    return nxt


def to_bits(X):
    """B_2^b -> {0,1}^{2b}: (1-parts, 2-parts)."""
    return tuple(x & 1 for x in X) + tuple(x >> 1 & 1 for x in X)


def from_bits(v):
    b = len(v) // 2
    return tuple(v[j] | v[b + j] << 1 for j in range(b))


def D_chains(b):
    """lema:cadenasD: chain decomposition of D^b from the chains {} < {1} < {12} < top and
    {{2}} of D (values 0 < 1 < 3 < 4 and 2), by the product rule of lema:scdproducto."""
    ch = [[()]]
    for _ in range(b):
        ch = scd_product(ch, [[(0,), (1,), (3,), (4,)], [(2,)]])
    return ch


RK2 = [0, 1, 1, 2, 3]


def two_sided(X):
    return any(x & 1 for x in X) and any(x & 2 for x in X)


def avoid_map(b, d):
    """lema:dosbrazos: an injection (B_2^b)_{d-1} -> (B_2^b)_d along covers with two-sided
    images (some coordinate contains 1, some contains 2), by Kuhn's algorithm."""
    src = [X for X in itertools.product(range(4), repeat=b) if sum(RK2[x] for x in X) == d - 1]
    tgt = [X for X in itertools.product(range(4), repeat=b)
           if sum(RK2[x] for x in X) == d and two_sided(X)]
    pos = {X: i for i, X in enumerate(tgt)}
    adj = []
    for X in src:
        nb = []
        for j in range(b):
            for w in (1, 2):
                if not X[j] & w:
                    Y = X[:j] + (X[j] | w,) + X[j + 1:]
                    if Y in pos:
                        nb.append(pos[Y])
        adj.append(nb)
    ok, mL = kuhn(len(src), adj, len(tgt))
    return ok, {X: tgt[mL[i]] for i, X in enumerate(src)} if ok else None


def lower_part(b):
    """prop:parteinferior: injections mu_k : N_k -> N_{k+1} along covers, k <= b+1, of
    (St_2, St_b) as in the proof; returns True if all are built and valid."""
    E, rank, up = model_SS(2, b)
    lev = {}
    for e in E:
        lev.setdefault(rank(e), []).append(e)
    sB = succ_map(bvec_scd(b))
    sQ = succ_map(bvec_scd(2 * b))
    sD = succ_map(D_chains(b))
    good = True
    for k in range(0, b + 2):
        i = k - 1
        avoid = avoid_map(b, i)[1] if (2 * i >= b and i >= 2) else None
        mu = {}
        for e in lev.get(k, []):
            R, X = e[0], e[1:]
            if R == 0:
                f = (1,) + X
            elif R in (1, 2):
                x = tuple(1 if v else 0 for v in X)
                if 2 * i < b:
                    f = (R,) + tuple(R if v else 0 for v in sB[x])
                elif i >= 2:
                    f = (3,) + X
                else:                      # a = 2, b <= 2, i = 1: explicit
                    f = None
            elif R == 3:
                if 2 * i < b:
                    f = (3,) + from_bits(sQ[to_bits(X)])
                elif i >= 2:
                    f = (3,) + avoid[X]
                else:
                    f = (4,) + X if b == 1 else None
            else:
                f = (4,) + sD[X]
            mu[e] = f
        if b == 2 and k == 2:            # the explicit map of the proof
            mu[(1, 1, 0)] = (1, 1, 1)
            mu[(2, 2, 0)] = (2, 2, 2)
            mu[(1, 0, 1)] = (3, 0, 1)
            mu[(2, 0, 2)] = (3, 0, 2)
            mu[(3, 0, 0)] = (4, 0, 0)
        if b == 1 and k == 2:
            mu[(1, 1)] = (3, 1)
            mu[(2, 2)] = (3, 2)
        vals = list(mu.values())
        good &= None not in vals and len(set(vals)) == len(vals)
        good &= all(f in up(e) for e, f in mu.items() if f is not None)
    return good


# --------------------------------------------- 4. D_a^b = (B_a + top)^b ---

def Da_poly(a):
    return [comb(a, i) for i in range(a + 1)] + [1]


def Da_types(a, b):
    """Orbits of S_a wr S_b on D_a^b: (n_0..n_a, n_top), level sum i n_i + (a+1) n_top,
    weight multinomial * prod C(a,i)^{n_i}."""
    L = {}
    for c in compositions(b, a + 2):
        lvl = sum(i * c[i] for i in range(a + 1)) + (a + 1) * c[a + 1]
        w = multi(c)
        for i in range(a + 1):
            w *= comb(a, i) ** c[i]
        L.setdefault(lvl, {})[c] = w
    return [L[k] for k in range(max(L) + 1)]


def Da_up(t):
    out = []
    for i in range(len(t) - 1):
        if t[i]:
            u = list(t); u[i] -= 1; u[i + 1] += 1
            out.append(tuple(u))
    return out


def nm_levels(L, up):
    """Normalized matching property between consecutive levels (weighted flows)."""
    bad = []
    for k in range(len(L) - 1):
        s0, s1 = sum(L[k].values()), sum(L[k + 1].values())
        src = {t: w * s1 for t, w in L[k].items()}
        tgt = {t: w * s0 for t, w in L[k + 1].items()}
        if deficiency(src, tgt, up):
            bad.append(k)
    return bad


# -------------------------------- 5. the two-layer poset P_b, hyperoctahedral ---

def P_types(b):
    """Orbits of Z_2 wr S_b on P_b: ('T', n0, m, n12) (rank m + 2 n12) and
    ('U', n0, m, n12, ntop) (rank m + 2 n12 + 3 ntop + 1), by level, with orbit sizes."""
    L = {}
    for c in compositions(b, 3):
        L.setdefault(c[1] + 2 * c[2], {})[('T',) + c] = multi(c) * 2 ** c[1]
    for c in compositions(b, 4):
        L.setdefault(c[1] + 2 * c[2] + 3 * c[3] + 1, {})[('U',) + c] = multi(c) * 2 ** c[1]
    return [L.get(k, {}) for k in range(3 * b + 2)]


def P_up(key):
    t, c = key[0], key[1:]
    out = [(t,) + u for u in Da_up(c)]
    if t == 'T':
        out.append(('U',) + c + (0,))
    return out


def P_down(key):
    t, c = key[0], key[1:]
    out = []
    for i in range(1, len(c)):
        if c[i]:
            u = list(c); u[i] -= 1; u[i - 1] += 1
            out.append((t,) + tuple(u))
    if t == 'U' and c[3] == 0:
        out.append(('T',) + c[:3])
    return out


def P_level(b, k):
    """The orbits of P_b at level k (dict key -> orbit size)."""
    out = {}
    for n2 in range(min(b, k // 2) + 1):          # layer T: rank m + 2 n12
        m = k - 2 * n2
        if 0 <= m and m + n2 <= b:
            c = (b - m - n2, m, n2)
            out[('T',) + c] = multi(c) * 2 ** m
    for n3 in range(min(b, (k - 1) // 3) + 1 if k >= 1 else 0):   # layer U: + 3 ntop + 1
        for n2 in range(b - n3 + 1):
            m = k - 1 - 3 * n3 - 2 * n2
            if m < 0:
                break
            if m + n2 + n3 <= b:
                c = (b - m - n2 - n3, m, n2, n3)
                out[('U',) + c] = multi(c) * 2 ** m
    return out


def DD(b, e):
    """DD(b,e): order-matching of P_b from level e into level e+1 (deficiency 0)."""
    return deficiency(P_level(b, e), P_level(b, e + 1), P_up) == 0


def P_direct(b, e, down=False):
    """Direct matching on P_b (elements (t, x), x in {0..4}^b)."""
    upv = {0: [1, 2], 1: [3], 2: [3], 3: [4], 4: []}
    els = [(t,) + x for t in (0, 1) for x in itertools.product(range(5), repeat=b)
           if t == 1 or 4 not in x]
    rk = lambda p: p[0] + sum(RK2[v] for v in p[1:])

    def up(p):
        out = [p[:1 + j] + (w,) + p[2 + j:] for j in range(b) for w in upv[p[1 + j]]
               if p[0] == 1 or w != 4]
        if p[0] == 0:
            out.append((1,) + p[1:])
        return out
    A = [p for p in els if rk(p) == e]
    B = [p for p in els if rk(p) == e + 1]
    pos = {p: i for i, p in enumerate(B)}
    adj = [[pos[q] for q in up(p)] for p in A]
    return kuhn(len(A), adj, len(B))[0]


def d_poly(b):
    return ppow([1, 2, 1, 1], b)


def H2(b, e):
    """copy-everything: injection D^b_{e-1} -> D^b_e along covers into elements with a top."""
    L = Da_types(2, b)
    if e >= len(L):
        return False
    src = L[e - 1]
    tgt = {t: w for t, w in L[e].items() if t[3]}
    return deficiency(src, tgt, Da_up) == 0


# --------------------------------------------------------------------- main ---

def main():
    sys.stdout.reconfigure(line_buffering=True)
    t0 = time.time()
    big = "--big" in sys.argv
    print("1. glued products E_b^a u D_a^b; rank numbers")
    for a, b in [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (2, 4)]:
        check(iso_glued(a, b), "glued iso (%d,%d)" % (a, b))
    for a in range(1, 6):
        for b in range(1, 8):
            check(poly_SS(a, b) == glued_poly(a, b), "glued poly (%d,%d)" % (a, b))
            if (1 + 2**b)**a + (1 + 2**a)**b <= 3 * 10**5:
                check(tuple(F(St(a), St(b))) == glued_poly(a, b), "F = glued (%d,%d)" % (a, b))
    nU = 0
    for a in range(1, 9):
        for b in range(a, 61 if a <= 4 else 31):
            p = glued_poly(a, b)
            n = len(p) - 1
            check(p[1] == a and p[n - 1] == b, "N_1, N_{n-1} (%d,%d)" % (a, b))
            check((p == p[::-1]) == (a == b), "symmetry iff a = b (%d,%d)" % (a, b))
            check(unimodal(p), "unimodal (%d,%d)" % (a, b))
            nU += 1
    print("   isomorphisms ok; %d pairs 1 <= a <= b (a <= 8, b <= 60 / 30) rank-unimodal, "
          "symmetric iff a = b  [%.0fs]" % (nU, time.time() - t0))

    print("2. order-matchings toward the first largest level (orbits of S_a x S_b)")
    for a, b in [(1, 3), (2, 2), (2, 3), (2, 4), (3, 3)]:
        ok1, j1, s1, _ = ss_sperner(a, b)
        ok2, j2, s2 = direct_sperner(St(a), St(b))
        # the generic lattice is ranked by |A| for admissible sets, i.e. reversed
        check(ok1 and ok2 and s2 in (s1, s1[::-1]) and s1 == list(glued_poly(a, b)),
              "symmetrized = direct (%d,%d)" % (a, b))
    ranges = {2: 60 if big else 30, 3: 14 if big else 10, 4: 7 if big else 6}
    for a, B in ranges.items():
        js = []
        for b in range(1 if a == 2 else a, B + 1):
            ok, j, sizes, bad = ss_sperner(a, b)
            check(ok and sizes == list(glued_poly(a, b)), "order-matchings (St_%d,St_%d) %s" % (a, b, bad))
            js.append((b, j, sizes[j]))
        print("   (St_%d,St_b), %d <= b <= %d: Sperner; (b, j, width) up to b = %d: %s" %
              (a, 1 if a == 2 else a, B, js[min(4, len(js) - 1)][0], js[:5]))
    print("   [%.0fs]" % (time.time() - t0))

    print("3. (St_2, St_b): the lower part, k <= b+1")
    for b in range(1, 7 if not big else 8):
        check(lower_part(b), "lower part b=%d" % b)
    for b in range(2, 1001):
        for d in range(2, b + 1):
            check(min(2 * b - d + 1, b) >= d, "degree bound lema:dosbrazos")
    for b in range(2, 7):
        for d in range(2, b + 1):
            check(avoid_map(b, d)[0], "lema:dosbrazos b=%d d=%d" % (b, d))
        check(not avoid_map(b, 1)[0] and not avoid_map(b, b + 1)[0] if b >= 2 else True,
              "lema:dosbrazos sharp b=%d" % b)
    for b in range(1, 7):
        ch = D_chains(b)
        allv = sorted(v for c in ch for v in c)
        check(allv == sorted(itertools.product(range(5), repeat=b)), "D chains partition")
        rk = lambda v: sum(RK2[x] for x in v)
        check(all(rk(c[0]) + rk(c[-1]) >= 2 * b for c in ch), "D chains centred >= b")
        s = succ_map(ch)
        check(all(v in s for v in allv if rk(v) < b), "D^b injection below b")
    print("   built and checked for b <= 6; degree bound for b <= 1000  [%.0fs]" % (time.time() - t0))

    print("4. D_a^b = (B_a + top)^b: log-concavity and the normalized matching property")
    for a in range(1, 7):
        for b in range(1, 61):
            check(log_concave(ppow(Da_poly(a), b)) == (b >= 2 * a - 1), "LC D_%d^%d" % (a, b))
    nmfail = []
    for a in range(2, 5 if not big else 6):
        for b in range(1, 4 * a - 2):
            L = Da_types(a, b)
            if nm_levels(L, Da_up):
                nmfail.append((a, b))
            check([sum(l.values()) for l in L] == ppow(Da_poly(a), b), "D types %d %d" % (a, b))
    for b in range(1, 13):
        check(not nm_levels(Da_types(2, b), Da_up), "NM D_2^%d" % b)
    check(all(b < 2 * a - 1 for a, b in nmfail), "NM at the bases")
    print("   NM fails only for (a, b) in", nmfail)
    print("   D_a^b LC iff b >= 2a-1 (a <= 6, b <= 60); NM for b <= 4a-3 (a <= %d) and D_2^b, "
          "b <= 12  [%.0fs]" % (5 if big else 4, time.time() - t0))

    print("5. the two-layer poset P_b and (St_2, St_b) for all b <= BT")
    for b in range(1, 9):
        L = P_types(b)
        check(all(L[k] == P_level(b, k) for k in range(3 * b + 2)), "P_level")
        q = ppow([1, 1], 2 * b)
        d = d_poly(b)
        sizes = [sum(l.values()) for l in L]
        check(sizes == [(q[k] if k < len(q) else 0) + (d[k - 1] if 1 <= k <= len(d) else 0)
                        for k in range(3 * b + 2)], "P_b sizes")
        N = glued_poly(2, b)
        check(all(N[k] == sizes[k - 2] for k in range(b + 2, 3 * b + 4)), "levels >= b+2 = P_b")
    for b in range(1, 5):
        for e in range(0, 3 * b + 1):
            check(DD(b, e) == P_direct(b, e), "DD symmetrized = direct b=%d e=%d" % (b, e))
    # DD(b,e) = the S_b-orbit computation of section 2 at level k = e+2 >= b+2
    for b in range(2, 9):
        L, S = ss_levels(2, b)
        up = ss_up(S)
        for e in range(b, 3 * b + 1):
            check(DD(b, e) == (deficiency(L[e + 2], L[e + 3], up) == 0), "DD vs S_b b=%d e=%d" % (b, e))
    BT = 400 if big else 150
    p = {b: first_max(d_poly(b)) for b in range(1, BT + 1)}
    for b in range(1, 8):
        check(DD(b, p[b]) == (b <= 2), "DD(b, p_b) fails iff 3 <= b <= 7, b=%d" % b)
    for e in range(8, p[8] + 1):
        check(DD(8, e), "DD(8,%d)" % e)
    for b in range(9, BT + 1):
        check(p[b - 1] >= b - 1 and p[b] >= p[b - 1], "p monotone")
        for e in range(p[b - 1] + 1, p[b] + 1):
            check(DD(b, e), "DD top b=%d e=%d" % (b, e))
    print("   DD at the top values for 9 <= b <= %d (and b = 8 in full): (St_2,St_b) Sperner "
          "for b <= %d  [%.0fs]" % (BT, BT, time.time() - t0))
    d = [1]
    for b in range(1, 401):
        d = pmul(d, [1, 2, 1, 1])
        pb = first_max(d)
        N = [(1 if k == 0 else 0) + (2 * comb(b, k - 1) if 1 <= k <= b + 1 else 0)
             + (comb(2 * b, k - 2) if 2 <= k <= 2 * b + 2 else 0) + (d[k - 3] if k >= 3 else 0)
             for k in range(3 * b + 4)]
        if b <= 30:
            check(tuple(N) == glued_poly(2, b), "N formula")
        m = max(N)
        js = [k for k in range(len(N)) if N[k] == m]
        if b >= 8:
            check(js == [pb + 3] and unimodal(N), "largest level p_b+3 b=%d" % b)
            check(m == d[pb] + comb(2 * b, pb + 1), "width formula b=%d" % b)
        else:
            check(js[0] < pb + 3 or b <= 2, "largest level below p_b+3 for b <= 7")
        check(pb >= b, "p_b >= b")
        if b >= 3:
            check(pb == (7 * b + 1) // 5, "p_b = floor((7b+1)/5) b=%d" % b)
    print("   largest level N_{p_b+3} (unique), width d_{p_b} + C(2b, p_b+1), unimodal: "
          "8 <= b <= 400  [%.0fs]" % (time.time() - t0))

    print("6. conjectures and remarks")
    for b in range(2, 9):
        L, S = ss_levels(2, b)
        check(3 in nm_levels(L, ss_up(S)), "Lambda_{2,%d} not NM between levels 3, 4" % b)
    for b in range(1, 31 if not big else 61):
        L = P_types(b)
        bad = nm_levels(L, P_up)
        check(bad == ([3] if b == 2 else []), "P_b NM b=%d %s" % (b, bad))
    full = []
    for b in range(2, 31):
        pb = first_max(d_poly(b))
        rng = list(range(b + 2, pb + 1))
        if rng and all(H2(b, e) for e in rng):
            full.append(b)
        check(not H2(b, b + 1), "H2 fails at b+1")
    check(full == [9, 11] + list(range(13, 31)), "H2 full range %s" % full)
    print("   P_b NM for 3 <= b <= %d (fails only at level 3 for b = 2); H2 on all of [b+2, p_b] "
          "iff b in {9, 11} or b >= 13 (b <= 30)  [%.0fs]" % (30 if not big else 60, time.time() - t0))

    if FAIL:
        print("FAILED:", len(FAIL))
        sys.exit(1)
    print("all star4 checks passed  [%.0fs]" % (time.time() - t0))


if __name__ == "__main__":
    main()
