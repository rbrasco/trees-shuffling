"""Spiders against linear trees: goal N5 of notes/roadmap.md (wip/round20/n5/n5.tex).

Stdlib only.  Sp(lam) = C_a[L_{l_1},...,L_{l_a}] (root with a legs, leg j a path of l_j
vertices); Sp_{a,l} has all legs of length l (Sp_{a,1} = St_a).  L_m has m vertices.

Coordinates (n5:coord): J(P_{L_m,Sp(lam)}) ~ M = {(r, y^1..y^a) : 0 <= r <= m, y^j in
Lambda(l_j, r)}, Lambda(l, r) = {r >= y_1 >= ... >= y_l >= 0}, rank r + sum |y^j|; covers raise
one entry, or r (the copy).  For m = 2 we use u = #{y_i >= 1}, v = #{y_i = 2}: layer 1 is
[0,l], layer 2 is P_l = {(u,v) : l >= u >= v >= 0}; (u,v) is marked if v >= 1.

Default run (about 75 s; exit code 1 on any failure; ends with "all spiders checks passed"):
  1. the model M is the shuffle lattice: explicit bijection with the lattice of ideals of
     shuffle_sperner.py, with the same covers, for small pairs; rank polynomial
     sum_r q^r prod_j [l_j + r choose r]_q = q-recursion F for every spider with <= 9
     vertices and m <= 4; the quotient count |M_{m,N}/(S_{l_1} x ... x S_{l_a})| = |M|;
  2. n5:diag (diagonal symmetric chains of P_l) for l <= 40;
  3. n5:trinomial (the generalized trinomial lemma) and n5:caja (boxes): the maps of the
     proofs are built and checked (injective, along covers, images outside {0,1}^s);
  4. n5:L2arana: the order-matchings of the proof (boxes, the corner Z and its fix) are built
     for every spider with a >= 2 legs, number of odd legs != 1 and at most 5000 elements
     (and every equal-leg spider with at most 10^5 elements), and checked: injective maps
     along covers toward K = |lam| + 2, and |N_K| = [q^{|lam|}] prod_j [l_j + 2 choose 2]_q
     is the largest level;
  5. symmetrized check (S_a-orbits, exact max-flow) of order-matchings toward the first
     largest level for (L_m, Sp_{a,l}): m = 2 (l <= 6), m = 3, 4, 5 in the ranges printed;
     the largest level of (L_m, Sp_{a,l}) and whether it is N_{K(m)},
     K(m) = ceil((m(la+2)-1)/2);
  6. spiders with exactly one odd leg (not covered by n5:L2arana): (L_2, Sp(lam)) has
     order-matchings toward its first largest level, for every such lam with <= 13 vertices;
     the largest levels (K-1, K or both) are counted.
Flags: --big (limits 4*10^4 / 10^6 in 4, the larger ranges printed in 5, <= 14 vertices in 6).
"""
import itertools
import os
import sys
import time
from collections import deque
from functools import lru_cache
from math import factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
from shuffle_sperner import L, F, lattice  # noqa: E402

BIG = "--big" in sys.argv
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


def Sp(lam):
    return tuple(L(l) for l in lam)


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                r[i + j] += x * y
    return r


def gauss(n, k):
    """[n choose k]_q as a coefficient list."""
    num = [1]
    for i in range(k):
        # multiply by (1 - q^{n-i}) / (1 - q^{i+1}), exact division
        num = pmul(num, [1] + [0] * (n - i - 1) + [-1])
    den = [1]
    for i in range(k):
        den = pmul(den, [1] + [0] * i + [-1])
    out, rem = [], num[:]
    for d in range(len(num) - len(den) + 1):
        c = rem[d]
        out.append(c)
        for j, y in enumerate(den):
            rem[d + j] -= c * y
    assert all(x == 0 for x in rem)
    return out


def poly_model(m, lam):
    res = [0] * (m * (sum(lam) + 1) + 1)
    for r in range(m + 1):
        p = [1]
        for l in lam:
            p = pmul(p, gauss(l + r, r))
        for d, c in enumerate(p):
            res[r + d] += c
    return res


# ------------------------------------------------------------ 1. coordinates ---

def Lam(l, r):
    return [t for t in itertools.product(range(r, -1, -1), repeat=l)
            if all(t[i] >= t[i + 1] for i in range(l - 1))]


def model(m, lam):
    E = [(r,) + Y for r in range(m + 1) for Y in itertools.product(*[Lam(l, r) for l in lam])]
    def up(e):
        r, out = e[0], []
        if r < m:
            out.append((r + 1,) + e[1:])
        for j, y in enumerate(e[1:]):
            for i in range(len(y)):
                if y[i] < r and (i == 0 or y[i - 1] > y[i]):
                    out.append(e[:j + 1] + (y[:i] + (y[i] + 1,) + y[i + 1:],) + e[j + 2:])
        return out
    return E, up


def check_coordinates():
    print("1. coordinates (n5:coord)")
    for m, lam in [(2, (2, 2)), (2, (1, 3)), (3, (2, 2)), (2, (2, 2, 2)), (3, (1, 2, 1)), (2, (3, 2))]:
        ideals, covers, req = lattice(L(m), Sp(lam))
        nT = 1 + sum(lam)
        legs, k = [], 1
        for l in lam:
            legs.append(list(range(k, k + l)))
            k += l
        def phi(x):
            val = [sum(1 for v in range(m) if x >> (v * nT + u) & 1) for u in range(nT)]
            return (val[0],) + tuple(tuple(val[u] for u in leg) for leg in legs)
        E, up = model(m, lam)
        img = [phi(x) for x in ideals]
        ok = sorted(img) == sorted(E)
        cov = {(img[i], img[j]) for i, cs in enumerate(covers) for j in cs}
        cov2 = {(e, f) for e in E for f in up(e)}
        check(ok and cov == cov2, f"model (L_{m}, Sp{lam})")
    n = 0
    for nT in range(2, 10):
        for a in range(1, nT):
            for lam in set(tuple(sorted(p)) for p in itertools.product(range(1, nT), repeat=a) if sum(p) == nT - 1):
                for m in range(1, 5):
                    Fq = list(F(L(m), Sp(lam)))
                    while Fq and Fq[-1] == 0:
                        Fq.pop()
                    check(Fq == poly_model(m, lam), f"F (L_{m}, Sp{lam})")
                    n += 1
    # quotient of M_{m,N} by S_{l_1} x ... x S_{l_a}: sorted blocks
    for m, lam in [(2, (2, 2)), (3, (2, 1)), (2, (3, 1, 1))]:
        N = sum(lam)
        orb = set()
        for r in range(m + 1):
            for x in itertools.product(range(r + 1), repeat=N):
                key, k = [r], 0
                for l in lam:
                    key.append(tuple(sorted(x[k:k + l], reverse=True)))
                    k += l
                orb.add(tuple(key))
        check(len(orb) == len(model(m, lam)[0]), f"quotient {m} {lam}")
    print(f"   explicit isomorphisms (6 pairs), {n} rank polynomials, quotient counts: ok")


# ------------------------------------------- 2.-3. diagonal SCD and boxes ---

def tpos(u, v):
    t = (u - v) // 2
    return t, u + v - 2 * t


def fromtpos(t, p):
    s = p // 2
    return (2 * t + s, s) if p % 2 == 0 else (2 * t + 1 + s, s)


def check_diag():
    print("2. diagonal symmetric chains of P_l (n5:diag)")
    for l in range(1, 41):
        P = [(u, v) for u in range(l + 1) for v in range(u + 1)]
        chains = {}
        for x in P:
            chains.setdefault(tpos(*x)[0], []).append(x)
        okall = sorted(chains) == list(range(l // 2 + 1))
        for t, ch in chains.items():
            ch.sort(key=lambda x: x[0] + x[1])
            n = 2 * l - 4 * t
            okall &= len(ch) == n + 1 and ch[0] == (2 * t, 0) and sum(ch[-1]) == 2 * l - 2 * t
            okall &= all(b[0] + b[1] == a[0] + a[1] + 1 and b[0] >= a[0] and b[1] >= a[1]
                         for a, b in zip(ch, ch[1:]))
            okall &= all(fromtpos(t, p) == x for p, x in enumerate(ch))
            okall &= [x for x in ch if x[1] == 0] == ch[:min(2, n + 1)]
        check(okall, f"diag l={l}")
    print("   l <= 40: ok")


def hooks(C, D):
    out = []
    if len(C) <= len(D):
        l, n = len(C) - 1, len(D) - 1
        for t in range(l + 1):
            out.append([(C[t], D[j]) for j in range(n - t + 1)] + [(C[i], D[n - t]) for i in range(t + 1, l + 1)])
    else:
        l, n = len(D) - 1, len(C) - 1
        for t in range(l + 1):
            out.append([(C[j], D[t]) for j in range(n - t + 1)] + [(C[n - t], D[i]) for i in range(t + 1, l + 1)])
    return out


def prod_scd(scds):
    cur = [[()]]
    for S in scds:
        cur = [[c + d for c, d in ch] for C in cur for D in S for ch in hooks(C, D)]
    return cur


def succ_pred(chains):
    s, p = {}, {}
    for ch in chains:
        for a, b in zip(ch, ch[1:]):
            s[a], p[b] = b, a
    return s, p


@lru_cache(None)
def SP_box(ns):
    """successor / predecessor of the symmetric chain decomposition of prod [0,n_j]."""
    return succ_pred(prod_scd([[[(x,) for x in range(n + 1)]] for n in ns]))


S2 = [[(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)], [(0, 1), (0, 2), (1, 2)], [(1, 1)]]
S3 = [[(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2)],
      [(0, 0, 1), (1, 0, 1), (2, 0, 1), (2, 1, 1), (2, 1, 2)],
      [(0, 1, 0), (1, 1, 0), (1, 2, 0), (1, 2, 1), (1, 2, 2)], [(0, 0, 2), (1, 0, 2), (2, 0, 2)],
      [(0, 1, 1), (0, 1, 2), (1, 1, 2)], [(0, 2, 0), (0, 2, 1), (0, 2, 2)], [(1, 1, 1)]]


@lru_cache(None)
def singular_succ(s):
    """lema:scdsingular: SCD of [0,2]^s with the singleton {(1,...,1)}; its successor."""
    parts, r = [], s
    while r:
        p = 3 if r % 2 else 2
        parts.append(p)
        r -= p
    ch = prod_scd([S2 if p == 2 else S3 for p in parts])
    assert [tuple([1] * s)] in ch
    return succ_pred(ch)[0]


def lev(ns, d):
    return [x for x in itertools.product(*[range(n + 1) for n in ns]) if sum(x) == d]


@lru_cache(None)
def G(ns, i):
    """n5:trinomial: injection X_{i-1} -> X_i along covers with images outside {0,1}^s,
    X = prod_j [0,n_j], n_j >= 2, 2 <= i <= s; built as in the proof."""
    s = len(ns)
    assert all(n >= 2 for n in ns) and 2 <= i <= s
    if i == 2:
        return {x: tuple(2 * v for v in x) for x in lev(ns, 1)}
    if i == s and all(n == 2 for n in ns):
        sc = singular_succ(s)
        return {x: sc[x] for x in lev(ns, s - 1)}
    if i == s:      # cut along a coordinate js such that the others still have some n >= 3
        big = [j for j in range(s) if ns[j] >= 3]
        js = next(j for j in range(s) if [b for b in big if b != j])
    else:
        js = s - 1
    rest = ns[:js] + ns[js + 1:]
    sx = SP_box(rest)[0]
    out = {}
    for x in lev(ns, i - 1):
        c, z = x[js], x[:js] + x[js + 1:]
        if c == 0:
            z2 = G(rest, i)[z] if i < s else sx[z]
        elif c == 1:
            z2 = G(rest, i - 1)[z]
        else:
            z2 = sx[z]
        out[x] = z2[:js] + (c,) + z2[js:]
    return out


def is_cover_vec(x, y, ns):
    d = [b - a for a, b in zip(x, y)]
    return sorted(d) == [0] * (len(x) - 1) + [1] and all(b <= n for b, n in zip(y, ns))


def box_up(ns, layer, p):
    """n5:caja: image of the element (layer, p) of the box E(ns) at a level below c (s != 1)."""
    s = len(ns)
    i = (1 if layer == 1 else 2) + sum(p) - 1
    if layer == 1:
        if 2 * i < s:
            return (1, SP_box((1,) * s)[0][p])
        if i >= 2:
            return (2, p)
        if s == 0:
            return (2, ())
        assert s == 2 and i == 1
        return (1, (1, 1)) if p == (1, 0) else (2, (0, 1))
    if 2 * i < s or i > s:
        return (2, SP_box(ns)[0][p])
    if i >= 2:
        return (2, G(ns, i)[p])
    assert s == 2 and i == 1 and p == (0, 0)
    return (2, (1, 0))


def check_trinomial_boxes():
    print("3. generalized trinomial lemma (n5:trinomial) and boxes (n5:caja)")
    shapes = set()
    for s in range(2, 7 if not BIG else 8):
        for ns in itertools.combinations_with_replacement((2, 3, 4, 6, 10), s):
            if s >= 6 and max(ns) > 4:
                continue
            shapes.add(ns)
    nG = 0
    for ns in sorted(shapes):
        for i in range(2, len(ns) + 1):
            g = G(ns, i)
            src = lev(ns, i - 1)
            ok = set(g) == set(src) and len(set(g.values())) == len(src)
            ok &= all(is_cover_vec(x, y, ns) and max(y) >= 2 for x, y in g.items())
            check(ok, f"G {ns} {i}")
            nG += 1
    nB = 0
    for ns in [()] + sorted(x for x in shapes if all(n % 2 == 0 for n in x) and len(x) <= 5):
        s, c = len(ns), 2 + sum(ns) // 2
        E = [(1, p) for p in itertools.product((0, 1), repeat=s)] + [(2, p) for p in itertools.product(*[range(n + 1) for n in ns])]
        rk = lambda e: (1 if e[0] == 1 else 2) + sum(e[1])
        ok = True
        for k in range(1, c):
            src = [e for e in E if rk(e) == k]
            img = [box_up(ns, *e) for e in src]
            ok &= len(set(img)) == len(img)
            ok &= all(rk(f) == k + 1 and (f[0] == e[0] and all(a <= b for a, b in zip(e[1], f[1])) or e[0] == 1 and f[0] == 2 and f[1] == e[1])
                      for e, f in zip(src, img))
        for k in range(c, 2 + sum(ns)):
            src = [e for e in E if rk(e) == k + 1]
            ok &= all(e[0] == 2 for e in src)
            img = [(2, SP_box(ns)[1][e[1]]) for e in src]
            ok &= len(set(img)) == len(img) and all(rk(f) == k for f in img)
        check(ok, f"box {ns}")
        nB += 1
    print(f"   {nG} maps G(X,i) ({len(shapes)} shapes X), {nB} boxes E(n): ok")


# ------------------------------------------------- 4. the theorem for m = 2 ---

def elements2(lam):
    out = [("B",)] + [(1, h) for h in itertools.product(*[range(l + 1) for l in lam])]
    P = [[(u, v) for u in range(l + 1) for v in range(u + 1)] for l in lam]
    return out + [(2, x) for x in itertools.product(*P)]


def rank2(e):
    if e[0] == "B":
        return 0
    if e[0] == 1:
        return 1 + sum(e[1])
    return 2 + sum(u + v for u, v in e[1])


def covers2(e, f):
    if rank2(f) != rank2(e) + 1:
        return False
    if e[0] == "B":
        return f[0] == 1
    if e[0] == 1 and f[0] == 2:
        return all(x == (h, 0) for h, x in zip(e[1], f[1]))
    if e[0] != f[0]:
        return False
    if e[0] == 1:
        return all(a <= b for a, b in zip(e[1], f[1]))
    return all(a[0] <= b[0] and a[1] <= b[1] for a, b in zip(e[1], f[1]))


@lru_cache(None)
def diag_succ_L2(n):
    s = {}
    for u in range(n + 1):
        for v in range(u + 1):
            t, p = tpos(u, v)
            if p < 2 * n - 4 * t:
                s[(u, v)] = fromtpos(t, p + 1)
    return s


def matchings2(lam):
    """The order-matchings of the proof of n5:L2arana for (L_2, Sp(lam))."""
    a, K = len(lam), sum(lam) + 2
    odd = sum(l % 2 for l in lam)
    assert a >= 2 and odd != 1
    allev = odd == 0

    def leg_tp(e, j):
        if e[0] == 1:
            return e[1][j] // 2, e[1][j] % 2
        return tpos(*e[1][j])

    def box(e):
        tp = [leg_tp(e, j) for j in range(a)]
        ts = tuple(t for t, _ in tp)
        J = [j for j in range(a) if 2 * ts[j] < lam[j]]
        return ts, J, tuple(tp[j][1] for j in J)

    def build(ts, J, layer, p):
        if layer == 1:
            h = [2 * ts[j] for j in range(a)]
            for j, pj in zip(J, p):
                h[j] += pj
            return (1, tuple(h))
        x = [fromtpos(ts[j], 0) for j in range(a)]
        for j, pj in zip(J, p):
            x[j] = fromtpos(ts[j], pj)
        return (2, tuple(x))

    corner = [(l, 0) for l in lam]

    def Zj(e):        # e in Z: the leg j0 (None for the two corner elements)
        if e[0] == 1:
            js = [j for j in range(a) if e[1][j] != lam[j]]
        else:
            js = [j for j in range(a) if e[1][j] != (lam[j], 0)]
        return js[0] if js else None

    def up(e):
        k = rank2(e)
        if e[0] == "B":
            return (1, (0,) * a)
        ts, J, p = box(e)
        if allev and len(J) <= 1:                         # the corner Z (n5:esquina)
            j0 = Zj(e)
            if j0 is None:
                return (2, tuple(corner))
            l = lam[j0]
            x = list(e[1]) if e[0] == 2 else None
            if k == K - 1:
                u, v = x[j0]
                x[j0] = (u, v + 1)
                return (2, tuple(x))
            if k == K - 2:
                if e[0] == 1:
                    if j0 == 0:
                        return (1, tuple(lam))
                    x = corner[:]
                    x[j0] = (l - 1, 0)
                    return (2, tuple(x))
                u, v = x[j0]
                if v >= 1 or j0 == 0:
                    x[j0] = (u + 1, v)
                else:
                    x[0] = (lam[0], 1)                    # exit into the box E_{t(j0)}
                return (2, tuple(x))
            n = l + 1
            UV = (e[1][j0] + 1, 0) if e[0] == 1 else (x[j0][0] + 1, x[j0][1] + 1)
            U2, V2 = diag_succ_L2(n)[UV]
            if V2 == 0:
                h = list(lam)
                h[j0] = U2 - 1
                return (1, tuple(h))
            x = corner[:]
            x[j0] = (U2 - 1, V2 - 1)
            return (2, tuple(x))
        ns = tuple(2 * lam[j] - 4 * ts[j] for j in J)
        if (allev and J[0] == 0 and len(J) == 2 and ns == (4, 4) and e[0] == 2 and sum(p) == 2
                and all(2 * ts[j] == lam[j] for j in range(a) if j not in J)):
            q = {(2, 0): (2, 1), (1, 1): (1, 2), (0, 2): (0, 3)}[p]   # avoid (3,0)
            return build(ts, J, 2, q)
        layer, q = box_up(ns, e[0], p)
        return build(ts, J, layer, q)

    def down(e):
        ts, J, p = box(e)
        if allev and len(J) <= 1:
            j0 = Zj(e)
            u, v = e[1][j0]
            x = list(e[1])
            if rank2(e) == K + 1:
                x[j0] = (u - 1, v)
            else:
                t, pp = tpos(u, v)
                x[j0] = fromtpos(t, pp - 1)
            return (2, tuple(x))
        ns = tuple(2 * lam[j] - 4 * ts[j] for j in J)
        return build(ts, J, 2, SP_box(ns)[1][p])
    return K, up, down


def verify2(lam):
    K, up, down = matchings2(lam)
    by = {}
    for e in elements2(lam):
        by.setdefault(rank2(e), []).append(e)
    top = max(by)
    for k in range(top):
        if k < K:
            src = by[k]
            img = [up(e) for e in src]
            if not all(covers2(e, f) for e, f in zip(src, img)):
                return None
        else:
            src = by[k + 1]
            img = [down(e) for e in src]
            if not all(covers2(f, e) for e, f in zip(src, img)):
                return None
        if len(set(img)) != len(img):
            return None
    c = [len(by[k]) for k in range(top + 1)]
    return c[K] if max(c) == c[K] else None


def width_formula(lam):
    p = [1]
    for l in lam:
        p = pmul(p, gauss(l + 2, 2))
    return p[sum(lam)]


def partitions(N, maxpart=None):
    """partitions of N as non-increasing tuples."""
    if maxpart is None:
        maxpart = N
    if N == 0:
        yield ()
        return
    for p in range(min(N, maxpart), 0, -1):
        for rest in partitions(N - p, p):
            yield (p,) + rest


def size2(lam):
    s1 = s2 = 1
    for l in lam:
        s1 *= l + 1
        s2 *= (l + 1) * (l + 2) // 2
    return 1 + s1 + s2


def check_theorem2():
    LIMIT2, LIMEQ = (40000, 10 ** 6) if BIG else (5000, 10 ** 5)
    print(f"4. n5:L2arana: the matchings of the proof, every spider with a >= 2, #odd legs != 1, "
          f"<= {LIMIT2} elements, and equal legs with <= {LIMEQ} elements")
    n, eq = 0, []
    for l in range(1, 40):
        for a in range(2, 40):
            if size2((l,) * a) > LIMEQ:
                break
            if size2((l,) * a) > LIMIT2:
                w = verify2((l,) * a)
                check(w is not None and w == width_formula((l,) * a), f"theorem m=2 {(l,) * a}")
                eq.append((l, a, w))
                n += 1
    for N in range(2, 60):
        found = False
        for lam in partitions(N):
            a = len(lam)
            if a < 2 or sum(l % 2 for l in lam) == 1 or size2(lam) > LIMIT2:
                continue
            found = True
            w = verify2(lam)
            check(w is not None and w == width_formula(lam), f"theorem m=2 {lam}")
            n += 1
            if len(set(lam)) == 1:
                eq.append((lam[0], a, w))
        if not found:
            break
    print(f"   {n} spiders ok; equal legs reach (l, a) = " + ", ".join(f"({l},{max(b for k, b, _ in eq if k == l)})" for l in sorted({k for k, _, _ in eq})))


# ------------------------------------- 5. symmetrized order-matchings (S_a) ---

class Dinic:
    def __init__(self, n):
        self.g = [[] for _ in range(n)]

    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])

    def maxflow(self, s, t):
        flow, g = 0, self.g
        while True:
            lv = [-1] * len(g)
            lv[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, c, _ in g[u]:
                    if c > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1
                        q.append(v)
            if lv[t] < 0:
                return flow
            it = [0] * len(g)

            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(g[u]):
                    e = g[u][it[u]]
                    if e[1] > 0 and lv[e[0]] == lv[u] + 1:
                        d = dfs(e[0], min(f, e[1]))
                        if d:
                            e[1] -= d
                            g[e[0]][e[2]][1] += d
                            return d
                    it[u] += 1
                return 0
            while True:
                f = dfs(s, 1 << 62)
                if not f:
                    break
                flow += f


def saturates(src, tgt, nbrs):
    """lema:simetrizacion: is there a flow saturating the supplies src (orbit sizes) into the
    capacities tgt along the arcs nbrs?"""
    ids = {k: i for i, k in enumerate(src)}
    tid = {k: len(src) + i for i, k in enumerate(tgt)}
    s, t = len(src) + len(tgt), len(src) + len(tgt) + 1
    D = Dinic(t + 1)
    tot = sum(src.values())
    for k, w in src.items():
        D.add(s, ids[k], w)
        for k2 in nbrs(k):
            if k2 in tid:
                D.add(ids[k], tid[k2], tot)
    for k, w in tgt.items():
        D.add(tid[k], t, w)
    return D.maxflow(s, t) == tot


def multi(ns):
    r = factorial(sum(ns))
    for n in ns:
        r //= factorial(n)
    return r


def comps(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for c in comps(n - i, k - 1):
            yield (i,) + c


def sym_check(m, l, a):
    """(L_m, Sp_{a,l}) on S_a-orbits: rank-unimodal and order-matchings toward the first
    largest level?  Returns (ok, peak, K(m), width)."""
    lam_r = [Lam(l, r) for r in range(m + 1)]
    idx = [{x: i for i, x in enumerate(Lr)} for Lr in lam_r]
    rk = [[sum(x) for x in Lr] for Lr in lam_r]
    upl = [[[idx[r][x[:i] + (x[i] + 1,) + x[i + 1:]] for i in range(l) if x[i] < r and (i == 0 or x[i - 1] > x[i])]
            for x in lam_r[r]] for r in range(m + 1)]
    cp = [[idx[r + 1][x] for x in lam_r[r]] for r in range(m)]
    levels = {}
    for r in range(m + 1):
        for n in comps(a, len(lam_r[r])):
            k = r + sum(c * rk[r][i] for i, c in enumerate(n) if c)
            levels.setdefault(k, {})[(r, n)] = multi(n)

    def nb_up(key):
        r, n = key
        out = []
        for i, c in enumerate(n):
            if c:
                for j in upl[r][i]:
                    nn = list(n)
                    nn[i] -= 1
                    nn[j] += 1
                    out.append((r, tuple(nn)))
        if r < m:
            nn = [0] * len(lam_r[r + 1])
            for i, c in enumerate(n):
                nn[cp[r][i]] += c
            out.append((r + 1, tuple(nn)))
        return out
    top = max(levels)
    c = [sum(levels[k].values()) for k in range(top + 1)]
    j = c.index(max(c))
    down = {}
    for k in range(j, top):
        for key in levels[k]:
            for f in nb_up(key):
                down.setdefault(f, []).append(key)
    ok = all(saturates(levels[k], levels[k + 1], nb_up) for k in range(j))
    ok = ok and all(saturates(levels[k + 1], levels[k], lambda x: down.get(x, ())) for k in range(j, top))
    Km = -(-(m * (l * a + 2) - 1) // 2)
    return ok, j, Km, c[j], [k for k in range(top + 1) if c[k] == c[j]]


def check_symmetrized():
    print("5. symmetrized order-matchings for (L_m, Sp_{a,l}) (S_a-orbits, exact max-flow)")
    if BIG:
        ranges = {(2, 2): 30, (2, 3): 12, (2, 4): 9, (2, 5): 7, (2, 6): 6, (3, 2): 13, (3, 3): 7,
                  (3, 4): 5, (4, 2): 9, (4, 3): 5, (4, 4): 4, (5, 2): 7, (5, 3): 4, (6, 2): 6, (7, 2): 4}
    else:
        ranges = {(2, 2): 18, (2, 3): 9, (2, 4): 6, (2, 5): 5, (2, 6): 4, (3, 2): 9, (3, 3): 5,
                  (3, 4): 3, (4, 2): 6, (4, 3): 3, (4, 4): 2, (5, 2): 5, (6, 2): 4}
    for (m, l), A in ranges.items():
        res = []
        for a in range(1, A + 1):
            ok, j, Km, w, peaks = sym_check(m, l, a)
            check(ok, f"sym (L_{m}, Sp_{{{a},{l}}})")
            if m == 2 and a >= 2:
                check(j == Km and w == width_formula((l,) * a), f"sym width m=2 l={l} a={a}")
            res.append(f"{a}:{'K' if Km in peaks else 'K' + str(peaks[0] - Km)}")
        print(f"   m={m} l={l} a<={A}: ok; largest level vs K(m): " + " ".join(res))


# ------------------------------------------------- 6. one odd leg (m = 2) ---

def hk_saturates(src, adj):
    """Augmenting paths (iterative DFS): does the bipartite graph src -> adj[src] saturate src?"""
    match = {}
    for root in src:
        seen = set()
        stack = [(root, iter(adj[root]))]
        path = []
        found = False
        while stack and not found:
            u, it = stack[-1]
            for v in it:
                if v in seen:
                    continue
                seen.add(v)
                if v not in match:
                    path.append((u, v))
                    found = True
                    break
                path.append((u, v))
                stack.append((match[v], iter(adj[match[v]])))
                break
            else:
                stack.pop()
                if path:
                    path.pop()
        if not found:
            return False
        for u, v in path:
            match[v] = u
    return True


def ups2(e, lam):
    """upper covers in the model of (L_2, Sp(lam))."""
    a = len(lam)
    if e[0] == "B":
        return [(1, (0,) * a)]
    out = []
    if e[0] == 1:
        h = e[1]
        out.append((2, tuple((x, 0) for x in h)))
        out += [(1, h[:j] + (h[j] + 1,) + h[j + 1:]) for j in range(a) if h[j] < lam[j]]
        return out
    x = e[1]
    for j, (u, v) in enumerate(x):
        if u < lam[j]:
            out.append((2, x[:j] + ((u + 1, v),) + x[j + 1:]))
        if v < u:
            out.append((2, x[:j] + ((u, v + 1),) + x[j + 1:]))
    return out


def check_one_odd():
    NV = 15 if BIG else 13
    print(f"6. spiders with exactly one odd leg, (L_2, Sp(lam)) with <= {NV} vertices (direct matchings)")
    stats = {"K-1": 0, "K": 0, "both": 0}
    n = 0
    for N in range(2, NV):
        for lam in partitions(N):
                if len(lam) < 2 or sum(l % 2 for l in lam) != 1:
                    continue
                E = elements2(lam)
                by = {}
                for e in E:
                    by.setdefault(rank2(e), []).append(e)
                top = max(by)
                c = [len(by[k]) for k in range(top + 1)]
                j = c.index(max(c))
                K = sum(lam) + 2
                ok = all(c[k] <= c[k + 1] for k in range(j)) and all(c[k] >= c[k + 1] for k in range(j, top))
                upn = {e: ups2(e, lam) for e in E}
                dn = {}
                for e, fs in upn.items():
                    for f in fs:
                        dn.setdefault(f, []).append(e)
                ok = ok and all(hk_saturates(by[k], upn) for k in range(j))
                ok = ok and all(hk_saturates(by[k + 1], dn) for k in range(j, top))
                check(ok, f"one odd leg {lam}")
                peaks = [k for k in range(top + 1) if c[k] == c[j]]
                stats["both" if K in peaks and K - 1 in peaks else "K" if K in peaks else "K-1"] += 1
                n += 1
    print(f"   {n} spiders, all Sperner (order-matchings toward the first largest level); "
          f"largest level at K-1 only / K only / both: {stats['K-1']} / {stats['K']} / {stats['both']}")
    # n5:imparuno (ii)-(iv) on the rank numbers
    def levels(lam):
        Bp, Qp = [1], [1]
        for l in lam:
            Bp, Qp = pmul(Bp, [1] * (l + 1)), pmul(Qp, gauss(l + 2, 2))
        c = [0] * (2 * sum(lam) + 3)
        c[0] = 1
        for i, x in enumerate(Bp):
            c[1 + i] += x
        for i, x in enumerate(Qp):
            c[2 + i] += x
        return c, Qp
    two = 0
    for p in range(1, 60):
        for q in range(1, p + 1):
            if (p + q) % 2:
                c, Qp = levels((p, q))
                check(Qp[p + q] == Qp[p + q - 1] and c[p + q + 1] == c[p + q + 2] + 1, f"two legs {p},{q}")
                two += 1
    cnt = [0, 0, 0]
    for N in range(3, 25):
        for lam in partitions(N):
            if len(lam) >= 3 and sum(l % 2 for l in lam) == 1:
                c, Qp = levels(lam)
                K = N + 2
                check(c[K - 1] - c[K] == 1 - (Qp[N] - Qp[N - 1]), f"formula {lam}")
                cnt[(Qp[N] > Qp[N - 1]) + (Qp[N] > Qp[N - 1] + 1)] += 1
    check(cnt[0] == 0, "a >= 3: |Q_mid| > |Q_mid-1|")
    print(f"   two legs (p,q < 60, p+q odd: {two} pairs): |Q_{{p+q}}| = |Q_{{p+q-1}}|, N_(K-1) = N_K + 1; "
          f"a >= 3, |lam| <= 24: |Q_mid| - |Q_mid-1| = 1 / >= 2 in {cnt[1]} / {cnt[2]} spiders (never 0)")


def main():
    t0 = time.time()
    check_coordinates()
    check_diag()
    check_trinomial_boxes()
    check_theorem2()
    check_symmetrized()
    check_one_odd()
    print(f"time {time.time() - t0:.1f}s")
    if FAIL:
        print(f"{len(FAIL)} FAILURES")
        sys.exit(1)
    print("all spiders checks passed")


if __name__ == "__main__":
    main()
