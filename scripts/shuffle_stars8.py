"""(L_6, St_a) for every a: cuts for the two top layers, the weighted displacement, the refined
long cascade, the slack of [0,6]^a, and the computed cases (wip/round19/m6/m6.tex; companion of
shuffle_stars7.py, whose criterion and max-flow code it uses).  Stdlib only.

Notation (as in shuffle_stars6/7.py): R = [0,m]^a, Q = [0,m-1]^a, t = m-1, u = m-2, v = m-3;
c_d = |R_d|, s = (c_e - c_{e-1})/c_e; the band of m is floor((m-1)a/2) <= e <= floor(ma/2);
D_m(a,e) is the two-top-layer statement.  For y in Q, tau(y) = (n_t, n_u, n_v)(y) (the triple) and
l(y) = a - n_t - n_u - n_v (the low coordinates, <= m-4).  Here m = 6.

Results checked here (default run about 4 min; exit code 1 on any failure):
  1. the cut lemma (lema:cortesm) on vectors: injections of D_m(a,e) assembled from the slices
     (D_m(a-1,e-c), c <= m-2; the free statement at e-m+1; the top slice), for small (m,a,e);
  2. the weighted displacement (lema:ponderado): the triple bounds for w and for the loads of the
     layer m-1 against the exact per-vector values, on vectors (a = 6) and on S_a-types with a
     certificate of part 3 (every w <= 1, every load <= 1, outflows exact);
  3. the superior values of a (top 3a-2, 3a-1, 3a; bottom floor(5a/2) and, for a odd, +1), for
     18 <= a <= 455: the criterion of shuffle_stars7 (teo:cascadalarga, hard threshold or
     profile), or the refined family (lema:familiasref) with the weighted displacement and a greedy
     profile (teo:cascadamod), exact; the pairs where both fail (all with a <= 52);
  4. the slack of [0,6]^a (lema:analitica6): a s >= 0.115 at e = 3a for a >= 300, every constant
     in exact rational arithmetic; the exact value for 300 <= a <= AS; the covering N >= 19 of
     corol:criterio6todo and its arithmetic;
  5. D_6 by symmetrized max-flow: the whole band for a = 17; the failures of part 3 for a <= AMF
     (default a <= 24; --big: all, a <= 52);
  6. conj:Dm for m = 6, a <= 16 (D_6 fails on the band, N_K not largest); (L_6, St_a) Sperner for
     a = 15, 16 (order-matchings); rank numbers of M_{6,a} for a <= 150 (unimodal, N_K the unique
     largest level for 17 <= a <= 150; width).
Flags: --big (all max-flows of part 5, AS = 1000; about 10 minutes).
"""
import math
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_stars import kuhn  # noqa: E402
from shuffle_stars2 import types  # noqa: E402
from shuffle_stars6 import crow, rows, band, D_sym, D_direct, Kof, compress, cube, ups, mulrow  # noqa: E402
from shuffle_stars7 import up, slack, cascade_scalar, criterion, exp_neg_up, cos_up, cos_lo  # noqa: E402

FAIL = []
M6 = 6


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


def superior(a):
    """the superior values of the band of 6 (not reached by lema:cortesm)."""
    lo = 5 * a // 2
    bottom = [lo] if a % 2 == 0 else [lo, lo + 1]
    return bottom + [3 * a - 2, 3 * a - 1, 3 * a]


# ------------------------------------------------- the refined family (lema:familiasref) ---

def family_ref(phi, s, nmax, Kmax=80):
    """lema:familiasref (i): L_1(n) = (phi(n+1)/(n+1) - s)^+/(1-s); A_k = max(L_k(n), L_k(n+1));
    stop (P_k = A_k) if (k+1) A_k(n+1)/(n+1) <= s for all n; else P_k = A_k/(1-A_k) and
    L_{k+1}(n) = (1 - 1/(1 - s + (k+1) P_k(n+1)/(n+1)))^+, with L_{k+1}(n-1) <= A_k(n).  phi is a
    list of exact values phi(0..); s a lower bound of the slack.  Dyadic outward rounding.
    Returns the number of strata K or None."""
    Z = Fr(0)
    ph = lambda n: Fr(phi[n]) if n < len(phi) else Fr(1)
    L = [up(max(Z, ph(n + 1) / (n + 1) - s) / (1 - s)) for n in range(nmax + 1)] + [Z, Z]
    for k in range(1, Kmax):
        if L[0] > 0 or L[1] > 0:
            return None
        A = [max(L[n], L[n + 1]) for n in range(nmax + 1)] + [Z, Z]
        if max(A) == 0:
            return k
        if max(A) >= 1:
            return None
        E = [up((k + 1) * A[n + 1] / (n + 1)) for n in range(nmax + 1)]
        if max(E) <= s:
            return k + 1
        P = [up(x / (1 - x)) for x in A]
        Ln = [Z] * (nmax + 3)
        for n in range(nmax + 1):
            En = up((k + 1) * P[n + 1] / (n + 1))
            if En > s:
                Ln[n] = up(1 - 1 / (1 - s + En))
        if any(Ln[n - 1] > A[n] for n in range(1, nmax + 1)):
            return None
        L = Ln
    return None


# ---------------------------------------- the weighted displacement (lema:ponderado) ---

class Weighted:
    """The triple bounds of lema:ponderado for m = 6 (t, u, v = 5, 4, 3; low = 0, 1, 2) at (a, e)
    with weights (rho, eps) in step 1 (per u-, v-, low coordinate: rho, 1, eps) and (rho2, eps2)
    in step 2 (the same in the layer m-1; only u-coordinates if the vector has no t).  For a
    triple x = (q, p, o) at level e: w(x) <= delta(q-1) A(x) + delta(q) B(x); for a triple x' at
    level e+1 (q' >= 1): load <= C2 delta(q'-2) + C1 delta(q'-1) + C0 delta(q')."""

    def __init__(self, a, e, rho, eps, rho2, eps2, num=float):
        self.a, self.e, self.num = a, e, num
        self.rho, self.eps, self.rho2, self.eps2 = [num(x) for x in (rho, eps, rho2, eps2)]
        self.cache = {}

    def trip(self, d, q):
        """realized triples (p, o, l, R) with n_t = q at level d (low coordinates in [0, 2])."""
        key = (d, q)
        if key not in self.cache:
            a, out = self.a, []
            for p in range(a - q + 1):
                for o in range(a - q - p + 1):
                    l, R = a - q - p - o, d - 5 * q - 4 * p - 3 * o
                    if 0 <= R <= 2 * l:
                        out.append((p, o, l, R))
            self.cache[key] = out
        return self.cache[key]

    def src_ok(self, n):
        """(W0): every source with n_t = n has Delta > 0."""
        return all(self.rho * p + o + self.eps * l > 0 for (p, o, l, R) in self.trip(self.e - 1, n))

    def AB(self, q):
        """{(p, o): (A, B, Delta')} on the triples with n_t = q at level e."""
        key = ("AB", q)
        if key in self.cache:
            return self.cache[key]
        rho, eps, rho2, eps2, z = self.rho, self.eps, self.rho2, self.eps2, self.num(0)
        out = {}
        for (p, o, l, R) in self.trip(self.e, q):
            A = q * rho / (rho * (p + 1) + o + eps * l) if q else z
            B = p / (rho * (p - 1) + o + 1 + eps * l) if p else z
            if eps and o:
                B += o * eps / (rho * p + o - 1 + eps * (l + 1))
            k = min(l, R)
            if eps and k:
                B += k * eps / (rho * p + o + eps * l)
            Dp = rho2 * p + ((o + eps2 * l) if q else 0)
            out[(p, o)] = (A, B, Dp)
        self.cache[key] = out
        return out

    def C(self, q):
        """[(C2, C1, C0)] on the triples with n_t = q >= 1 at level e+1."""
        key = ("C", q)
        if key in self.cache:
            return self.cache[key]
        rho2, eps2, z = self.rho2, self.eps2, self.num(0)
        Tm, T0 = self.AB(q - 1), self.AB(q)
        out = []
        for (p, o, l, R) in self.trip(self.e + 1, q):
            c2 = c1 = c0 = z
            for (src, cnt, kap, slot) in (((q - 1, p + 1, o), q, rho2, -1), ((q, p - 1, o + 1), p, 1, 0),
                                          ((q, p, o - 1), o, eps2, 0), ((q, p, o), min(l, R), eps2, 0)):
                if not cnt or not kap:
                    continue
                T = Tm if slot < 0 else T0
                ab = T.get((src[1], src[2]))
                if ab is None:
                    continue
                A, B, Dp = ab
                if not Dp:          # then w = 0 there (enforced through AB)
                    continue
                f = cnt * kap / Dp
                if slot < 0:
                    c2, c1 = c2 + f * A, c1 + f * B
                else:
                    c1, c0 = c1 + f * A, c0 + f * B
            out.append((c2, c1, c0))
        self.cache[key] = out
        return out

    def greedy(self, nmax, bits=12, margin=1e-9):
        """delta(0), delta(1), ... maximal in this order (dyadic, denominator 2^bits) subject to
        (W0)-(W3) with delta(n+1) = 0; floating point with a margin (exactness: verify())."""
        d = []
        dl = lambda n: d[n] if 0 <= n < len(d) else 0.0
        cap = 1 - margin
        for n in range(nmax + 1):
            if not self.src_ok(n):
                b = 0.0
            else:
                b = 1.0
                for (A, B, Dp) in self.AB(n).values():
                    if B > 0:
                        b = min(b, (cap - dl(n - 1) * A) / B)
                        if not Dp:
                            b = 0.0
                for (A, B, Dp) in self.AB(n + 1).values():
                    if A > 0:
                        b = min(b, cap / A)
                        if not Dp:
                            b = 0.0
                for (c2, c1, c0) in (self.C(n) if n >= 1 else []):
                    if c0 > 0:
                        b = min(b, (cap - c2 * dl(n - 2) - c1 * dl(n - 1)) / c0)
                for (c2, c1, c0) in self.C(n + 1):
                    if c1 > 0:
                        b = min(b, (cap - c2 * dl(n - 1)) / c1)
                for (c2, c1, c0) in self.C(n + 2):
                    if c2 > 0:
                        b = min(b, cap / c2)
            if b < 0:
                return None
            if n == 0 and b < 1:
                return None
            d.append(1.0 if b >= 1 else math.floor(b * (1 << bits)) / (1 << bits))
            if n >= 2 and d[-1] == 0 and d[-2] == 0:
                break
        while d and d[-1] == 0:
            d.pop()
        return [Fr(x) for x in d]


def _float_reject(a, e, combo, delta):
    """True if (W0)-(W3) visibly fail in floating point (by more than 1e-9), else False."""
    W = Weighted(a, e, *combo)
    nmax = len(delta)
    df = [float(x) for x in delta]
    dl = lambda n: df[n] if 0 <= n < nmax else 0.0
    if delta[0] != 1 or any(delta[n] > 0 and not W.src_ok(n) for n in range(nmax)):
        return True
    for q in range(nmax + 1):
        for (A, B, Dp) in W.AB(q).values():
            v = dl(q - 1) * A + dl(q) * B
            if v > 1 + 1e-9 or (v > 1e-9 and not Dp):
                return True
    for q in range(1, nmax + 2):
        for (c2, c1, c0) in W.C(q):
            if c2 * dl(q - 2) + c1 * dl(q - 1) + c0 * dl(q) > 1 + 1e-9:
                return True
    return False


def verify_weighted(a, e, combo, delta):
    """exact check of (W0)-(W3) for the dyadic profile delta (delta(n) = 0 beyond the list),
    in rational arithmetic (fractions.Fraction).  A quick floating-point pass only rejects (a value
    above 1 + 1e-9 cannot be exactly <= 1); acceptance is always by the exact computation."""
    if _float_reject(a, e, combo, delta):
        return False
    X = Weighted(a, e, *[Fr(x) for x in combo], num=Fr)
    nmax = len(delta)
    dlx = lambda n: delta[n] if 0 <= n < nmax else Fr(0)
    if delta[0] != 1:
        return False
    for n in range(nmax):
        if delta[n] > 0 and not X.src_ok(n):
            return False
    for q in range(nmax + 1):
        for (p, o), (A, B, Dp) in X.AB(q).items():
            v = dlx(q - 1) * A + dlx(q) * B
            if v > 0 and not Dp:
                return False
            if v > 1:
                return False
    for q in range(1, nmax + 2):
        for (c2, c1, c0) in X.C(q):
            if c2 * dlx(q - 2) + c1 * dlx(q - 1) + c0 * dlx(q) > 1:
                return False
    return True


COMBOS = [(2, 0, 1, Fr(1, 2)), (2, 0, 3, Fr(1, 8)), (2, 0, 2, Fr(1, 4)), (3, 0, 1, Fr(1, 2)),
          (4, 0, 2, 0), (2, 0, 3, Fr(1, 2))]          # (rho, eps, rho', eps')


def weighted_criterion(a, e, s, combos=COMBOS):
    """teo:cascadamod with lema:familiasref and lema:ponderado: returns (combo, delta, K) or None.
    First a hard threshold (the smallest N for which the refined family closes), then the greedy
    profile."""
    N = 3
    hard = lambda N: [Fr(0)] + [Fr(int(n >= N)) for n in range(1, a + 2)]
    while N < a and family_ref(hard(N), s, a) is None:
        N += 1
    for combo in combos[:2]:
        if verify_weighted(a, e, combo, [Fr(1)] * N):
            return combo, [Fr(1)] * N, family_ref(hard(N), s, a)
    for combo in combos:
        W = Weighted(a, e, *combo)
        delta = W.greedy(min(a, 60))
        if delta is None:
            continue
        phi = [Fr(0)] + [1 - (delta[n] if n < len(delta) else Fr(0)) for n in range(1, a + 2)]
        K = family_ref(phi, s, a)
        if K and verify_weighted(a, e, combo, delta):
            return combo, delta, K
    return None


# ------------------------------------------------------------- 1. the cut lemma ---

def inj_direct(r, a, d):
    """an injection [0,r]^a_d -> [0,r]^a_{d+1} along covers (Kuhn), or None."""
    S, T = cube(r, a, d), cube(r, a, d + 1)
    pos = {v: i for i, v in enumerate(T)}
    ok, mL = kuhn(len(S), [[pos[z] for z in ups(x, r) if z in pos] for x in S], len(T))
    return {x: T[v] for x, v in zip(S, mL)} if ok else None


def free_direct(m, a, e):
    """the free statement (lema:cortesm): D_m(a,e) without the condition on the layer m-1."""
    src = [(m - 1, x) for x in cube(m - 1, a, e)] + [(m, y) for y in cube(m, a, e - 1)]
    tgt = [(m - 1, x) for x in cube(m - 1, a, e + 1)] + [(m, z) for z in cube(m, a, e)]
    pos = {v: i for i, v in enumerate(tgt)}
    nb = lambda p: [pos[q] for q in [(p[0], z) for z in ups(p[1], p[0])] +
                    ([(m, p[1])] if p[0] == m - 1 else []) if q in pos]
    ok, mL = kuhn(len(src), [nb(p) for p in src], len(tgt))
    return {p: tgt[v] for p, v in zip(src, mL)} if ok else None


def part1():
    t0 = time.time()
    done = []
    for (m, a) in [(4, 5), (4, 6), (5, 4), (5, 5), (6, 3)]:
        for e in band(m, a + 1):
            sl = []
            for c in range(m - 1):
                ok, f = D_direct(m, a, e - c)
                sl.append(f if ok else None)
            sl.append(free_direct(m, a, e - m + 1))
            sl.append(inj_direct(m, a, e - 1 - m))
            if any(f is None for f in sl):
                continue
            # assemble on vectors of length a+1 (last coordinate c)
            src = [(m - 1, x) for x in cube(m - 1, a + 1, e)] + [(m, y) for y in cube(m, a + 1, e - 1)]
            img = {}
            for (r, x) in src:
                c, xp = x[-1], x[:-1]
                if c <= m - 1:
                    r2, z = sl[c][(r, xp)]
                else:
                    r2, z = m, sl[m][xp]
                img[(r, x)] = (r2, z + (c,))
            okk = len(set(img.values())) == len(img)
            for (r, x), (r2, z) in img.items():
                cov = (r2 == r and sum(z) == sum(x) + 1 and all(i <= j for i, j in zip(x, z))) or \
                      (r2 == r + 1 and z == x)
                okk &= cov and max(z) <= r2 and (r2 == m or m - 1 in z)
            check(okk, "cut lemma (m,a,e) = (%d,%d,%d)" % (m, a + 1, e))
            done.append((m, a + 1, e))
    print("   lema:cortesm on vectors: D_m(a,e) assembled from its slices and verified (injective, "
          "along covers, images of the layer m-1 with a coordinate m-1) at (m,a,e) = %s   [%.0f s]"
          % (", ".join("(%d,%d,%d)" % t for t in done), time.time() - t0))
    return done


# ------------------------------------------------- 2. the weighted displacement ---

def kappa(val, rho, eps, has_t=True):
    """weight of raising a coordinate of value val (m = 6)."""
    if val == 4:
        return rho
    if not has_t:
        return 0
    return 1 if val == 3 else eps


def triple(x):
    return (x.count(5), x.count(4), x.count(3))


def displacement_vectors(a, e, combo, delta):
    """exact per-vector step 1 (w) and step 2 (loads in Q_{e+1}) of lema:ponderado."""
    rho, eps, rho2, eps2 = [Fr(x) for x in combo]
    dl = lambda n: delta[n] if n < len(delta) else Fr(0)
    w = {}
    for y in cube(5, a, e - 1):
        d = dl(y.count(5))
        if not d:
            continue
        Del = sum(kappa(v, rho, eps) for v in y if v <= 4)
        if not Del:                 # excluded by (W0) in the criterion
            continue
        for j, v in enumerate(y):
            if v <= 4:
                x = y[:j] + (v + 1,) + y[j + 1:]
                w[x] = w.get(x, 0) + d * kappa(v, rho, eps) / Del
    load = {}
    for x, wx in w.items():
        ht = 5 in x
        Dp = sum(kappa(v, rho2, eps2, ht) for v in x if v <= 4)
        if not Dp:                  # excluded by (W2) in the criterion
            continue
        for j, v in enumerate(x):
            k = kappa(v, rho2, eps2, ht) if v <= 4 else 0
            if k:
                z = x[:j] + (v + 1,) + x[j + 1:]
                load[z] = load.get(z, 0) + wx * k / Dp
    return w, load


def displacement_types(a, e, combo, delta):
    """the same on S_a-types of [0,5]^a (per-vector values; exact)."""
    rho, eps, rho2, eps2 = [Fr(x) for x in combo]
    dl = lambda n: delta[n] if n < len(delta) else Fr(0)
    w, out1 = {}, Fr(0)
    for y in types(a, e - 1, 5):
        d = dl(y[5])
        if not d:
            continue
        Del = sum(y[v] * kappa(v, rho, eps) for v in range(5))
        for v in range(5):
            if y[v] and kappa(v, rho, eps):
                x = tuple(y[i] - (i == v) + (i == v + 1) for i in range(6))
                # each x of type x has x[v+1] lower covers of type y
                w[x] = w.get(x, 0) + x[v + 1] * d * kappa(v, rho, eps) / Del
    load = {}
    for x, wx in w.items():
        ht = x[5] > 0
        Dp = sum(x[v] * kappa(v, rho2, eps2, ht) for v in range(5))
        for v in range(5):
            k = kappa(v, rho2, eps2, ht)
            if x[v] and k:
                z = tuple(x[i] - (i == v) + (i == v + 1) for i in range(6))
                load[z] = load.get(z, 0) + z[v + 1] * wx * k / Dp
    return w, load


def bound_w(W, x3, delta):
    q, p, o = x3
    dl = lambda n: delta[n] if 0 <= n < len(delta) else Fr(0)
    A, B, Dp = W.AB(q)[(p, o)]
    return dl(q - 1) * A + dl(q) * B


def bound_load(W, z3, delta):
    q, p, o = z3
    dl = lambda n: delta[n] if 0 <= n < len(delta) else Fr(0)
    trip = W.trip(W.e + 1, q)
    i = [k for k, t in enumerate(trip) if t[:2] == (p, o)][0]
    c2, c1, c0 = W.C(q)[i]
    return c2 * dl(q - 2) + c1 * dl(q - 1) + c0 * dl(q)


def part2(cert):
    t0 = time.time()
    # (a) the triple bounds against vectors, a = 6, arbitrary profiles and weights
    a, n = 6, 0
    for e in (15, 16, 17, 18, 20):
        for combo in [(2, 0, 1, Fr(1, 2)), (3, Fr(1, 4), 2, Fr(1, 3)), (1, 1, 1, 1)]:
            delta = [Fr(1), Fr(1), Fr(3, 4), Fr(1, 2), Fr(1, 3), Fr(1, 5)]
            W = Weighted(a, e, *[Fr(x) for x in combo], num=Fr)
            w, load = displacement_vectors(a, e, combo, delta)
            for x, v in w.items():
                check(v <= bound_w(W, triple(x), delta), "w bound %s" % (x,))
            for z, v in load.items():
                check(5 in z and v <= bound_load(W, triple(z), delta), "load bound %s" % (z,))
            n += len(w) + len(load)
    # (b) a certificate of part 3 on S_a-types: w <= 1, loads <= 1
    (a, e), (combo, delta, K) = cert
    W = Weighted(a, e, *[Fr(x) for x in combo], num=Fr)
    w, load = displacement_types(a, e, combo, delta)
    check(max(w.values()) <= 1 and max(load.values()) <= 1, "certificate on types")
    check(all(v <= bound_w(W, (x[5], x[4], x[3]), delta) for x, v in w.items()) and
          all(v <= bound_load(W, (z[5], z[4], z[3]), delta) for z, v in load.items()),
          "bounds on types")
    print("   lema:ponderado: the triple bounds dominate the exact per-vector w and loads (%d values; "
          "a = 6, three weight choices, five levels); the certificate at (a,e) = (%d,%d) (weights %s,"
          " %d values of delta, K = %d) on S_a-types: max w = %.4f, max load = %.4f   [%.0f s]"
          % (n, a, e, tuple(str(x) for x in combo), len(delta), K, float(max(w.values())),
             float(max(load.values())), time.time() - t0))


# ---------------------------------------------------- 3. the superior values ---

def old_criterion(a, e, c, Ntop):
    """the criterion of shuffle_stars7 (teo:cascadalarga with lema:familias: a hard threshold, or
    the greedy profile, here for every a)."""
    r = criterion(6, a, e, c, Ntop=Ntop)
    if r is None and a > 160:
        from shuffle_stars7 import greedy_profile, family, sig_of, omegas, disp_ok
        s = slack(c, e)
        for nu in range(0, a):
            delta = greedy_profile(6, a, e, nu, a)
            if delta is None:
                continue
            fam = family(sig_of(delta, a), s, a)
            if fam:
                check(disp_ok(a, *omegas(6, a, e, nu, delta, a)), "profile (D) a=%d e=%d" % (a, e))
                return ('P', nu, fam[0])
    return r


def part3(A_hi=455):
    """the criterion at the superior values of a, 18 <= a <= A_hi."""
    t0 = time.time()
    unc, stats, cert = {}, {'old': 0, 'weighted': 0}, None
    for a, c in rows(6, A_hi):
        if a < 18:
            continue
        N = 3
        while a >= 97 and cascade_scalar(N, slack(c, 3 * a)) is None:
            N += 1
        for e in superior(a):
            r = None
            if a >= 97:
                r = old_criterion(a, e, c, N)
                if r:
                    stats['old'] += 1
            else:
                r = weighted_criterion(a, e, slack(c, e))
                if r:
                    stats['weighted'] += 1
                    if (a, e) == (40, 118):
                        cert = ((a, e), r)
            if r is None:
                unc.setdefault(a, []).append(e)
    nunc = sum(len(v) for v in unc.values())
    print("   superior values, 18 <= a <= %d: %d by the weighted displacement (teo:cascadamod, "
          "a <= 96), %d by the criterion of shuffle_stars7 (a >= 97); %d pairs uncovered, all with "
          "a <= %d   [%.0f s]" % (A_hi, stats['weighted'], stats['old'], nunc, max(unc) if unc else 0,
                                 time.time() - t0))
    print("   uncovered (a: offsets e - 3a): " +
          "; ".join("%d:%s" % (a, compress([e - 3 * a for e in unc[a]])) for a in sorted(unc)))
    return unc, cert


# ------------------------------------------------------- 4. the slack of [0,6]^a ---

def betas(N, K):
    b = [None, Fr(1, N)]
    for k in range(1, K):
        b.append((k + 1) * b[k] / ((1 - b[k]) * (N - 2 * k)))
    return b


def part4(AS):
    t0 = time.time()
    th, th2 = Fr(1, 5), Fr(1, 25)                     # theta_0 = 1/5
    # phi = (1 + 2cos t + 2cos 2t + 2cos 3t)/7; Taylor coefficients 2 and 7/6
    check(Fr(2, 7) * sum(Fr(k * k, 2) for k in (1, 2, 3)) == 2, "2")
    check(Fr(2, 7) * sum(Fr(k ** 4, 24) for k in (1, 2, 3)) == Fr(7, 6), "7/6")
    beta = 2 - Fr(7, 6) * th2                          # (1) phi <= 1 - beta t^2
    check(beta == Fr(293, 150), "beta")
    wmax = 2 * th2                                     # (2) phi >= 1 - w, w = 2t^2 <= 2/25
    b = 2 * (1 + wmax / (2 * (1 - wmax)))
    check(b == Fr(48, 23), "b")
    cc = Fr(1, 2) - th2 / 24                           # (3) 1 - cos t >= c t^2
    check(cc == Fr(299, 600), "c")
    # (4) M >= phi(1/5) (cos_up) and M >= 1/(7 sin(pi/7)) (phi decreasing on [0, 2pi/7])
    M = (1 + 2 * (cos_up(th) + cos_up(2 * th) + cos_up(3 * th))) / 7
    Mr = Fr(9219, 10000)
    pi_lo, pi_hi = Fr(31415926, 10 ** 7), Fr(31415927, 10 ** 7)
    x = pi_lo / 7
    sin_lo = x - x ** 3 / 6
    check(M <= Mr and 1 / (7 * sin_lo) <= Mr and 3 * th < 2 * pi_lo / 7 < pi_lo / 3, "M <= 0.9219")
    check((1 + 2 * (cos_lo(th) + cos_lo(2 * th) + cos_lo(3 * th))) / 7 > 0, "phi(1/5) > 0")
    # (5) constants: A1 = c sqrt(pi)/(2 b^{3/2}) >= 0.14648, A0 = sqrt(pi/beta) <= 1.26820
    sp_lo, sp_hi = Fr(17724538, 10 ** 7), Fr(17724539, 10 ** 7)
    check(sp_lo ** 2 <= pi_lo and sp_hi ** 2 >= pi_hi, "sqrt(pi)")
    A1, A0 = Fr(14648, 10 ** 5), Fr(126820, 10 ** 5)
    check((2 * A1) ** 2 * b ** 3 <= (cc * sp_lo) ** 2, "A1")
    check(A0 ** 2 * beta >= sp_hi ** 2, "A0")
    # error terms at a = 300 (a^{3/2} <= 5197), decreasing for a >= 300
    a0 = 300
    B = b * a0
    T = exp_neg_up(B / 25) * (1 / (10 * B) + Fr(5, 4) / (B * B))
    L = 2 * pi_hi - Fr(2, 5)
    e1 = 5197 * (2 * cc * T + 2 * L * Mr ** a0)
    e0 = 18 * L * Mr ** a0
    check(e1 <= Fr(1, 10 ** 5) and e0 <= Fr(1, 10 ** 6), "error terms at a = 300")
    check(Fr(301, 300) ** 3 * Mr ** 2 < 1 and Fr(301, 300) ** 3 * exp_neg_up(b / 25) ** 2 < 1,
          "monotone error terms")
    kap = (A1 - Fr(1, 10 ** 5)) / (A0 + Fr(1, 10 ** 6))
    check(kap >= Fr(115, 1000), "kappa >= 0.115")
    # covering (corol:criterio6todo): N = floor(a/24) >= 19, K = 5:
    # 576000 (N+1) <= 23 (N-8)(N-6)(N(N-3)(N-4) - 6), and beta_1 >= ... >= beta_4
    check(23 * 143 * 240 - 576000 > 0 and 23 * 143 * 6 + 576000 <= 19 * (23 * 143 * 240 - 576000),
          "covering polynomial")
    for N in range(19, 400):
        X = N * (N - 3) * (N - 4)
        bt = betas(N, 5)
        ok = bt[2] == Fr(2, (N - 1) * (N - 2)) and bt[3] == Fr(6, X) and \
            bt[4] == Fr(24, (X - 6) * (N - 6)) and bt[1] >= bt[2] >= bt[3] >= bt[4] and \
            5 * bt[4] * 24 * (N + 1) <= Fr(115, 1000) * (N - 8)
        check(ok, "covering N=%d" % N)
    for a in (456, 479, 480, 600, 1000):
        N = a // 24
        s = Fr(115, 1000 * a)
        check(cascade_scalar(N, s) is not None and all(disp_hard6(a, e, N, 2 * N) for e in band(6, a)),
              "corol:criterio6todo at a=%d" % a)
    # exact values of a s at e = 3a
    worst = 10.0
    for a, c in rows(6, AS):
        if a < a0:
            continue
        v = Fr((c[3 * a] - c[3 * a - 1]) * a, c[3 * a])
        check(v >= Fr(115, 1000), "exact a s >= 0.115 at a=%d" % a)
        worst = min(worst, float(v))
    print("   constants exact (theta_0 = 1/5): beta = 293/150, b = 48/23, c = 299/600, M <= 0.9219, "
          "(A1/A0)^2 = %.6f, a s >= %.4f for a >= 300 (proof, truncated); exact min of a s on [300, %d]: %.4f "
          "(-> 1/8); covering 24N <= a < 24(N+1), N >= 19, K = 5   [%.0f s]"
          % (float(cc ** 2 * beta / (4 * b ** 3)), math.floor(kap * 10 ** 4) / 10 ** 4, AS, worst, time.time() - t0))


def disp_hard6(a, e, N, nu):
    """(D0)-(D2) of teo:cascadalarga for m = 6 with the hard threshold N (shuffle_stars7)."""
    from shuffle_stars7 import disp_hard
    return disp_hard(6, a, e, N, nu)


# ---------------------------------------------------------------- 5. max-flow ---

def part5(unc, AMF):
    t0 = time.time()
    n = 0
    for e in band(6, 17):
        check(D_sym(6, 17, e) == 0, "D_6(17,%d)" % e)
        n += 1
    done, skipped = [], 0
    for a in sorted(unc):
        for e in unc[a]:
            if a <= AMF:
                check(D_sym(6, a, e) == 0, "D_6(%d,%d)" % (a, e))
                done.append((a, e))
            else:
                skipped += 1
    print("   D_6 by symmetrized max-flow: the whole band for a = 17 (%d values) and %d uncovered pairs "
          "with a <= %d%s   [%.0f s]"
          % (n, len(done), max(x[0] for x in done) if done else 0, "" if not skipped else
             " (%d pairs with %d < a <= %d left to --big)" % (skipped, AMF, max(unc)), time.time() - t0))
    return skipped


# ----------------------------------------------------- 6. conj:Dm and rank numbers ---

def largest_K(m, a):
    sizes = [0] * (m * a + m + 1)
    for r in range(m + 1):
        for dd, v in enumerate(crow(r, a)):
            sizes[r + dd] += v
    return sizes[Kof(m, a)] == max(sizes), sizes


def part6():
    t0 = time.time()
    agree = []
    for a in range(2, 17):
        lg, _ = largest_K(6, a)
        bad = [e for e in band(6, a) if D_sym(6, a, e) > 0]
        check(not lg and bad, "conj:Dm m=6 a=%d" % a)
        agree.append("%d:%s" % (a, compress([e - 3 * a for e in bad])))
    print("   m=6, 2 <= a <= 16: N_K is not a largest level and D_6 fails on the band (a: offsets "
          "e - 3a of the failures) %s" % "; ".join(agree))
    from shuffle_stars2 import M_sperner_sym
    for a in (15, 16):
        ok, j, _ = M_sperner_sym(6, a)
        check(ok and j == Kof(6, a) - 1, "(L_6, St_%d)" % a)
    print("   (L_6, St_a), a = 15, 16: order-matchings toward the first largest level N_{K-1} "
          "(symmetrized, shuffle_stars2.M_sperner_sym; a <= 14 is the default run there)")
    wid = []
    cs = [[1] for _ in range(7)]
    for a in range(1, 151):
        sz = [0] * (6 * a + 7)
        for r in range(7):
            if r:
                cs[r] = mulrow(cs[r], r)
            for dd, v in enumerate(cs[r]):
                sz[r + dd] += v
        K = Kof(6, a)
        if a < 17:
            continue
        check([k for k, v in enumerate(sz) if v == max(sz)] == [K], "N_K unique a=%d" % a)
        check(sz[K] == cs[4][3 * a + 2] + cs[5][3 * a + 1] + cs[6][3 * a], "width a=%d" % a)
        check(all(sz[k] <= sz[k + 1] for k in range(K)) and
              all(sz[k] >= sz[k + 1] for k in range(K, len(sz) - 1)), "unimodal a=%d" % a)
        if a <= 20:
            wid.append(str(sz[K]))
    print("   rank numbers of M_{6,a}, 17 <= a <= 150: unimodal, N_K (K = 3a+6) the unique largest "
          "level; |N_K| = %s for a = 17..20   [%.0f s]" % (", ".join(wid), time.time() - t0))


def main():
    t0 = time.time()
    big = "--big" in sys.argv
    AMF, AS = (54, 1000) if big else (24, 400)
    print("1. the cut lemma")
    part1()
    print("3. the superior values (criterion)")
    unc, cert = part3()
    print("2. the weighted displacement")
    part2(cert)
    print("4. the slack of [0,6]^a")
    part4(AS)
    print("5. max-flow")
    skipped = part5(unc, AMF)
    print("6. conj:Dm for m = 6, rank numbers")
    part6()
    print("   => D_6(a,e) on the band for every a >= 17: a = 17 by max-flow; 18 <= a <= 455 by "
          "lema:cortesm from a-1 and the superior values (criterion or max-flow%s); a >= 456 by "
          "corol:criterio6todo.  With teo:L5todo and teo:induccion: (L_6, St_a) Sperner for every "
          "a >= 17 (a <= 14: obs:mgeneral(i); a = 15, 16: part 6)" % ("" if not skipped else ", --big for the %d left" % skipped))
    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all star8 checks passed")


if __name__ == "__main__":
    main()
