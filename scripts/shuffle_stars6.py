"""(L_m, St_a) for m >= 4: the two-top-layer statement D_m, the displacement cascade, and
(L_4, St_a) Sperner for every a (wip/round17/lm/lm.tex; companion of shuffle_stars2.py and
shuffle_stars3.py, whose notation and max-flow code it uses).  Stdlib only.

Notation: R = [0,m]^a, Q = [0,m-1]^a, X_d = level d of a cube X (coordinate sum d), n_i(x) = number
of coordinates equal to i, c_d = |R_d|.  M_{m,a} = {(r,x): x in [0,r]^a, r <= m}, rank r+|x|,
K(m,a) = m + floor(ma/2); the band of m is floor((m-1)a/2) <= e <= floor(ma/2).
D_m(a,e): the bipartite graph with sources {m-1} x Q_e and {m} x R_{e-1}, targets {m-1} x Q^+_{e+1}
(Q^+ = vectors of Q with a coordinate m-1) and {m} x R_e, edges the covers of M_{m,a}, has a
matching saturating the sources.

Results checked here (default run < 2 min; exit code 1 on any failure):
  1. structural facts (brute force): strata of R by n_m, owners, the level bounds
     n_{m-2} >= |y| - (m-3)a - 2 n_{m-1} and n_{m-3} >= |y| - (m-4)a - 2 n_{m-2} - 3 n_{m-1} on Q;
  2. the layer reduction (lema:capas): for small (m,a), whenever D_m(a,e) holds (direct matching),
     copying the layers r <= m-2 and the matching of D_m give an order-matching N_k -> N_{k+1} of
     M_{m,a} (k = e+m-1), built and checked on vectors;  D_m(a,e) holds on the whole band exactly
     when N_K is a largest level of M_{m,a} (m = 4: 3 <= a <= 30; m = 5: a <= 22; m = 6: a <= 14),
     and fails at e = floor(ma/2) + 1;
  3. the displacement cascade (teo:desplazamiento): run on vectors with an exact normalized flow
     ((m,a,e) = (4,6,12) with routes R3, (4,7,14)), every per-element bound of the proof; run on
     S_a-types (exact invariant normalized flow) for m = 4 at several (a,e) where the criterion
     holds and for m = 5 at a = 60 (including routes R3): every load <= 1;
  4. the criterion for m = 4 (corol:criterio4: N = floor((e-a)/3) >= 3 and
     (c_e - c_{e-1}) N (N-2) >= 2 c_e), exact: holds on the whole band for 81 <= a <= 419 (AE),
     fails exactly at e = 2a for 34 <= a <= 80; the general criterion for m = 5, 6 (informative);
  5. the analytic lemma (lema:analitica4): s_a = (c_{2a} - c_{2a-1})/c_{2a} >= 0.185/a for a >= 100,
     every constant in exact rational arithmetic; the exact s_a for 100 <= a <= AS (1200); the
     uniform step 37(a-5)(a-17) >= 14400 a for a >= 411; 0.185 * 5^a > a(4a+1) 4^a for a >= 60
     (uniqueness of the largest level);
  6. computations: (L_4, St_a) by symmetrized order-matchings of the whole lattice for a <= 8;
     D_4(a,e) by symmetrized max-flow at every e of the band where the criterion fails,
     9 <= a <= 80; with 4-5 and teo:L3todo: (L_4, St_a) is Sperner for every a;
  7. rank numbers of M_{4,a}: unimodal, N_K the unique largest level for 10 <= a <= 300 (tied
     with N_{K-1} for a = 9; the largest levels for a <= 8); widths.
Flags: --big (AE = 600, AS = 3000; D_4 on the whole band for 9 <= a <= 60; m = 5 band checks to
a <= 30, m = 6 to a <= 18; about 15 minutes).
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_stars import kuhn  # noqa: E402
from shuffle_stars2 import multi, types, moves, deficiency, M_sperner_sym  # noqa: E402
from shuffle_stars3 import normalized_flow  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


# ------------------------------------------------------------------ basics ---

def crow(m, a):
    """c_d = |[0,m]^a_d| for d = 0..ma."""
    c = [1]
    for _ in range(a):
        c = mulrow(c, m)
    return c


def mulrow(c, m):
    pre = [0]
    for v in c:
        pre.append(pre[-1] + v)
    n = len(c) + m
    out = [0] * n
    for k in range(n):
        lo, hi = max(0, k - m), min(len(c) - 1, k)
        out[k] = pre[hi + 1] - pre[lo]
    return out


def rows(m, A):
    c = [1]
    for a in range(1, A + 1):
        c = mulrow(c, m)
        yield a, c


def band(m, a):
    return range((m - 1) * a // 2, m * a // 2 + 1)


def Kof(m, a):
    return m + m * a // 2


def cube(r, a, d=None):
    out = itertools.product(range(r + 1), repeat=a)
    return [x for x in out if d is None or sum(x) == d]


def ups(x, r):
    return [x[:i] + (x[i] + 1,) + x[i + 1:] for i in range(len(x)) if x[i] < r]


def downs(x):
    return [x[:i] + (x[i] - 1,) + x[i + 1:] for i in range(len(x)) if x[i] > 0]


def raise_val(x, v):
    """Raise each coordinate equal to v (to v+1)."""
    return [x[:i] + (v + 1,) + x[i + 1:] for i in range(len(x)) if x[i] == v]


# ------------------------------------------------------ 1. structural facts ---

def part1():
    n = 0
    for m in (4, 5):
        for a in range(1, 6 if m == 4 else 5):
            for x in cube(m, a):
                k = x.count(m)
                low = downs(x)
                check(sum(1 for y in low if y.count(m) == k - 1) == k, "k-1 covers %s" % (x,))
                check(all(y.count(m) in (k - 1, k) for y in low), "strata %s" % (x,))
                if k:
                    check(all(m in z for z in ups(x, m)), "up-set %s" % (x,))
                if k == 1:
                    own = [y for y in low if m not in y]
                    check(own == [tuple(m - 1 if v == m else v for v in x)], "owner %s" % (x,))
                if k == 2:
                    check(sum(1 for y in low if y.count(m) == 1) == 2, "two in R^(1) %s" % (x,))
                if k == 0:       # x in Q = [0,m-1]^a
                    d = sum(x)
                    check(x.count(m - 2) >= d - (m - 3) * a - 2 * x.count(m - 1), "n_{m-2} %s" % (x,))
                    check(x.count(m - 3) >= d - (m - 4) * a - 2 * x.count(m - 2) - 3 * x.count(m - 1),
                          "n_{m-3} %s" % (x,))
                n += 1
    print("   %d vectors (m = 4, a <= 5; m = 5, a <= 4): strata, owners, up-set, two stratum-1 "
          "lower covers in R^(2), the two level bounds on Q" % n)


# --------------------------------------------- 2. layer reduction and D_m ---

def D_sym(m, a, e):
    """Deficiency of D_m(a,e) on S_a-types (0 iff D_m(a,e))."""
    src = {("Q", t): multi(t) for t in types(a, e, m - 1)}
    src.update({("R", t): multi(t) for t in types(a, e - 1, m)})
    tgt = {("Q", t): multi(t) for t in types(a, e + 1, m - 1) if t[m - 1] > 0}
    tgt.update({("R", t): multi(t) for t in types(a, e, m)})

    def nb(k):
        c, t = k
        out = [(c, u) for u in moves(t)]
        if c == "Q":
            out.append(("R", t + (0,)))
        return out
    return deficiency(src, tgt, nb)


def D_direct(m, a, e):
    src = [(m - 1, x) for x in cube(m - 1, a, e)] + [(m, y) for y in cube(m, a, e - 1)] if e >= 1 \
        else [(m - 1, x) for x in cube(m - 1, a, e)]
    tgt = [(m - 1, x) for x in cube(m - 1, a, e + 1) if m - 1 in x] + [(m, z) for z in cube(m, a, e)]
    pos = {v: i for i, v in enumerate(tgt)}

    def nb(p):
        r, x = p
        out = [(r, z) for z in ups(x, r)]
        if r == m - 1:
            out.append((m, x))
        return [pos[q] for q in out if q in pos]
    ok, mL = kuhn(len(src), [nb(p) for p in src], len(tgt))
    return ok, {p: tgt[v] for p, v in zip(src, mL) if v >= 0}


def M_level(m, a, k):
    return [(r, x) for r in range(m + 1) for x in cube(r, a, k - r) if 0 <= k - r <= r * a]


def is_cover(p, q, m):
    (r, x), (s, y) = p, q
    if s == r:
        return sum(y) == sum(x) + 1 and all(u <= v for u, v in zip(x, y))
    return s == r + 1 and x == y and r < m


def part2(big):
    t0 = time.time()
    built = 0
    for (m, a) in [(4, 2), (4, 3), (4, 4), (5, 2), (5, 3)]:
        for e in range(1, m * a + 1):
            ok, mu = D_direct(m, a, e)
            if not ok:
                continue
            k = e + m - 1
            N0, N1 = M_level(m, a, k), M_level(m, a, k + 1)
            S1 = set(N1)
            img = {}
            for p in N0:
                r, x = p
                img[p] = (r + 1, x) if r <= m - 2 else mu[p]
            good = all(img[p] in S1 and is_cover(p, img[p], m) for p in N0)
            good &= len(set(img.values())) == len(N0)
            check(good, "layer reduction m=%d a=%d e=%d" % (m, a, e))
            built += 1
    print("   layer reduction: %d order-matchings N_k -> N_{k+1} of M_{m,a} built from D_m and "
          "checked ((m,a) = (4,2..4), (5,2..3))" % built)
    # D_m on the band <=> N_K largest (symmetrized), and failure just above the band
    lim = {4: 50 if big else 30, 5: 30 if big else 22, 6: 18 if big else 14}
    for m in (4, 5, 6):
        agree, rng = True, []
        for a in range(3, lim[m] + 1):
            sizes = [0] * (m * a + m + 1)
            for r in range(m + 1):
                for d, v in enumerate(crow(r, a)):
                    sizes[r + d] += v
            K = Kof(m, a)
            largest = sizes[K] == max(sizes)
            Dband = all(D_sym(m, a, e) == 0 for e in band(m, a))
            agree &= Dband == largest
            if largest:
                check(D_sym(m, a, m * a // 2 + 1) > 0, "D fails above band m=%d a=%d" % (m, a))
                rng.append(a)
        check(agree, "D_m band <=> N_K largest, m=%d" % m)
        print("   m=%d, 3 <= a <= %d: D_m holds on the whole band iff N_K is a largest level "
              "(a = %s), and then fails at floor(ma/2)+1" % (m, lim[m], compress(rng) or "none"))
    print("   [%.0f s]" % (time.time() - t0))


def compress(L):
    out, i = [], 0
    while i < len(L):
        j = i
        while j + 1 < len(L) and L[j + 1] == L[j] + 1:
            j += 1
        out.append(str(L[i]) if i == j else "%d..%d" % (L[i], L[j]))
        i = j + 1
    return ",".join(out)


# ------------------------------------------- 3. the displacement cascade ---

def theta_of(m, a, e, N, nu):
    """1 if routes R3 may occur (low vectors with n_{m-2} < nu at level e-1), else 0."""
    return 0 if e >= (m - 3) * a + 2 * N + nu - 1 else 1


def nup_of(m, a, e, N, nu):
    return e - (m - 4) * a - 2 * nu - 3 * N + 4


def crit_gen(m, a, e, ce, ce1, N, nu):
    """Hypotheses of teo:desplazamiento (exact integers)."""
    if N < 3 or nu < 2 or (ce - ce1) * N * (N - 2) < 2 * ce:
        return False
    th = theta_of(m, a, e, N, nu)
    nup = nup_of(m, a, e, N, nu)
    if th and nup < 1:
        return False
    if th:
        ii = N * nup + nu * nu <= nu * nup
        iii = (N + 1) * (N * nup + nu * (nu - 1)) <= nu * (nu - 1) * nup
    else:
        ii = N <= nu
        iii = (N + 1) * N <= nu * (nu - 1)
    return ii and iii


def crit4(a, e, ce, ce1):
    """corol:criterio4: N = floor((e-a)/3) >= 3 and (c_e - c_{e-1}) N (N-2) >= 2 c_e."""
    N = (e - a) // 3
    return N >= 3 and (ce - ce1) * N * (N - 2) >= 2 * ce


def cascade(m, a, e, N, nu, src, tgt, gflow, cs, ct, size_s, size_t, cnt, lowers_k, uppers_low):
    """The flow of teo:desplazamiento on a symmetric quotient (vectors: all sizes 1; types: orbit
    sizes).  src/tgt: keys of R_{e-1}, R_e; gflow: (s,t) -> integer flow of the normalized flow
    scaled by ct (target capacity cs*size).  cnt(k, i) = n_i of key k.  Returns the loads of every
    target of D_m (keys ("R", t) and ("Q", x')) and the bounds of the proof, all exact."""
    th = theta_of(m, a, e, N, nu)
    nup = nup_of(m, a, e, N, nu)
    r = Fr(cs, ct)
    nm = lambda k: cnt(k, m)
    n1 = lambda k: cnt(k, m - 1)
    n2 = lambda k: cnt(k, m - 2)
    n3 = lambda k: cnt(k, m - 3)
    load = {("R", t): Fr(0) for t in tgt}
    # (a) high stratum-0 sources: star; (b) low: R2 / R3 into Q_e
    w, star = {}, {}
    for s in src:
        if nm(s) != 0:
            continue
        if n1(s) >= N:
            for t, mult in uppers_low(s, m - 1):          # raise an m-1: stratum 1
                star[t] = star.get(t, Fr(0)) + Fr(mult, n1(s)) * Fr(size_s(s), size_t(t))
        elif n2(s) >= nu:
            for t, mult in uppers_low(s, m - 2):
                w[t] = w.get(t, Fr(0)) + Fr(mult, n2(s)) * Fr(size_s(s), size_t(t))
        else:
            check(th == 1 and n3(s) >= nup >= 1, "R3 source bound %s" % (s,))
            NR3[0] += 1
            for t, mult in uppers_low(s, m - 3):
                w[t] = w.get(t, Fr(0)) + Fr(mult, n3(s)) * Fr(size_s(s), size_t(t))
    wb = Fr(N, nu) + (Fr(nu, nup) if th else 0)
    check(all(v <= wb for v in w.values()), "w bound")
    for t in tgt:
        if nm(t) == 0:                         # displaced part w + copy 1 - w of (m-1, t)
            load[("R", t)] = max(Fr(1), w.get(t, Fr(0)))
    # (c) stratum-1 sources: J, lambda, rho
    J = {t: Fr(0) for t in tgt}
    G = {t: Fr(0) for t in tgt}
    for (s, t), f in gflow.items():
        q = Fr(f, ct * size_t(t))
        if nm(s) >= 1:
            G[t] += q
            if nm(s) == 1:
                J[t] += q
    lam = {}
    for t in tgt:
        if nm(t) == 1:
            own = lowers_k(t, m)[0]                    # owner: the m lowered to m-1
            st = star.get(t, Fr(0))
            check(st == (Fr(1, n1(own)) if n1(own) >= N else 0), "star = 1/n_{m-1}(owner)")
            L = J[t] + st
            if L > 1:
                lam[t] = (L - 1) / J[t]
                check(lam[t] <= Fr(1, N), "lambda bound")
                load[("R", t)] += 1
            else:
                load[("R", t)] += L
        elif nm(t) >= 2:
            load[("R", t)] += G[t]
    rho = {}
    for (s, t), f in gflow.items():
        if t in lam and nm(s) == 1:
            rho[s] = rho.get(s, Fr(0)) + lam[t] * Fr(f, ct * size_s(s))
    for s, v in rho.items():
        check(v <= Fr(1, N) and n1(s) >= N - 2, "rho bound %s" % (s,))
        for t, mult in uppers_low(s, m - 1):
            load[("R", t)] += Fr(mult, n1(s)) * v * Fr(size_s(s), size_t(t))
    for t in tgt:
        if nm(t) == 2:
            check(load[("R", t)] <= r + Fr(2, N * (N - 2)), "stratum-2 bound")
        if nm(t) >= 3:
            check(load[("R", t)] == G[t], "stratum>=3")
    # (e) layer m-1: displaced partners spread over raises of an m-2
    for z, v in w.items():
        check(n2(z) >= 1, "displaced partner has an m-2")
        for x2, mult in uppers_low(z, m - 2):
            key = ("Q", x2)
            load[key] = load.get(key, Fr(0)) + Fr(mult, n2(z)) * v * Fr(size_t(z), size_q(x2, size_t))
    lb = (N + 1) * (Fr(N, nu * (nu - 1)) + (Fr(1, nup) if th else 0))
    check(all(v <= lb for k, v in load.items() if k[0] == "Q"), "layer m-1 bound")
    return load, lam, rho, r


_SQ = {}
NR3 = [0]


def size_q(x2, size_t):
    return _SQ.get(x2, 1)


def vec_cascade(m, a, e, N, nu):
    R1, R2 = cube(m, a, e - 1), cube(m, a, e)
    cs, ct = len(R1), len(R2)
    flow, dfc = normalized_flow({y: 1 for y in R1}, {x: 1 for x in R2},
                                [(y, x) for y in R1 for x in ups(y, m)], cs, ct)
    check(dfc == 0, "normalized flow vectors")
    _SQ.clear()
    cnt = lambda k, i: k.count(i)
    lowers_k = lambda t, v: [tuple(v - 1 if u == v else u for u in t)]
    uppers_low = lambda s, v: [(z, 1) for z in raise_val(s, v)]
    load, lam, rho, r = cascade(m, a, e, N, nu, R1, R2, flow, cs, ct, lambda s: 1, lambda t: 1,
                                cnt, lowers_k, uppers_low)
    return load, lam, rho, r


def type_cascade(m, a, e, N, nu):
    St, Tt = types(a, e - 1, m), types(a, e, m)
    src = {t: multi(t) for t in St}
    tgt = {t: multi(t) for t in Tt}
    arcs = [(t, u) for t in St for u in moves(t)]
    cs, ct = sum(src.values()), sum(tgt.values())
    flow, dfc = normalized_flow(src, tgt, arcs, cs, ct)
    check(dfc == 0, "normalized type flow m=%d a=%d e=%d" % (m, a, e))
    _SQ.clear()
    for t in types(a, e + 1, m):
        _SQ[t] = multi(t)
    cnt = lambda k, i: k[i]

    def lowers_k(t, v):
        u = list(t); u[v] -= 1; u[v - 1] += 1
        return [tuple(u)]

    def uppers_low(s, v):
        # all n_v(s) raises of a v land in one type; per vector of the target type, the number
        # of lower covers of this source type is n_{v+1}(target): return (type, n_v(s)) and let
        # the caller multiply by size_s/size_t (orbit-size bookkeeping: n_v(s)|O_s| = n_{v+1}(t)|O_t|)
        if s[v] == 0:
            return []
        u = list(s); u[v] -= 1; u[v + 1] += 1
        return [(tuple(u), s[v])]
    load, lam, rho, r = cascade(m, a, e, N, nu, src, tgt, flow, cs, ct, lambda s: src[s],
                                lambda t: multi(t), cnt, lowers_k, uppers_low)
    return load, lam, rho, r


def part3(big):
    t0 = time.time()
    for (m, a, e, N, nu) in [(4, 6, 12, 3, 2), (4, 7, 14, 3, 2)]:
        NR3[0] = 0
        load, lam, rho, r = vec_cascade(m, a, e, N, nu)
        mx = max(load.values())
        print("   vectors m=%d a=%d e=%d (N=%d, nu=%d): r = %.4f, max lambda %.4f, %d R3 sources; "
              "max load %.2f (the criterion fails here; every bound of the proof holds)"
              % (m, a, e, N, nu, float(r), float(max(lam.values(), default=0)), NR3[0], float(mx)))
    cases = [(4, 34, 51), (4, 34, 60), (4, 34, 67), (4, 40, 79), (4, 81, 162)]
    cases += [(5, 50, 110)]
    if big:
        cases += [(5, 60, 125), (5, 60, 133), (4, 100, 200), (5, 80, 170)]
    for (m, a, e) in cases:
        c = crow(m, a)
        pick = None
        for N in range(3, a):
            for nu in range(2, a):
                if crit_gen(m, a, e, c[e], c[e - 1], N, nu):
                    pick = (N, nu)
                    break
            if pick:
                break
        check(pick is not None, "criterion m=%d a=%d e=%d" % (m, a, e))
        N, nu = pick
        NR3[0] = 0
        t1 = time.time()
        load, lam, rho, r = type_cascade(m, a, e, N, nu)
        mx = max(load.values())
        check(mx <= 1, "type cascade m=%d a=%d e=%d: max load %s" % (m, a, e, float(mx)))
        print("   types m=%d a=%d e=%d (N=%d, nu=%d): every load <= 1; %d overloaded stratum-1 "
              "types, %d source types on routes R3   [%.0f s]"
              % (m, a, e, N, nu, len(lam), NR3[0], time.time() - t1))
    print("   [%.0f s]" % (time.time() - t0))


# ------------------------------------------------------- 4. the criterion ---

def part4(AE):
    t0 = time.time()
    fails = {}
    for a, c in rows(4, AE):
        if a < 9:
            continue
        bad = [e for e in band(4, a) if not crit4(a, e, c[e], c[e - 1])]
        if bad:
            fails[a] = bad
    check(max(fails) == 80, "last failure a=80")
    check(all(fails[a] == [2 * a] for a in range(34, 81)), "failures e=2a for 34<=a<=80")
    check(all(a not in fails for a in range(81, AE + 1)), "criterion 81..AE")
    nf = sum(len(v) for v in fails.values())
    print("   m=4: the criterion holds on the whole band for 81 <= a <= %d; it fails exactly at "
          "e = 2a for 34 <= a <= 80, and at %d pairs (a,e) with 9 <= a <= 80 in all   [%.0f s]"
          % (AE, nf, time.time() - t0))
    # general criterion, m = 5, 6 (informative): uncovered e of the band
    t0 = time.time()
    for m, alist in ((5, (60, 100, 150)), (6, (100, 200))):
        msg = []
        for a in alist:
            c = crow(m, a)
            unc = []
            for e in band(m, a):
                ok = False
                N0 = 3
                while (c[e] - c[e - 1]) * N0 * (N0 - 2) < 2 * c[e] and N0 < a:
                    N0 += 1
                for N in range(N0, N0 + 6):
                    for nu in range(N, a):
                        if crit_gen(m, a, e, c[e], c[e - 1], N, nu):
                            ok = True
                            break
                    if ok:
                        break
                if not ok:
                    unc.append(e - min(band(m, a)))
            msg.append("a=%d: %s" % (a, compress(unc) if unc else "none"))
        print("   m=%d, uncovered offsets e - floor((m-1)a/2) of the band: %s" % (m, "; ".join(msg)))
    print("   [%.0f s]" % (time.time() - t0))
    return fails


# --------------------------------------------------- 5. the analytic lemma ---

def cos_upper(x):
    """cos x <= 1 - x^2/2 + x^4/24 (x rational)."""
    return 1 - x * x / 2 + x ** 4 / 24


def exp_lower_inv(x, K=60):
    """an upper bound for e^{-x}, x >= 0 rational: 1 / sum_{k<=K} x^k/k!."""
    s, t = Fr(0), Fr(1)
    for k in range(K + 1):
        s += t
        t = t * x / (k + 1)
    return 1 / s


def part5(AS):
    t0 = time.time()
    beta, b = Fr(223, 240), Fr(7, 6)
    # (1) the upper bound exponent: -theta^2 + (17/60) theta^4 <= -beta theta^2 for theta^2 <= 1/4
    check(1 - Fr(17, 60) * Fr(1, 4) == beta, "beta")
    check(Fr(1, 12) + Fr(4, 5) / 4 == Fr(17, 60), "17/60")
    # (2) lower bound: v + (2/3) v^2 with v <= theta^2 <= 1/4: 1 + (2/3)(1/4) = 7/6; 1/(2(1-v)) <= 2/3
    check(1 + Fr(2, 3) * Fr(1, 4) == b and 1 / (2 * (1 - Fr(1, 4))) == Fr(2, 3), "b")
    # (3) 1 - cos t >= (t^2/2)(1 - t^2/12) >= (47/96) t^2 on |t| <= 1/2
    check((1 - Fr(1, 4) / 12) / 2 == Fr(47, 96), "47/96")
    # (4) M = phi(1/2) <= 0.7678; |phi| <= max(M, 1/4) outside; phi(1/2) > 0
    Mup = (1 + 2 * cos_upper(Fr(1, 2)) + 2 * cos_upper(Fr(1))) / 5
    M = Fr(7678, 10000)
    check(Mup <= M, "M bound")
    # cos x >= 1 - x^2/2 gives phi(1/2) >= (1 + 2*7/8 + 2*1/2)/5 > 0
    check((1 + 2 * Fr(7, 8) + 2 * Fr(1, 2)) / 5 > Fr(1, 4), "phi(1/2) > 1/4")
    # main constants: A1 = (47/96) sqrt(pi)/(2 b^{3/2}), A0 = sqrt(pi/beta);
    # (A1/A0)^2 = (47/96)^2 beta / (4 b^3) exactly (pi cancels)
    ratio2 = Fr(47, 96) ** 2 * beta / (4 * b ** 3)
    check(ratio2 >= Fr(1872, 10000) ** 2, "A1/A0 >= 0.1872")
    # sqrt(pi) in [1.7724, 1.7725], pi <= 3.1416
    # sqrt(pi) in [1.7724538, 1.7724539] since 3.1415926 <= pi <= 3.1415927
    sp_lo, sp_hi, pi_hi = Fr(17724538, 10 ** 7), Fr(17724539, 10 ** 7), Fr(31416, 10000)
    check(sp_lo ** 2 <= Fr(31415926, 10 ** 7) and sp_hi ** 2 >= Fr(31415927, 10 ** 7), "sqrt(pi)")
    # error terms at a = 100 and monotonicity for a >= 100:
    # e1(a) = a^{3/2} [ (47/96) 2 e^{-B/4}(1/(4B) + 1/(2B^2)) + 2(2 pi - 1) M^a ],  B = 7a/6,
    # e0(a) = a^{1/2} (2 pi - 1) M^a.  Bound a^{3/2} <= 1000 at a=100 and use ratios <= 1.
    a0 = 100
    B = b * a0
    Ma = M ** a0
    e1 = 1000 * (Fr(47, 96) * 2 * exp_lower_inv(B / 4) * (1 / (4 * B) + 1 / (2 * B * B))
                 + 2 * (2 * pi_hi - 1) * Ma)
    e0 = 10 * (2 * pi_hi - 1) * Ma
    check(e1 <= Fr(1, 10 ** 6) and e0 <= Fr(1, 10 ** 6), "error terms at a=100")
    # a -> a+1 multiplies a^{3/2} M^a by ((a+1)/a)^{3/2} M <= 1 and a^{3/2} e^{-7a/24} by
    # ((a+1)/a)^{3/2} e^{-7/24} <= 1 (squares), and 1/(4B) + 1/(2B^2) decreases
    check(Fr(101, 100) ** 3 * M ** 2 < 1, "monotone M")
    check(Fr(101, 100) ** 3 * exp_lower_inv(Fr(7, 24)) ** 2 < 1, "monotone exp")
    # A1 >= 0.3443, A0 <= 1.8388 (with the sqrt(pi) bounds): (A1 - 1e-6)/(A0 + 1e-6) >= 0.187
    A1_lo = Fr(47, 96) * sp_lo / 2          # divided by b^{3/2}: compare squares below
    # A1 = A1_lo' / b^{3/2}: lower bound via b^3 <= (1.2601)^2 ... do it with squares:
    A1 = Fr(3443, 10000)
    check((A1 * 2) ** 2 * b ** 3 <= (Fr(47, 96) * sp_lo) ** 2, "A1 >= 0.3443")
    A0 = Fr(18388, 10000)
    check(A0 ** 2 * beta >= sp_hi ** 2, "A0 <= 1.8388")
    kap = (A1 - Fr(1, 10 ** 6)) / (A0 + Fr(1, 10 ** 6))
    check(kap >= Fr(187, 1000), "kappa >= 0.187")
    del A1_lo
    # uniform step: 37 (a-5)(a-17) >= 14400 a for a >= 411 (0.185 = 37/200, 72*200 = 14400)
    p = lambda a: 37 * (a - 5) * (a - 17) - 14400 * a
    check(p(411) > 0 and p(410) < 0 and Fr(37 * 22 + 14400, 74) < 411, "uniform step from 411")
    # the exact s_a against the bound, 100 <= a <= AS
    worst, ok = 10.0, True
    for a, c in rows(4, AS):
        if a < 100:
            continue
        num, den = (c[2 * a] - c[2 * a - 1]) * a, c[2 * a]
        ok &= 1000 * num >= 185 * den
        if a % 50 == 0 or a == 100:
            worst = min(worst, num / den)
    check(ok, "exact s_a >= 0.185/a")
    # uniqueness of the largest level for a >= 100: |N_K| - |N_{K-1}| >= s_a c_{2a} - 4^a > 0,
    # since c_{2a} >= 5^a/(4a+1) and 0.185 * 5^a > a (4a+1) 4^a for a >= 60 (the ratio of
    # consecutive terms of the right side over the left is (4/5)(a+1)(4a+5)/(a(4a+1)) < 1)
    check(185 * 5 ** 60 > 1000 * 60 * 241 * 4 ** 60 and
          all(4 * (a + 1) * (4 * a + 5) < 5 * a * (4 * a + 1) for a in range(60, 5000)) and
          4 * 61 * 245 < 5 * 60 * 241, "uniqueness inequality")
    print("   constants exact: beta=223/240, b=7/6, M=phi(1/2)<=0.7678, (A1/A0)^2 = %.6f, "
          "a*s_a >= %.4f for a >= 100 (proof); exact a*s_a >= %.4f on [100, %d] (-> 1/4); "
          "uniform step from a = 411   [%.0f s]" % (float(ratio2), float(kap), worst, AS,
                                                   time.time() - t0))


# ------------------------------------------------------ 6. computations ---

def part6(fails, big):
    t0 = time.time()
    for a in range(1, 9):
        ok, j, sizes = M_sperner_sym(4, a)
        check(ok, "(L_4,St_a) a=%d" % a)
    print("   (L_4, St_a), 1 <= a <= 8: order-matchings toward the first largest level (whole "
          "lattice, symmetrized)   [%.0f s]" % (time.time() - t0))
    t0 = time.time()
    n = 0
    for a in range(9, 81):
        es = list(band(4, a)) if (big and a <= 60) else fails.get(a, [])
        for e in es:
            check(D_sym(4, a, e) == 0, "D_4(%d,%d)" % (a, e))
            n += 1
    print("   D_4(a,e) by symmetrized max-flow at the %d pairs (9 <= a <= 80) %s   [%.0f s]"
          % (n, "of the whole band up to a = 60 and the failures of the criterion beyond" if big
             else "where the criterion fails", time.time() - t0))


def part7():
    t0 = time.time()
    small = []
    cs = [[1] for _ in range(5)]
    for a in range(1, 301):
        sizes = [0] * (5 * a + 5)
        for r in range(5):
            if r:
                cs[r] = mulrow(cs[r], r)
            for d, v in enumerate(cs[r]):
                sizes[r + d] += v
        K = Kof(4, a)
        top = max(sizes)
        jj = [k for k, v in enumerate(sizes) if v == top]
        uni = all(sizes[k] <= sizes[k + 1] for k in range(jj[0])) and \
            all(sizes[k] >= sizes[k + 1] for k in range(jj[-1], len(sizes) - 1))
        check(uni, "unimodal a=%d" % a)
        if a >= 10:
            check(jj == [K], "N_K unique largest a=%d" % a)
        elif a == 9:
            check(jj == [K - 1, K], "a=9: N_{K-1} = N_K largest")
        else:
            small.append("%d:%s(K=%d)" % (a, "/".join(map(str, jj)), K))
        if a in (9, 10, 11, 12):
            small.append("|N_K|(%d)=%d" % (a, top))
    print("   rank numbers of M_{4,a}, a <= 300: unimodal; N_K the unique largest level for a >= 10"
          " (a = 9: N_{K-1} = N_K);"
          " largest levels for a <= 8: %s   [%.0f s]" % (", ".join(small), time.time() - t0))


def main():
    t0 = time.time()
    big = "--big" in sys.argv
    AE, AS = (600, 3000) if big else (419, 1200)
    print("1. structural facts (brute force)")
    part1()
    print("2. the layer reduction; D_m on the band versus the largest level")
    part2(big)
    print("3. the displacement cascade (vectors and types, exact)")
    part3(big)
    print("4. the criterion")
    fails = part4(AE)
    print("5. the analytic lemma for [0,4]^a")
    part5(AS)
    print("6. computations for (L_4, St_a)")
    part6(fails, big)
    print("7. rank numbers of M_{4,a}")
    part7()
    print("   => D_4(a,e) on the band for every a >= 9 (criterion: exact a <= 419, analytic "
          "a >= 411; max-flow where it fails); with teo:L3todo, lema:capas and teo:induccion: "
          "(L_4, St_a) Sperner for every a")
    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all star6 checks passed")


if __name__ == "__main__":
    main()
