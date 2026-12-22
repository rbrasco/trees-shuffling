#!/usr/bin/env python3
"""Checks for wip/round17/cor4 (the symmetric discrete row/column correlation
conj:simetrica3 of latex/extensiones/extensiones_III_cadenas.tex beyond the arborescent class):

    F_{X,Q}(K) = Omega_{X x Q}(K) K^{nm} - Omega_X(K)^m Omega_Q(K)^n >= 0.

Posets are on {0,...,n-1}; down[i] is the bitmask of the elements < i (as in
scripts/shuffle_correlation3.py, whose poset helpers are imported).  All arithmetic is
exact (integers and Fractions).  Checked:

  A. polynomial certificates (teo:pequenosC4): for every pair of connected posets
     outside the arborescent class T with at most 5 elements each (N, K22 and the 21
     connected 5-element ones: 3 + 42 + 231 = 276 unordered pairs) the polynomial
     F_{X,Q}(1+z) has nonnegative coefficients and positive leading coefficient, so
     F_{X,Q}(K) >= 0 for every real K >= 1;  with --big also the 344 pairs
     (6-element connected outside T: 172 of the 238 connected ones) x {N, K22}, and the 759 pairs of connected
     5-element posets with a factor in T (exactly four of them need the shift K = 2 + z,
     among them (Lambda_4, K_{3,2})); for every certified pair deg F_{X,Q} = 2nm exactly,
     i.e. teo:correlacion2 is strict for it;
  B. the order polynomials used in A, computed twice: by multichains of order ideals
     (interpolated at K = 0..nm and checked at two more points) and, for small K, by
     counting order-preserving maps Q -> L_K(X) (independent code);
  C. lema:bloquesC4: varpi_Q(b) = (1/m!) sum_sigma P_b(R_Q(sigma)) for all posets with
     at most 5 elements and b <= 5; prop:bloquesC4: P_b(k) is nonincreasing in b for every
     composition k of m <= 11 (polynomial certificates, all b >= 1), hence (M) for all
     posets with at most 11 elements; and the failure for k = (1^5, 2, 1^5), b = 2, 3
     (computed twice: formula and brute force over [b]^12);
  D. obs:fallosC4: exact counterexamples (each computed by two methods) to
     (a) the Riemann-type inequality (R_{r,k}) for increasing laws, (r,k) = (2,2),
         (3,2), (1,2);
     (b) the layer inequality t(Q, L) >= varpi_Q(B) t(Q, D) (Q = Lambda_2, D = J(Lambda_2),
         e = (ab, ..., ab, top), first at B = 47);
     (c) the bounds varying along Q (Q = C2, Y = Lambda_2);
     (d) monotonicity under adding one relation to Q (K22 -> A2 + C2; the exact values
         of R_L are checked, and the inequality by both methods);
  E. conj:monotonaC4 (monotonicity of the correlation ratio when a maximal element is
     added to Q): all X connected with 2..4 elements, all Q with 2..5 elements,
     |X||Q| <= 16, K <= 6; and the bounded form on random lattices L_{a,b}(Y);
  F. the integer polynomials D*F_{X,Q} used by lean/ShuffleCorrelation4.lean.
Exits with status 1 on any failure; prints "all correlation4 checks passed".
Usage: python3 scripts/shuffle_correlation4.py [--big] [--lean]
"""
import itertools
import os
import random
import sys
import time
from fractions import Fraction
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_correlation3 import (posets_upto, connected, product, omegas, in_T,  # noqa: E402
                                  hom_count, mono_bounded, induced, canon)

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg, flush=True)


POSN = (0, 0, 1, 3)     # N: 0 < 2 > 1 < 3
K22 = (0, 0, 3, 3)      # two minima below two maxima
LAM2 = (0, 0, 3)        # Lambda_2: two minima below a maximum
C2 = (0, 1)


# ------------------------------------------------------------ polynomials
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def padd(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def ppow(a, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, a)
    return r


def peval(a, x):
    s = 0
    for c in reversed(a):
        s = s * x + c
    return s


def pshift(a, k):
    """coefficients of a(k + z)"""
    r = [0]
    for c in reversed(a):
        r = pmul(r, [k, 1])
        r[0] += c
    return r


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def interp(vals):
    """vals[k] = p(k), k = 0..d  ->  monomial coefficients (Fractions)."""
    d = len(vals) - 1
    diffs = [list(vals)]
    for _ in range(d):
        diffs.append([diffs[-1][i + 1] - diffs[-1][i] for i in range(len(diffs[-1]) - 1)])
    poly = [Fraction(0)] * (d + 1)
    for j in range(d + 1):
        c = [Fraction(1)]
        for i in range(j):
            c = pmul(c, [Fraction(-i), Fraction(1)])
        for t, x in enumerate(c):
            poly[t] += Fraction(diffs[j][0]) * x / factorial(j)
    return poly


_OP = {}


def ordpoly(P):
    """Omega_P as a polynomial; interpolated at 0..|P|, checked at |P|+1, |P|+2."""
    P = tuple(P)
    if P not in _OP:
        d = len(P)
        vals = [0] + omegas(list(P), d + 2)
        poly = interp(vals[:d + 1])
        check(all(peval(poly, k) == vals[k] for k in range(d + 3)), f"ordpoly degree {P}")
        _OP[P] = poly
    return _OP[P]


def Fpoly(X, Q):
    n, m = len(X), len(Q)
    lhs = [Fraction(0)] * (n * m) + ordpoly(product(X, Q))
    rhs = pmul(ppow(ordpoly(X), m), ppow(ordpoly(Q), n))
    return trim(padd(lhs, rhs, -1))


def certify(X, Q, shifts=(1, 2)):
    """least k in shifts with F(k+z) >= 0 coefficientwise, F(1..k) >= 0 and positive
    leading coefficient; None if none works."""
    Fp = Fpoly(X, Q)
    if not Fp:
        return 0
    # degree exactly 2nm: the coefficient of K^{2nm} (Theorem teo:correlacion2) is nonzero
    check(len(Fp) == 2 * len(X) * len(Q) + 1, f"deg F = 2nm for {X} x {Q}")
    if Fp[-1] <= 0:
        return None
    for k in shifts:
        if all(c >= 0 for c in pshift(Fp, k)) and all(peval(Fp, K) >= 0 for K in range(1, k + 1)):
            return k
    return None


# ------------------------------------------------------------ A, B
def part_AB(big):
    t0 = time.time()
    lev = posets_upto(5)
    five = [P for P in lev[5] if connected(P) and not in_T(P)]
    check(len(five) == 21, "21 connected 5-element posets outside T")
    small = [POSN, K22]
    pairs = [(POSN, POSN), (POSN, K22), (K22, K22)]
    pairs += [(X, Q) for X in five for Q in small]
    pairs += [(five[i], five[j]) for i in range(21) for j in range(i, 21)]
    check(len(pairs) == 276, "276 pairs")
    for X, Q in pairs:
        check(certify(X, Q, (1,)) == 1, f"certificate F(1+z) >= 0 for {X} x {Q}")
    print(f"A: {len(pairs)} pairs certified with shift 1 ({time.time() - t0:.1f}s)", flush=True)
    # B: independent counts Omega_{X x Q}(K) = |Hom(Q, L_K(X))|
    for X, Q, Ks in [(POSN, POSN, (2, 3)), (POSN, K22, (2, 3)), (K22, K22, (2, 3)),
                     (five[0], POSN, (2,)), (five[7], K22, (2,)), (five[3], five[11], (2,))]:
        n = len(X)
        for K in Ks:
            L = mono_bounded(X, [1] * n, [K] * n)
            check(hom_count(Q, L) == peval(ordpoly(product(X, Q)), K), f"B: {X} x {Q} at K={K}")
    # sanity: values of F at small K agree with direct numbers
    for X, Q in pairs[:3]:
        n, m = len(X), len(Q)
        for K in range(1, 6):
            a = omegas(list(product(X, Q)), K)[-1] * K ** (n * m)
            b = omegas(list(X), K)[-1] ** m * omegas(list(Q), K)[-1] ** n
            check(peval(Fpoly(X, Q), K) == a - b, f"B: F value {X} {Q} {K}")
    if big:
        t0 = time.time()
        lev6 = posets_upto(6)
        six = [P for P in lev6[6] if connected(P) and not in_T(P)]
        c6 = sum(1 for P in lev6[6] if connected(P))
        check(c6 == 238 and len(six) == 172, "238 connected 6-element posets, 172 outside T")
        for X in six:
            for Q in small:
                check(certify(X, Q, (1,)) == 1, f"certificate {X} x {Q}")
        print(f"A(big): 344 pairs 6 x 4 certified ({time.time() - t0:.1f}s)", flush=True)
        t0 = time.time()
        c5 = [P for P in lev[5] if connected(P)]
        cnt = {1: 0, 2: 0}
        for i in range(len(c5)):
            for j in range(i, len(c5)):
                if in_T(c5[i]) or in_T(c5[j]):
                    k = certify(c5[i], c5[j], (1, 2))
                    check(k in (1, 2), f"certificate {c5[i]} x {c5[j]}")
                    if k in cnt:
                        cnt[k] += 1
        check(cnt[1] + cnt[2] == 759 and cnt[2] == 4, "759 pairs with a factor in T, four need shift 2")
        LAM4, K32 = (0, 0, 0, 0, 15), (0, 0, 0, 7, 7)   # A4 + 1 and A3 + A2 (ordinal sums)
        check(in_T(LAM4) and not in_T(K32) and certify(LAM4, K32, (1, 2)) == 2,
              "(Lambda_4, K_{3,2}) needs shift 2")
        print(f"A(big): 759 pairs 5 x 5 with a factor in T: shift 1 for {cnt[1]}, "
              f"shift 2 for {cnt[2]} ({time.time() - t0:.1f}s)", flush=True)


# ------------------------------------------------------------ C: (M) via blocks
def blocks_of(Q, sigma):
    """composition of the sorted positions forced together by sigma (sigma[i] = element
    at sorted position i)."""
    m = len(Q)
    pos = {q: i for i, q in enumerate(sigma)}
    need = [False] * (m - 1)          # gap i between positions i and i+1
    for q in range(m):
        for p in range(m):
            if Q[q] >> p & 1 and pos[p] > pos[q]:     # p < q in Q but sorted after q
                for g in range(pos[q], pos[p]):
                    need[g] = True
    ks, cur = [], 1
    for g in range(m - 1):
        if need[g]:
            cur += 1
        else:
            ks.append(cur)
            cur = 1
    ks.append(cur)
    return tuple(ks)


def a_coeffs(ks):
    """N_b(k) = sum_j a_j C(b, j): a_j = m! sum over splittings of the blocks into j
    nonempty consecutive groups of prod 1/(group size)!."""
    ell, m = len(ks), sum(ks)
    pre = [0]
    for k in ks:
        pre.append(pre[-1] + k)
    dp = [[Fraction(0)] * (ell + 1) for _ in range(ell + 1)]
    dp[0][0] = Fraction(1)
    for i in range(1, ell + 1):
        for j in range(1, i + 1):
            dp[i][j] = sum(dp[i0][j - 1] / factorial(pre[i] - pre[i0]) for i0 in range(j - 1, i))
    return [dp[ell][j] * factorial(m) for j in range(ell + 1)]


def Nb(ks, b):
    a = a_coeffs(ks)
    return sum(a[j] * comb(b, j) for j in range(len(a)))


def Pb(ks, b):
    return Fraction(Nb(ks, b), b ** sum(ks))


def Nb_brute(ks, b):
    m = len(ks) and sum(ks)
    cuts = set()
    s = 0
    for k in ks:
        for i in range(s + 1, s + k):
            cuts.add(i - 1)          # gap between sorted positions i-1 and i must be unsplit
        s += k
    cnt = 0
    for f in itertools.product(range(b), repeat=m):
        g = sorted(f)
        if all(g[i] == g[i + 1] for i in cuts):
            cnt += 1
    return cnt


def Npoly(ks, sh=0):
    """N_{b+sh}(k) as a polynomial in b."""
    a = a_coeffs(ks)
    r = [Fraction(0)]
    for j, aj in enumerate(a):
        c = [Fraction(1)]
        for i in range(j):
            c = pmul(c, [Fraction(sh - i), Fraction(1)])
        r = padd(r, [aj * x / factorial(j) for x in c])
    return r


def compositions(m):
    if m == 0:
        yield ()
        return
    for k in range(1, m + 1):
        for r in compositions(m - k):
            yield (k,) + r


def part_C():
    t0 = time.time()
    lev = posets_upto(5)
    # lema:bloquesC4
    for n in range(1, 6):
        for Q in lev[n]:
            om = omegas(list(Q), 5)
            for b in range(1, 6):
                s = sum(Pb(blocks_of(Q, sg), b) for sg in itertools.permutations(range(n)))
                check(s / factorial(n) == Fraction(om[b - 1], b ** n), f"C: block formula {Q} b={b}")
    # brute force for the block counts
    for ks in [(2, 1), (1, 2, 1), (3, 1, 2), (2, 2)]:
        for b in range(1, 5):
            check(Nb(ks, b) == Nb_brute(ks, b), f"C: N_b brute {ks} {b}")
    # prop:bloquesC4: G(b) = N_b (b+1)^m - N_{b+1} b^m >= 0 for all b >= 1
    maxshift, count = 0, 0
    for m in range(2, 12):
        for ks in compositions(m):
            G = trim(padd(pmul(Npoly(ks), ppow([1, 1], m)), pmul(Npoly(ks, 1), ppow([0, 1], m)), -1))
            count += 1
            if not G:
                check(all(k == 1 for k in ks), f"C: G = 0 only for singletons {ks}")
                continue
            ok = False
            for k in (1, 2, 3, 4):
                if all(c >= 0 for c in pshift(G, k)) and all(peval(G, b) >= 0 for b in range(1, k)):
                    ok = True
                    maxshift = max(maxshift, k)
                    break
            check(ok and G[-1] > 0, f"C: block monotonicity {ks}")
    check(count == 2 ** 11 - 2, "C: number of compositions")
    # failure at m = 12
    ks = (1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1)
    p2, p3 = Pb(ks, 2), Pb(ks, 3)
    check(p2 == Fraction(793, 1024) and p3 == Fraction(138031, 177147) and p3 > p2, "C: m=12 failure")
    check(Nb_brute(ks, 2) == 793 * 4 and Nb_brute(ks, 3) == 138031 * 3, "C: m=12 failure (brute force)")
    print(f"C: block formula, {count} compositions (shift <= {maxshift}), m=12 failure "
          f"({time.time() - t0:.1f}s)", flush=True)


# ------------------------------------------------------------ D: failures
def part_D():
    t0 = time.time()
    leq = lambda u, v: all(x <= y for x, y in zip(u, v))
    # (a) (R_{r,k}) for increasing laws

    def RK(d, r, k):
        B = len(d)
        S = [0]
        for x in d:
            S.append(S[-1] + x)
        tot = S[B]
        lhs = sum(S[s] ** r * ((tot - S[s - 1]) ** k - (tot - S[s]) ** k) for s in range(1, B + 1))
        om = sum(s ** r * ((B - s + 1) ** k - (B - s) ** k) for s in range(1, B + 1))
        return lhs * B ** (r + k), om * tot ** (r + k)

    def RK_brute(d, r, k):
        B = len(d)
        lhs = 0
        for t in itertools.product(range(B), repeat=k):
            w = 1
            for x in t:
                w *= d[x]
            lhs += w * sum(d[:min(t) + 1]) ** r
        om = sum(min(t) ** r for t in itertools.product(range(1, B + 1), repeat=k))
        check(om == omegas([0] * r + [(1 << r) - 1] * k, B)[-1], f"D(a): Omega K_{{{r},{k}}}")
        return lhs * B ** (r + k), om * sum(d) ** (r + k)

    for d, r, k in [((3, 3, 3, 3, 4), 2, 2), ((100,) * 6 + (101,), 3, 2), ((2, 3), 1, 2)]:
        a, b = RK(d, r, k)
        check(a < b and (a, b) == RK_brute(d, r, k), f"D(a): (R_{r},{k}) fails for d={d}")
    a, b = RK((3, 3, 3, 3, 4), 2, 2)
    check(Fraction(a, b) == Fraction(1015375, 1015808), "D(a): ratio for K22")
    # (b) layer inequality: D = J(Lambda_2) as 0/1 vectors (a, b, c), c = 1 => a = b = 1
    D = [g for g in mono_bounded((0, 0, 0), [0, 0, 0], [1, 1, 1]) if not (g[2] == 1 and (g[0] == 0 or g[1] == 0))]
    check(len(D) == 5, "D(b): |J(Lambda_2)| = 5")
    tD = Fraction(hom_count(LAM2, D), 125)
    check(tD == Fraction(2, 5), "D(b): t(Lambda_2, D) = 2/5")
    first = None
    for B in range(2, 61):
        lhs = Fraction(25 * (B - 1) * B * (2 * B - 1) // 6 + 25 * B * B + (4 * B + 1) ** 2, (4 * B + 1) ** 3)
        rhs = tD * Fraction(B * (B + 1) * (2 * B + 1), 6 * B ** 3)
        if lhs < rhs and first is None:
            first = B
    check(first == 47, "D(b): first failure at B = 47")
    # for all B: G(B) = 30 B^3 (4B+1)^3 (rhs - lhs) is a polynomial; G(47 + z) >= 0 coefficientwise
    Ssum = [Fraction(25 * c, 6) for c in pmul(pmul([-1, 1], [0, 1]), [-1, 2])]
    Ssum = padd(padd(Ssum, [0, 0, 25]), pmul([1, 4], [1, 4]))
    G = pmul([2 * x for x in pmul(pmul([0, 1], [1, 1]), [1, 2])], ppow([1, 4], 3))
    G = trim(padd(G, pmul([30 * x for x in Ssum], [0, 0, 0, 1]), -1))
    check(G[-1] > 0 and all(c >= 0 for c in pshift(G, 47)) and peval(G, 47) > 0
          and all(peval(G, B) <= 0 for B in range(1, 47)), "D(b): fails exactly for B >= 47")
    for B in (46, 47):
        es = [(1, 1, 0)] * (B - 1) + [(1, 1, 1)]
        L = [g + (t,) for t in range(B) for g in D if leq(g, es[t])]
        h1 = hom_count(LAM2, L)
        h2 = sum(sum(1 for u in L if leq(u, z)) ** 2 for z in L)
        h3 = 25 * (B - 1) * B * (2 * B - 1) // 6 + 25 * B * B + (4 * B + 1) ** 2
        check(h1 == h2 == h3, f"D(b): three counts agree at B={B}")
        lhs = Fraction(h1, len(L) ** 3)
        rhs = tD * Fraction(omegas(list(LAM2), B)[-1], B ** 3)
        check((lhs < rhs) == (B == 47), f"D(b): failure exactly from B=47 ({B})")
    # (c) bounds varying along Q: Q = C2, Y = Lambda_2^op-like (0,0,3), counterexample
    Yd, m = (0, 0, 3), 2
    A = [0, 1, 0, 1, 2, 2]
    Bd = [2, 3, 1, 1, 2, 3]
    P = product(Yd, C2)
    Nn = len(mono_bounded(P, A, Bd))
    V = 1
    for i in range(6):
        V *= Bd[i] - A[i] + 1
    R = 1
    for q in range(m):
        R *= len(mono_bounded(Yd, [A[y * m + q] for y in range(3)], [Bd[y * m + q] for y in range(3)]))
    Cc = 1
    for y in range(3):
        Cc *= len(mono_bounded(C2, [A[y * m + q] for q in range(m)], [Bd[y * m + q] for q in range(m)]))
    # second method: brute force over the box
    cnt = [0, 0, 0]
    for f in itertools.product(*[range(A[i], Bd[i] + 1) for i in range(6)]):
        rows = all(all(f[yp * m + q] <= f[y * m + q] for y in range(3) for yp in range(3) if Yd[y] >> yp & 1)
                   for q in range(m))
        cols = all(f[y * m] <= f[y * m + 1] for y in range(3))
        cnt[0] += rows and cols
        cnt[1] += rows
        cnt[2] += cols
    check((Nn, R, Cc) == tuple(cnt) and Nn * V < R * Cc and Fraction(Nn * V, R * Cc) == Fraction(39, 40),
          "D(c): varying bounds counterexample")
    # (d) adding one relation to Q: K22 -> A2 + C2, Y = Lambda_2^op ... (from the search)
    Y, al, be = (0, 1, 1), [0, 0, 0], [1, 3, 3]
    L = mono_bounded(Y, al, be)
    w = [be[i] - al[i] + 1 for i in range(3)]

    def ratio(Q, method):
        if method == 0:
            h = hom_count(Q, L)
        else:   # count order-preserving maps of the product Y x Q with bounds
            P = product(Y, Q)
            m = len(Q)
            h = len(mono_bounded(P, [al[i // m] for i in range(3 * m)], [be[i // m] for i in range(3 * m)]))
        p = Fraction(1)
        for x in w:
            p *= Fraction(omegas(list(Q), x)[-1], x ** len(Q))
        return Fraction(h, len(L) ** len(Q)) / p

    Qa, Qb = K22, (0, 0, 3, 7)
    check((ratio(Qa, 0), ratio(Qb, 0)) == (Fraction(5624823808, 3349609375), Fraction(1208090624, 732421875)),
          "D(d): exact R_L values")
    for meth in (0, 1):
        check(ratio(Qb, meth) < ratio(Qa, meth), f"D(d): adding c<d to K22 lowers the ratio (method {meth})")
    print(f"D: counterexamples verified ({time.time() - t0:.1f}s)", flush=True)


# ------------------------------------------------------------ E: monotone ratio
def part_E():
    t0 = time.time()
    lev = posets_upto(5)
    KM = 6
    OM = {}

    def om(P):
        P = tuple(P)
        if P not in OM:
            OM[P] = [1] + omegas(list(P), KM)
        return OM[P]

    def rho(X, Q, K):
        n, m = len(X), len(Q)
        return Fraction(om(product(X, Q))[K] * K ** (n * m), om(X)[K] ** m * om(Q)[K] ** n)

    Xs = [P for n in (2, 3, 4) for P in lev[n] if connected(P)]
    Qs = [P for n in (2, 3, 4, 5) for P in lev[n]]
    tot = 0
    for X in Xs:
        for Q in Qs:
            if len(X) * len(Q) > 16:
                continue
            m = len(Q)
            for r in range(m):
                if any(Q[i] >> r & 1 for i in range(m)):
                    continue
                Qp = canon(m - 1, list(induced(Q, [i for i in range(m) if i != r])))
                for K in range(2, KM + 1):
                    tot += 1
                    check(rho(X, Q, K) >= rho(X, Qp, K), f"E: monotone ratio {X} {Q} {r} {K}")
    check(tot == 5800, "E: number of sym cases")
    # bounded form on random lattices
    rng = random.Random(17)
    lev4 = posets_upto(4)
    allQ = [P for n in (2, 3, 4) for P in lev4[n]]

    def rm(P, lo, hi):
        n = len(P)
        while True:
            g = [rng.randint(lo, hi) for _ in range(n)]
            if all(g[j] <= g[i] for i in range(n) for j in range(n) if P[i] >> j & 1):
                return g

    VP = {}

    def varpi(Q, x):
        if (Q, x) not in VP:
            VP[(Q, x)] = Fraction(omegas(list(Q), x)[-1], x ** len(Q))
        return VP[(Q, x)]

    tb = 0
    while tb < 2000:
        Y = rng.choice(lev4[rng.choice([2, 3, 4])])
        n = len(Y)
        al = rm(Y, 0, 1)
        be = rm(Y, 0, 3)
        if not all(al[i] <= be[i] for i in range(n)):
            continue
        L = mono_bounded(Y, al, be)
        if not 3 <= len(L) <= 30:
            continue
        w = [be[i] - al[i] + 1 for i in range(n)]
        T = {(): Fraction(1)}

        def R(Q):
            if Q not in T:
                p = Fraction(1)
                for x in w:
                    p *= varpi(Q, x)
                T[Q] = Fraction(hom_count(Q, L), len(L) ** len(Q)) / p
            return T[Q]
        for Q in allQ:
            m = len(Q)
            for r in range(m):
                if any(Q[i] >> r & 1 for i in range(m)):
                    continue
                Qp = canon(m - 1, list(induced(Q, [i for i in range(m) if i != r]))) if m > 1 else ()
                if len(Qp) == 1:
                    Qp = ()
                tb += 1
                check(R(Q) >= (R(Qp) if Qp else 1), f"E: bounded monotone ratio {Q} {r} {Y} {al} {be}")
    print(f"E: {tot} symmetric and {tb} bounded cases ({time.time() - t0:.1f}s)", flush=True)


# ------------------------------------------------------------ F: data for Lean
def lean_data():
    from math import lcm
    out = []
    for name, X, Q in [("FNN", POSN, POSN), ("FNK", POSN, K22), ("FKK", K22, K22)]:
        Fp = Fpoly(X, Q)
        D = 1
        for c in Fp:
            D = lcm(D, c.denominator)
        ints = [int(c * D) for c in Fp]
        out.append(f"/-- `{D} * F` for {name} (coefficients of `K^0, K^1, ...`). -/\n"
                   f"def {name} : List Int := {ints}\n")
        out.append(f"def {name}den : Int := {D}\n")
    return "\n".join(out)


def main():
    big = "--big" in sys.argv
    if "--lean" in sys.argv:
        print(lean_data())
        return
    t0 = time.time()
    part_AB(big)
    part_C()
    part_D()
    part_E()
    if FAIL:
        print(f"{len(FAIL)} FAILURES")
        sys.exit(1)
    print(f"all correlation4 checks passed ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
