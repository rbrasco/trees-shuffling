#!/usr/bin/env python3
"""Checks for wip/round15/correlacion3 (the symmetric discrete row/column
correlation of obs:correlacion2b(iii) in latex/extensiones/extensiones_III_cadenas.tex):

    Omega_{X x Q}(K) * K^{nm} >= Omega_X(K)^m * Omega_Q(K)^n,

proved there whenever X or Q lies in the class T (posets built from a point by
disjoint unions and by adding a greatest or a least element; it contains all
rooted forests, in either orientation).

Posets are on {0,...,n-1}; down[i] is the bitmask of the elements < i.
All arithmetic is exact (integers and Fractions).  Checked:
  A. the symmetric inequality for all pairs of connected posets with
     2 <= |Q| <= |X| <= 4 and K <= 8; |X| = 5, 2 <= |Q| <= 3, K <= 6; and
     |X| = 5, |Q| = 4, K <= 4
     (the least ratio is 32/27, for the 2x2 grid and K = 2);
  B. the pairs with neither factor in T (not covered by the theorem):
     N x N, N x K22, K22 x K22 for K <= 9 and the 21 connected 5-element
     posets outside T against N and K22 for K <= 4;
  C. Omega_{X x Q}(K) computed twice: by multichains of order ideals of X x Q
     and by counting order-preserving maps Q -> L_K(X) (independent code);
  D. the bounded statement S(Q) (lema:S3): h(Q, L_{a,b}(Y)) >=
     prod_y pi_Q(b_y - a_y + 1) |L_{a,b}(Y)|^{|Q|}, for random Y, a <= b and
     all connected Q with <= 4 elements (in T: proved; N, K22: evidence);
  E. lema:riemann3 (discrete Riemann sums) on random exact data, its equality
     cases, and a counterexample when the weights d decrease;
  F. lema:PM3: Omega_Q(b)/C(b+m-1,m) nondecreasing and Omega_Q(b)/b^m
     nonincreasing, 1 <= b <= 12, for all posets with <= 6 elements (proved for
     T; the others are evidence);
  G. lema:estrella3 on random data, with P = Omega_{Q'} for random Q' in T;
  H. the class T: 8 of the 10 connected 4-element posets and 23 of the 44
     connected 5-element posets are in T;
  I. the geometric (q-) version gamma_{XxQ}(t) >= gamma_X(t)^m gamma_Q(t)^n,
     gamma_P(t) = (1-t)^{|P|} A_P(t), at t in {1/10, 1/3, 1/2, 2/3, 9/10} for
     all connected pairs with |X|, |Q| <= 3, and the failure of the naive
     coefficientwise form for (0,0,3) x (0,1,3);
  J. the counterexample to the extension to arbitrary sublattices of an
     arbitrary distributive lattice (obs:sublat3).
Exits with status 1 on any failure; prints "all correlation3 checks passed".
"""
import itertools
import random
import sys
from fractions import Fraction
from math import comb

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)


# ---------------------------------------------------------------- posets
def canon(n, down):
    best = None
    for p in itertools.permutations(range(n)):
        nd = [0] * n
        for i in range(n):
            mk = 0
            for j in range(n):
                if down[i] >> j & 1:
                    mk |= 1 << p[j]
            nd[p[i]] = mk
        t = tuple(nd)
        if best is None or t < best:
            best = t
    return best


def subideals(n, down):
    return [S for S in range(1 << n)
            if all((down[i] & ~S) == 0 for i in range(n) if S >> i & 1)]


def posets_upto(N):
    lev = {1: [(0,)]}
    for n in range(2, N + 1):
        s = set()
        for P in lev[n - 1]:
            for D in subideals(n - 1, P):
                s.add(canon(n, list(P) + [D]))
        lev[n] = sorted(s)
    return lev


def components(P):
    n = len(P)
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if P[i] >> j & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    seen, out = 0, []
    for s in range(n):
        if seen >> s & 1:
            continue
        c, fr = 1 << s, [s]
        while fr:
            i = fr.pop()
            for j in range(n):
                if adj[i] >> j & 1 and not c >> j & 1:
                    c |= 1 << j
                    fr.append(j)
        seen |= c
        out.append([i for i in range(n) if c >> i & 1])
    return out


def connected(P):
    return len(components(P)) == 1


def induced(P, els):
    idx = {e: k for k, e in enumerate(els)}
    return tuple(sum(1 << idx[j] for j in els if P[i] >> j & 1) for i in els)


_T = {}


def in_T(P):
    """Class T: point; disjoint unions; adding a greatest or a least element."""
    if P in _T:
        return _T[P]
    n = len(P)
    if n == 1:
        res = True
    else:
        cs = components(P)
        if len(cs) > 1:
            res = all(in_T(induced(P, c)) for c in cs)
        else:
            res = False
            for e in range(n):
                rest = [i for i in range(n) if i != e]
                top = P[e] == (1 << n) - 1 - (1 << e)
                bot = all(P[i] >> e & 1 for i in rest)
                if (top or bot) and in_T(induced(P, rest)):
                    res = True
    _T[P] = res
    return res


def product(X, Q):
    """X x Q on {0..nm-1}, (x, q) <-> x*m + q."""
    n, m = len(X), len(Q)
    d = []
    for x in range(n):
        for q in range(m):
            mk = 0
            for y in range(n):
                for r in range(m):
                    if (y, r) != (x, q) and (y == x or X[x] >> y & 1) and (r == q or Q[q] >> r & 1):
                        mk |= 1 << (y * m + r)
            d.append(mk)
    return d


def linext(down):
    n, order, done = len(down), [], 0
    while len(order) < n:
        for i in range(n):
            if not done >> i & 1 and down[i] & ~done == 0:
                order.append(i)
                done |= 1 << i
                break
    return order


def ideal_data(down):
    n = len(down)
    up = [0] * n
    for i in range(n):
        for j in range(n):
            if down[i] >> j & 1:
                up[j] |= 1 << i
    ideals, seen, k = [0], {0: 0}, 0
    while k < len(ideals):
        I = ideals[k]
        k += 1
        for i in range(n):
            if not I >> i & 1 and down[i] & ~I == 0:
                J = I | 1 << i
                if J not in seen:
                    seen[J] = len(ideals)
                    ideals.append(J)
    return up, ideals, seen


def omegas(down, Kmax):
    """[Omega_P(1), ..., Omega_P(Kmax)]: multichains of order ideals (method 1)."""
    n = len(down)
    up, ideals, seen = ideal_data(down)
    idxs = []
    for p in linext(down):
        bit = 1 << p
        idxs.append([(t, seen[I & ~bit]) for t, I in enumerate(ideals)
                     if I & bit and not up[p] & I])
    v = [1] * len(ideals)
    res = [1]
    for K in range(2, Kmax + 1):
        if K > 2:
            for lst in idxs:           # zeta transform over the ideal lattice
                for t, s in lst:
                    v[t] += v[s]
        res.append(sum(v))
    return res


def mono_bounded(Y, al, be):
    n = len(Y)
    return [g for g in itertools.product(*[range(al[i], be[i] + 1) for i in range(n)])
            if all(g[j] <= g[i] for i in range(n) for j in range(n) if Y[i] >> j & 1)]


def hom_count(Q, elts):
    """Number of order-preserving maps Q -> elts (componentwise order): method 2."""
    m = len(Q)
    order = linext(list(Q))
    leq = [[all(a <= b for a, b in zip(u, v)) for v in elts] for u in elts]
    E = len(elts)
    # transfer along the linear extension; state = images of the elements still needed
    later = []
    for k in range(m):
        need = set()
        for j in range(k + 1, m):
            for i in range(k + 1):
                if Q[order[j]] >> order[i] & 1:
                    need.add(order[i])
        later.append(sorted(need))
    states = {(): 1}
    for k, q in enumerate(order):
        prev = later[k - 1] if k else []
        new = {}
        for st, c in states.items():
            asg = dict(zip(prev, st))
            for g in range(E):
                if all(leq[asg[r]][g] for r in asg if Q[q] >> r & 1):
                    asg2 = dict(asg)
                    asg2[q] = g
                    key = tuple(asg2[r] for r in later[k])
                    new[key] = new.get(key, 0) + c
        states = new
    return sum(states.values())


def op(P):
    n = len(P)
    d = [0] * n
    for i in range(n):
        for j in range(n):
            if P[i] >> j & 1:
                d[j] |= 1 << i
    return tuple(d)


POSN = (0, 0, 1, 3)     # N: 0 < 2 > 1 < 3
K22 = (0, 0, 3, 3)      # 2 + 2 complete bipartite


# ---------------------------------------------------------------- lemmas
def riemann_lhs(P, d, r):
    S, U = 0, Fraction(0)
    for j in range(1, len(d) + 1):
        S += d[j - 1]
        U += Fraction(P[j - 1], j ** r) * d[j - 1] * S ** r
    return U, S


def riemann_rhs(P, S, r):
    B = len(P)
    return Fraction(S, B) ** (r + 1) * sum(P)


def star_sum(Y, al, be, Pi, r):
    """sum_{g in L} prod_y Pi(g_y - al_y + 1) |L cap down(g)|^r."""
    Ls = mono_bounded(Y, al, be)
    tot = Fraction(0)
    for g in Ls:
        v = sum(1 for h in Ls if all(a <= b for a, b in zip(h, g)))
        w = Fraction(1)
        for i in range(len(Y)):
            w *= Pi(g[i] - al[i] + 1)
        tot += w * v ** r
    return tot, len(Ls)


def rand_mono(Y, lo, hi, rng):
    n = len(Y)
    g = [rng.randint(lo, hi) for _ in range(n)]
    for i in linext(list(Y)):
        for j in range(n):
            if Y[i] >> j & 1:
                g[i] = max(g[i], g[j])
    return g


def series_A(down, D):
    """Coefficients 0..D-1 of A_P(t) (same strict-chain formula as gamma_exact)."""
    n = len(down)
    up, ideals, seen = ideal_data(down)
    full = (1 << n) - 1

    def mul(a, b):
        c = [0] * D
        for i, x in enumerate(a):
            if x:
                for j in range(D - i):
                    c[i + j] += x * b[j]
        return c
    F = {}
    for I in sorted(ideals, key=lambda I: -bin(I).count('1')):
        if I == full:
            F[I] = [1] + [0] * (D - 1)
            continue
        e = n - bin(I).count('1')
        geo = [1 if k > 0 and k % e == 0 else 0 for k in range(D)]
        s = [0] * D
        for J in ideals:
            if J != I and J & I == I:
                s = [x + y for x, y in zip(s, F[J])]
        F[I] = mul(geo, s)
    tot = [0] * D
    for v in F.values():
        tot = [x + y for x, y in zip(tot, v)]
    return tot, mul


def gamma_exact(down, t):
    """(1-t)^p A_P(t), A_P(t) = sum over order-preserving f: P -> N of t^{|f|}.
    A multichain I_0 <= I_1 <= ... of ideals, I_k = {f <= k}, ending at P,
    is a strict chain C_0 < ... < C_s = P with multiplicities >= 1."""
    n = len(down)
    up, ideals, seen = ideal_data(down)
    full = (1 << n) - 1
    order = sorted(ideals, key=lambda I: -bin(I).count('1'))
    F = {}
    for I in order:
        if I == full:
            F[I] = Fraction(1)
            continue
        x = t ** (n - bin(I).count('1'))
        s = sum(F[J] for J in ideals if J != I and J & I == I)
        F[I] = x / (1 - x) * s
    return (1 - t) ** n * sum(F.values())


# ---------------------------------------------------------------- main
def main():
    rng = random.Random(20261221)
    L = posets_upto(5)
    conn = {n: [P for P in L[n] if connected(P)] for n in L}
    single = {}
    for n in conn:
        for P in conn[n]:
            single[P] = omegas(list(P), 10)

    # H. the class T
    cT = {n: sum(in_T(P) for P in conn[n]) for n in conn}
    check(cT[4] == 8 and len(conn[4]) == 10, 'H: 4-element count %s' % cT[4])
    check(cT[5] == 23 and len(conn[5]) == 44, 'H: 5-element count %s' % cT[5])
    check(not in_T(POSN) and not in_T(K22), 'H: N, K22 should not be in T')
    check(all(in_T(P) for n in (1, 2, 3) for P in conn[n]), 'H: small posets')
    print('H: class T contains %d/%d connected 4-element and %d/%d 5-element posets'
          % (cT[4], len(conn[4]), cT[5], len(conn[5])))

    # A. symmetric inequality
    cntA, covered, worst = 0, 0, None
    jobs = [(n, m, 8) for n in range(2, 5) for m in range(2, n + 1)] + [(5, 2, 6), (5, 3, 6), (5, 4, 4)]
    for n, m, Kmax in jobs:
        for X in conn[n]:
            for Q in conn[m]:
                om = omegas(product(X, Q), Kmax)
                for K in range(2, Kmax + 1):
                    lhs = om[K - 1] * K ** (n * m)
                    rhs = single[X][K - 1] ** m * single[Q][K - 1] ** n
                    check(lhs >= rhs, 'A: %s %s K=%d' % (X, Q, K))
                    cntA += 1
                    covered += in_T(X) or in_T(Q)
                    r = Fraction(lhs, rhs)
                    if worst is None or r < worst[0]:
                        worst = (r, X, Q, K)
    check(worst[0] == Fraction(32, 27), 'A: least ratio %s' % worst[0])
    print('A: symmetric inequality holds for %d triples (X, Q, K) (%d covered by teo:simetrica3);'
          ' least ratio %s at X=%s, Q=%s, K=%d' % (cntA, covered, worst[0], worst[1], worst[2], worst[3]))

    # B. neither factor in T
    cntB = 0
    pairsB = [(POSN, POSN, 9), (POSN, K22, 9), (K22, K22, 9)]
    pairsB += [(X, Q, 4) for X in conn[5] if not in_T(X) for Q in (POSN, K22)]
    worstB = None
    for X, Q, Kmax in pairsB:
        n, m = len(X), len(Q)
        oX = single[X] if X in single else omegas(list(X), Kmax)
        om = omegas(product(X, Q), Kmax)
        for K in range(2, Kmax + 1):
            lhs = om[K - 1] * K ** (n * m)
            rhs = oX[K - 1] ** m * single[Q][K - 1] ** n
            check(lhs > rhs, 'B: %s %s K=%d' % (X, Q, K))
            cntB += 1
            r = Fraction(lhs, rhs)
            if worstB is None or r < worstB[0]:
                worstB = (r, X, Q, K)
    print('B: strict inequality for %d triples with X, Q not in T; least ratio %.6f (X=%s, Q=%s, K=%d)'
          % (cntB, float(worstB[0]), worstB[1], worstB[2], worstB[3]))

    # C. two independent computations of Omega_{XxQ}(K)
    cntC = 0
    for n in range(1, 4):
        for m in range(1, 4):
            for X in conn[n]:
                for Q in conn[m]:
                    om = omegas(product(X, Q), 4)
                    for K in range(1, 5):
                        LX = mono_bounded(X, [1] * n, [K] * n)
                        check(hom_count(Q, LX) == om[K - 1], 'C: %s %s %d' % (X, Q, K))
                        cntC += 1
    for X, Q in ((POSN, POSN), (POSN, K22), (K22, K22)):
        om = omegas(product(X, Q), 3)
        for K in (2, 3):
            LX = mono_bounded(X, [1] * 4, [K] * 4)
            check(hom_count(Q, LX) == om[K - 1], 'C: %s %s %d' % (X, Q, K))
            cntC += 1
    print('C: Omega_{XxQ}(K) agrees by two methods in %d cases' % cntC)

    # D. bounded statement S(Q)
    small = posets_upto(3)
    Qs = [Q for m in (2, 3, 4) for Q in conn[m]]
    pis = {}

    def piQ(Q, b):
        if (Q, b) not in pis:
            pis[(Q, b)] = Fraction(omegas(list(Q), b)[b - 1], b ** len(Q))
        return pis[(Q, b)]
    cntD = {True: 0, False: 0}
    for trial in range(70):
        ny = rng.randint(1, 3)
        Y = rng.choice(small[ny])
        al = rand_mono(Y, 1, 2, rng)
        be = [al[i] + rng.randint(0, 2) for i in range(ny)]
        for i in linext(list(Y)):
            for j in range(ny):
                if Y[i] >> j & 1:
                    be[i] = max(be[i], be[j])
        Ls = mono_bounded(Y, al, be)
        for Q in Qs:
            if len(Q) == 4 and len(Ls) > 30:
                continue
            rhs = Fraction(len(Ls) ** len(Q))
            for i in range(ny):
                rhs *= piQ(Q, be[i] - al[i] + 1)
            check(hom_count(Q, Ls) >= rhs, 'D: %s %s %s %s' % (Y, al, be, Q))
            cntD[in_T(Q)] += 1
    print('D: bounded statement S(Q) holds in %d cases with Q in T and %d with Q = N, K22'
          % (cntD[True], cntD[False]))

    # E. discrete Riemann-sum lemma
    cntE = 0
    for trial in range(1500):
        B, r = rng.randint(1, 7), rng.randint(0, 4)
        h = sorted(Fraction(rng.randint(1, 9), rng.randint(1, 3)) for _ in range(B))
        P = [comb(j + r - 1, r) * h[j - 1] for j in range(1, B + 1)]   # condition (P)
        d = sorted(Fraction(rng.randint(0, 6), rng.randint(1, 2)) for _ in range(B))
        U, S = riemann_lhs(P, d, r)
        check(U >= riemann_rhs(P, S, r), 'E: %s %s %s' % (P, d, r))
        cntE += 1
        dc = [d[-1]] * B                                                  # equality: d constant
        U, S = riemann_lhs(P, dc, r)
        check(U == riemann_rhs(P, S, r), 'E: equality %s %s' % (P, r))
    U, S = riemann_lhs([1, 4], [3, 2], 2)          # decreasing d, P(j) = j^2
    check(U == 77 and riemann_rhs([1, 4], S, 2) == Fraction(625, 8), 'E: counterexample')
    print('E: lema:riemann3 holds in %d random cases (equality for constant d); fails for'
          ' d = (3, 2), r = 2: 77 < 625/8' % cntE)

    # F. (P) and (M) for all posets with <= 6 elements
    cntF = 0
    L6 = posets_upto(6)
    for n in L6:
        for P in L6[n]:
            om = omegas(list(P), 13)
            for b in range(1, 13):
                check(om[b] * comb(b + n - 1, n) >= om[b - 1] * comb(b + n, n), 'F(P): %s %d' % (P, b))
                check(om[b] * b ** n <= om[b - 1] * (b + 1) ** n, 'F(M): %s %d' % (P, b))
                cntF += 1
    print('F: (P) and (M) hold for all %d posets with <= 6 elements, b <= 12 (%d checks each)'
          % (sum(len(v) for v in L6.values()), cntF))

    # G. star lemma with P = Omega_{Q'}
    cntG = 0
    QTs = [Q for m in (1, 2, 3) for Q in L[m] if in_T(Q)]
    for trial in range(120):
        Qp = rng.choice(QTs)
        r = len(Qp)
        omQ = omegas(list(Qp), 6)

        def Pi(j, omQ=omQ, r=r):
            return Fraction(omQ[j - 1], j ** r)

        def c(b, omQ=omQ, r=r):
            return Fraction(sum(omQ[:b]), b ** (r + 1))
        ny = rng.randint(1, 3)
        Y = rng.choice(small[ny])
        al = rand_mono(Y, 1, 2, rng)
        be = [al[i] + rng.randint(0, 2) for i in range(ny)]
        for i in linext(list(Y)):
            for j in range(ny):
                if Y[i] >> j & 1:
                    be[i] = max(be[i], be[j])
        lhs, size = star_sum(Y, al, be, Pi, r)
        rhs = Fraction(size ** (r + 1))
        for i in range(ny):
            rhs *= c(be[i] - al[i] + 1)
        check(lhs >= rhs, 'G: %s %s %s %s' % (Qp, Y, al, be))
        cntG += 1
    print('G: lema:estrella3 holds in %d random cases' % cntG)

    # I. geometric q-version
    cntI = 0
    ts = [Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(9, 10)]
    gcache = {}

    def gam(P, t):
        key = (tuple(P), t)
        if key not in gcache:
            gcache[key] = gamma_exact(list(P), t)
        return gcache[key]
    check(gam((0, 1), Fraction(1, 2)) == Fraction(2, 3), 'I: gamma of a 2-chain')
    for n in (2, 3):
        for m in range(2, n + 1):
            for X in conn[n]:
                for Q in conn[m]:
                    for t in ts:
                        lhs = gam(product(X, Q), t)
                        check(lhs > gam(X, t) ** m * gam(Q, t) ** n, 'I: %s %s %s' % (X, Q, t))
                        cntI += 1
    # naive coefficientwise form fails: [t^2] of A_{XxQ} - (1-t)^{nm} A_X^m A_Q^n < 0
    X, Q, D = (0, 0, 3), (0, 1, 3), 8
    a, mul = series_A(product(X, Q), D)
    b = [1] + [0] * (D - 1)
    for f, k in ((series_A(list(X), D)[0], 3), (series_A(list(Q), D)[0], 3), ([1, -1] + [0] * (D - 2), 9)):
        for _ in range(k):
            b = mul(b, f)
    diff = [x - y for x, y in zip(a, b)]
    check(diff[:3] == [0, 4, -8], 'I: coefficientwise %s' % diff[:4])
    chk, _ = series_A([0, 1], 6)
    check(chk == [1, 1, 2, 2, 3, 3], 'I: series of a 2-chain %s' % chk)
    print('I: geometric version holds (strictly) in %d cases; coefficientwise form fails'
          ' ([t^2] = -8 for (0,0,3) x (0,1,3))' % cntI)

    # J. arbitrary sublattices of an arbitrary distributive lattice: counterexample
    # D = J(P) for P = (0,0,3) (two minima below a maximum): {}, {0}, {1}, {0,1}, {0,1,2};
    # its sublattice {}, {0}, {1}, {0,1} (a square), Q = (0,0,3).
    Jfull = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1)]
    sq = Jfull[:4]
    Qv = (0, 0, 3)
    a = Fraction(hom_count(Qv, sq), len(sq) ** 3)
    b = Fraction(hom_count(Qv, Jfull), len(Jfull) ** 3)
    check(a < b and a / b == Fraction(125, 128), 'J: %s %s' % (a, b))
    print('J: h(Q,L)/|L|^m = %s for the square L inside D = J((0,0,3)), and %s for D' % (a, b))

    if FAIL:
        print('FAILURES (%d):' % len(FAIL))
        for f in FAIL[:30]:
            print('  ', f)
        sys.exit(1)
    print('all correlation3 checks passed')


if __name__ == '__main__':
    main()
