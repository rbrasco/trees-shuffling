#!/usr/bin/env python3
"""Checks for teo:correlacion2 in latex/extensiones/extensiones_III_cadenas.tex (positive
correlation of rows and columns of X x Q for two arbitrary finite posets).

Posets are on {0,...,n-1}; down[i] is the bitmask of the elements < i.
Checked (exact integer arithmetic):
  A. Theorem teo:correlacion2: (nm)! e(X)^m e(Q)^n <= e(X x Q) (n!)^m (m!)^n
     for all pairs of posets with 2 <= |X|, |Q| <= 4, and |X| = 5, |Q| <= 3
     (all posets up to isomorphism, generated here);
  B. Theorem teo:correlacion2disc: Omega_{XxQ}(K) (m!)^n >= Omega_X(K)^m e(Q)^n
     for |X|, |Q| <= 3, K <= 4, and |X| = 4, |Q| = 2, K <= 3;
  C. Lemma lema:marginales (log-supermodularity of the completion counts N_k)
     and Lemma lema:dominancia (dominance of the conditional laws) for all
     posets with <= 4 elements and K <= 3;
  D. Lemma lema:transporte: the law of the sequential quantile map T is uniform
     on L_K(X) (exact interval lengths) and T is monotone on the grid
     {1/6,...,6/6}^n, for all posets with <= 3 elements and K <= 3;
  E. the symmetric discrete inequality of Observation obs:correlacion2b(iii),
     Omega_{XxQ}(K) K^{nm} >= Omega_X(K)^m Omega_Q(K)^n, in the range of B;
  F. the counts certified in lean/ShuffleCorrelation2.lean.
Exits with status 1 on any failure.
"""
import itertools
import sys
from fractions import Fraction
from math import factorial

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)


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


def all_subideals(n, down):
    return [S for S in range(1 << n)
            if all((down[i] & ~S) == 0 for i in range(n) if S >> i & 1)]


def posets_upto(N):
    """All posets with 1..N elements up to isomorphism (add a maximal element)."""
    lev = {1: [(0,)]}
    for n in range(2, N + 1):
        s = set()
        for P in lev[n - 1]:
            for D in all_subideals(n - 1, P):
                s.add(canon(n, list(P) + [D]))
        lev[n] = sorted(s)
    return lev


def product(X, Q):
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


def ideals(down):
    """All order ideals (as bitmasks), by search from the empty set."""
    n = len(down)
    seen = {0}
    stack = [0]
    while stack:
        S = stack.pop()
        for p in range(n):
            if not S >> p & 1 and (down[p] & ~S) == 0:
                T = S | 1 << p
                if T not in seen:
                    seen.add(T)
                    stack.append(T)
    return sorted(seen)


def linext(down):
    n = len(down)
    cur = {0: 1}
    for _ in range(n):
        nxt = {}
        for S, c in cur.items():
            for p in range(n):
                if not S >> p & 1 and (down[p] & ~S) == 0:
                    T = S | 1 << p
                    nxt[T] = nxt.get(T, 0) + c
        cur = nxt
    return cur[(1 << n) - 1]


def omega(down, K):
    """Order polynomial: multichains of ideals of length K-1."""
    if K == 1:
        return 1
    J = ideals(down)
    c = {I: 1 for I in J}
    for _ in range(K - 2):
        c = {I: sum(v for J2, v in c.items() if J2 & ~I == 0) for I in J}
    return sum(c.values())


def monotone_maps(down, K):
    n = len(down)
    return [g for g in itertools.product(range(1, K + 1), repeat=n)
            if all(g[j] <= g[i] for i in range(n) for j in range(n) if down[i] >> j & 1)]


def completion_counts(down, K):
    n = len(down)
    L = monotone_maps(down, K)
    N = [dict() for _ in range(n + 1)]
    for g in L:
        for k in range(n + 1):
            N[k][g[:k]] = N[k].get(g[:k], 0) + 1
    return L, N


def check_lemmas(down, K):
    n = len(down)
    L, N = completion_counts(down, K)
    for k in range(n + 1):
        pts = list(itertools.product(range(1, K + 1), repeat=k))
        for a in pts:
            for b in pts:
                j = tuple(max(u, v) for u, v in zip(a, b))
                m = tuple(min(u, v) for u, v in zip(a, b))
                check(N[k].get(a, 0) * N[k].get(b, 0) <= N[k].get(j, 0) * N[k].get(m, 0),
                      'lema:marginales %s K=%d k=%d' % (down, K, k))
    for k in range(1, n + 1):
        pts = [a for a in itertools.product(range(1, K + 1), repeat=k - 1) if N[k - 1].get(a, 0) > 0]
        for a in pts:
            for b in pts:
                if all(u <= v for u, v in zip(a, b)):
                    for s in range(1, K + 1):
                        Fa = Fraction(sum(N[k].get(a + (t,), 0) for t in range(1, s + 1)), N[k - 1][a])
                        Fb = Fraction(sum(N[k].get(b + (t,), 0) for t in range(1, s + 1)), N[k - 1][b])
                        check(Fa >= Fb, 'lema:dominancia %s K=%d' % (down, K))
    return L, N


def T_map(N, K, y):
    a = ()
    for k in range(1, len(y) + 1):
        tot = N[k - 1][a]
        acc = 0
        for t in range(1, K + 1):
            acc += N[k].get(a + (t,), 0)
            if Fraction(acc, tot) >= y[k - 1]:
                break
        a = a + (t,)
    return a


def check_transport(down, K):
    n = len(down)
    L, N = completion_counts(down, K)
    # law: T(y) = g iff y_k lies in an interval of length N_k(g_{<=k}) / N_{k-1}(g_{<k})
    for g in L:
        pr = Fraction(1)
        for k in range(1, n + 1):
            pr *= Fraction(N[k][g[:k]], N[k - 1][g[:k - 1]])
        check(pr == Fraction(1, len(L)), 'lema:transporte (ley) %s K=%d' % (down, K))
    D = 6
    grid = list(itertools.product([Fraction(i, D) for i in range(1, D + 1)], repeat=n))
    img = {y: T_map(N, K, y) for y in grid}
    for y in grid:
        check(N[n].get(img[y], 0) == 1, 'lema:transporte (imagen) %s' % (down,))
    for y in grid:
        for z in grid:
            if all(u <= v for u, v in zip(y, z)):
                check(all(u <= v for u, v in zip(img[y], img[z])), 'lema:transporte (monotonia) %s K=%d' % (down, K))


def main():
    lev = posets_upto(5)
    allp = {n: [list(P) for P in lev[n]] for n in lev}
    # A
    cntA = 0
    worst = None
    pairs = [(n, m) for n in range(2, 5) for m in range(2, 5)] + [(5, 2), (5, 3)]
    for n, m in pairs:
        for X in allp[n]:
            eX = linext(X)
            for Q in allp[m]:
                eQ = linext(Q)
                e = linext(product(X, Q))
                lhs = factorial(n * m) * eX ** m * eQ ** n
                rhs = e * factorial(n) ** m * factorial(m) ** n
                check(lhs <= rhs, 'teo:correlacion2 X=%s Q=%s' % (X, Q))
                r = Fraction(rhs, lhs)
                if r > 1 and (worst is None or r < worst[0]):
                    worst = (r, X, Q)
                cntA += 1
    print('A: teo:correlacion2 holds for %d ordered pairs; least ratio > 1: %s for X=%s, Q=%s'
          % (cntA, worst[0], worst[1], worst[2]))
    # B and E
    cntB = 0
    rangeB = [(n, m, K) for n in range(1, 4) for m in range(1, 4) for K in range(1, 5)] + \
             [(4, 2, K) for K in range(1, 4)]
    for n, m, K in rangeB:
        for X in allp[n]:
            oX = omega(X, K)
            for Q in allp[m]:
                eQ = linext(Q)
                oXQ = omega(product(X, Q), K)
                check(oXQ * factorial(m) ** n >= oX ** m * eQ ** n,
                      'teo:correlacion2disc X=%s Q=%s K=%d' % (X, Q, K))
                check(oXQ * K ** (n * m) >= oX ** m * omega(Q, K) ** n,
                      'simetrica X=%s Q=%s K=%d' % (X, Q, K))
                cntB += 1
    print('B, E: discrete inequality and symmetric version hold for %d triples (X, Q, K)' % cntB)
    # C
    cntC = 0
    for n in range(1, 5):
        for X in allp[n]:
            for K in range(1, 4):
                check_lemmas(X, K)
                cntC += 1
    print('C: lema:marginales and lema:dominancia hold for %d pairs (X, K)' % cntC)
    # D
    cntD = 0
    for n in range(1, 4):
        for X in allp[n]:
            for K in range(1, 4):
                check_transport(X, K)
                cntD += 1
    print('D: lema:transporte (law and monotonicity on a grid) holds for %d pairs (X, K)' % cntD)
    # F: Lean certificates (N: 0<2, 0<3, 1<3; K22: 0,1 < 2,3)
    Np = [0, 0, 1, 3]
    K22 = [0, 0, 3, 3]
    check(linext(Np) == 5 and linext(K22) == 4, 'e(N), e(K22)')
    check(linext(product(Np, Np)) == 357660436, 'e(N x N)')
    check(linext(product(Np, K22)) == 187231256, 'e(N x K22)')
    check(linext(product(K22, K22)) == 101977088, 'e(K22 x K22)')
    print('F: e(N x N) = %d, e(N x K22) = %d, e(K22 x K22) = %d'
          % (linext(product(Np, Np)), linext(product(Np, K22)), linext(product(K22, K22))))
    if FAIL:
        print('FAILURES (%d):' % len(FAIL))
        for f in FAIL[:20]:
            print('  ', f)
        sys.exit(1)
    print('all checks passed')


if __name__ == '__main__':
    main()
