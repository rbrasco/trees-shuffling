"""Positive correlation of rows and columns in P_{S,T} = V(S)^op x V(T)
(teo:correlacion in latex/extensiones/extensiones_III_cadenas.tex; Lean: lean/ShuffleCorrelation.lean).

Theorem: for a rooted forest S and any finite poset Q (m elements),
    e(V(S)^op x Q) / (n_S m)!  >=  prod_v h_v^{-m} * (e(Q)/m!)^{n_S}.
For Q = V(T) this is e(S,T) >= (n_S n_T)! / prod_{v,w} h_v h_w (preg:correlacion).

Checks (exit status 1 on any failure):
  * the inequality on all pairs of trees with <= 6 vertices each and
    n_S n_T <= 20, and on random pairs of larger trees (n_S n_T <= 30);
  * S a random rooted tree, Q a random poset;
  * the variant for an arbitrary poset S, with h_a replaced by the up-set
    size u_a, and e(S) >= n!/prod u_a;
  * the multiplicative change of variables: if y_{a,q} = U^{1/h_a} are
    independent, x_{v,q} = prod_{a <= v} y_{a,q} always has ordered rows, and
    the frequency of "ordered columns" matches P(C | R) = e(P) prod h^m / N!
    (Monte Carlo, fixed seed, 5 sigma);
  * the q-analogue: A_{V(S) x Q}(t) >= prod_a A_Q(t^{h_a}) coefficientwise up
    to a fixed degree, where A_X(t) = sum over order-preserving f: X -> N of
    t^{|f|}; and the lifting g -> f, f(v,q) = sum_{a<=v} g(a,q), is injective,
    order-preserving and has |f| = sum_a h_a |g_a| on all small cases.
Reports (no failure) the correlation for two arbitrary random posets.
"""
import os
import random
import sys
from fractions import Fraction
from itertools import product as iproduct
from math import factorial, prod, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_chains import e, rooted, hooks, parents, leq, count_linext  # noqa: E402

FAIL = []


def check(name, cond):
    print(("  ok  " if cond else "  FAIL ") + name)
    if not cond:
        FAIL.append(name)


def nv(t):
    return len(parents(t))


def rand_tree(n, rng):
    return [-1] + [rng.randrange(v) for v in range(1, n)]


def anc(par):
    """anc[a][v]: a <= v in V(S) (a is an ancestor of v, or a = v)."""
    n = len(par)
    le = [[False] * n for _ in range(n)]
    for v in range(n):
        u = v
        while u != -1:
            le[u][v] = True
            u = par[u]
    return le


def rand_poset(n, rng):
    pr = rng.random()
    rel = [[i == j for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < pr:
                rel[i][j] = True
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if rel[i][k] and rel[k][j]:
                    rel[i][j] = True
    return rel


def ext_of(le):
    n = len(le)
    return count_linext(n, [sum(1 << i for i in range(n) if i != j and le[i][j]) for j in range(n)])


def ext_prod_op(leS, leQ):
    """e(V(S)^op x Q): (v,q) <= (v',q') iff v' <= v in S and q <= q' in Q."""
    n, m = len(leS), len(leQ)
    below = [0] * (n * m)
    for v in range(n):
        for q in range(m):
            for v2 in range(n):
                for q2 in range(m):
                    if (v2, q2) != (v, q) and leS[v][v2] and leQ[q2][q]:
                        below[v * m + q] |= 1 << (v2 * m + q2)
    return count_linext(n * m, below)


def bound(u, eQ, m):
    n = len(u)
    return Fraction(factorial(n * m), prod(u) ** m) * Fraction(eQ, factorial(m)) ** n


def main():
    rng = random.Random(20261220)

    print("== e(S,T) >= (n_S n_T)! / prod h_v h_w, trees")
    trees6 = [t for n in range(1, 7) for t in rooted(n)]
    pairs = [(S, T) for S in trees6 for T in trees6 if nv(S) * nv(T) <= 20]
    ok = True
    worst = None
    for S, T in pairs:
        nS, nT = nv(S), nv(T)
        r = Fraction(e(S, T) * prod(hooks(S)) ** nT * prod(hooks(T)) ** nS, factorial(nS * nT))
        ok &= r >= 1
        if nS > 1 and nT > 1 and (worst is None or r < worst[0]):
            worst = (r, S, T)
    check(f"{len(pairs)} pairs with <= 6 vertices and n_S n_T <= 20 "
          f"(smallest ratio {float(worst[0]):.4f} at S={worst[1]}, T={worst[2]})", ok)
    ok = True
    cnt = 0
    while cnt < 12:
        nS, nT = rng.randint(4, 8), rng.randint(4, 8)
        if nS * nT > 30 or nS * nT < 24:
            continue
        S, T = rand_tree(nS, rng), rand_tree(nT, rng)
        lS, lT = anc(S), anc(T)
        v = ext_prod_op(lS, lT)
        hS = [sum(r) for r in lS]
        hT = [sum(r) for r in lT]
        ok &= v * prod(hS) ** nT * prod(hT) ** nS >= factorial(nS * nT)
        cnt += 1
    check("12 random pairs of trees with 24 <= n_S n_T <= 30", ok)

    print("== S a tree, Q an arbitrary poset; S an arbitrary poset (up-set sizes)")
    ok1 = ok2 = ok3 = True
    n1 = n2 = 0
    while n1 < 120 or n2 < 120:
        n, m = rng.randint(1, 6), rng.randint(1, 6)
        if n * m > 20:
            continue
        leQ = rand_poset(m, rng)
        eQ = ext_of(leQ)
        if n1 < 120:
            leS = anc(rand_tree(n, rng))
            u = [sum(r) for r in leS]
            ok1 &= ext_prod_op(leS, leQ) >= bound(u, eQ, m)
            n1 += 1
        if n2 < 120:
            leS = rand_poset(n, rng)
            u = [sum(r) for r in leS]
            ok2 &= ext_prod_op(leS, leQ) >= bound(u, eQ, m)
            ok3 &= ext_of(leS) * prod(u) >= factorial(n)
            n2 += 1
    check("120 random (rooted tree S, poset Q)", ok1)
    check("120 random (poset S, poset Q) with u_a = |{v >= a}|", ok2)
    check("e(S) prod_a u_a >= n! on the same 120 posets S", ok3)

    # Reported only (not part of the theorem): the correlation for two arbitrary posets.
    bad = tot = 0
    while tot < 150:
        n, m = rng.randint(2, 5), rng.randint(2, 5)
        if n * m > 16:
            continue
        leS, leQ = rand_poset(n, rng), rand_poset(m, rng)
        eS, eQ = ext_of(leS), ext_of(leQ)
        lhs = Fraction(ext_prod_op(leS, leQ), factorial(n * m))
        bad += lhs < Fraction(eS, factorial(n)) ** m * Fraction(eQ, factorial(m)) ** n
        tot += 1
    print(f"  info two arbitrary posets (n m <= 16): correlation fails in {bad} of {tot} random pairs")

    print("== the change of variables x_{v,q} = prod_{a<=v} y_{a,q} (Monte Carlo)")
    for S, T in [((((),),), ((), ())), (((), ()), (((),),)), ((((), ()),), ((), ()))]:
        par, lS, lT = parents(S), anc(parents(S)), anc(parents(T))
        n, m = len(lS), len(lT)
        h = [sum(r) for r in lS]
        exact = Fraction(e(S, T) * prod(h) ** m, factorial(n * m))  # P(C | R)
        trials, hits, rows_ok = 30000, 0, True
        for _ in range(trials):
            y = [[rng.random() ** (1.0 / h[a]) for q in range(m)] for a in range(n)]
            x = [[prod(y[a][q] for a in range(n) if lS[a][v]) for q in range(m)] for v in range(n)]
            # rows increasing on V(S)^op: x decreases from a vertex to its children
            rows_ok &= all(x[v][q] < x[par[v]][q] for v in range(1, n) for q in range(m))
            # columns of a labelling increasing on V(S)^op x V(T): x_{v,w} < x_{v,w'}
            # for w < w' in V(T)
            hits += all(x[v][w] < x[v][w2] for v in range(n) for w in range(m)
                        for w2 in range(m) if w != w2 and lT[w][w2])
        p = float(exact)
        sd = sqrt(p * (1 - p) / trials)
        check(f"S={S}, T={T}: rows always ordered; P(C|R) = {p:.4f} vs {hits / trials:.4f}",
              rows_ok and abs(hits / trials - p) <= 5 * sd + 1e-12)

    print("== q-analogue and the lifting map")
    K = 7

    def partitions(le, K):
        """Order-preserving f: X -> N (le[i][j]: i <= j) with |f| <= K, by weight."""
        n = len(le)
        out = [[] for _ in range(K + 1)]

        def go(i, f, s):
            if i == n:
                if all(f[a] <= f[b] for a in range(n) for b in range(n) if le[a][b]):
                    out[s].append(tuple(f))
                return
            for val in range(K - s + 1):
                go(i + 1, f + [val], s + val)
        go(0, [], 0)
        return out

    ok_coef = ok_map = True
    cases = [((), 3), (((),), 2), (((), ()), 2), ((((),),), 2), (((),), 3)]
    for S, m in cases:
        par = parents(S)
        lS = anc(par)
        n = len(lS)
        h = [sum(r) for r in lS]
        leQs = [[[i == j or (i < j and kind == "chain") or (i == 0 and kind == "vee")
                  for j in range(m)] for i in range(m)] for kind in ("chain", "vee", "anti")]
        for leQ in leQs:
            # V(S) x Q with roots at the bottom of V(S)
            leX = [[lS[v][v2] and leQ[q][q2] for v2 in range(n) for q2 in range(m)]
                   for v in range(n) for q in range(m)]
            AX = [len(c) for c in partitions(leX, K)]
            AQ = partitions(leQ, K)
            # coefficients of prod_a A_Q(t^{h_a}), and the lifting map
            rhs = [0] * (K + 1)
            images = set()
            for ws in iproduct(*[range(K // h[a] + 1) for a in range(n)]):
                k = sum(h[a] * ws[a] for a in range(n))
                if k > K:
                    continue
                for gs in iproduct(*[AQ[ws[a]] for a in range(n)]):
                    rhs[k] += 1
                    f = tuple(sum(gs[a][q] for a in range(n) if lS[a][v])
                              for v in range(n) for q in range(m))
                    ok_map &= sum(f) == k and f not in images
                    ok_map &= all(f[i] <= f[j] for i in range(n * m) for j in range(n * m)
                                  if leX[i][j])
                    images.add(f)
            ok_coef &= all(AX[k] >= rhs[k] for k in range(K + 1))
    check(f"A_(V(S) x Q)(t) >= prod_a A_Q(t^h_a) up to t^{K} (15 cases)", ok_coef)
    check("lifting: injective, order-preserving, |f| = sum h_a |g_a|", ok_map)

    if FAIL:
        print("FAILED:", FAIL)
        sys.exit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
