"""Growth of the number of maximal chains: gamma(S) = n_S^{n_S}, and the
inequality e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S} (teo:gamma, prop:cadenasprod in latex/extensiones/extensiones_III_cadenas.tex;
Lean: lean/ShuffleGrowth.lean).

Checks (exit status 1 on any failure):
  * word model: e(S, L_n) = number of words with n occurrences of each vertex
    in which every prefix has #child >= #parent (paper orientation);
  * staircase construction: every word it produces is valid, and they are
    multi(m,k)^N distinct words, so e(S, L_{k(N+D)}) >= multi(m,k)^N
    (D = height of S); also checked numerically against e;
  * m^{mk} <= (mk+1)^{m-1} multi(m,k)  (Lean: pow_le_multi);
  * e(S,L_n) <= (mn)!/(n!)^m and supermultiplicativity;
  * forests: e(S, T1 + ... + Tr) = multinomial * prod e(S, Ti), and the
    root step e(S, T) >= e(S, C) e(S, T - root);
  * e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S} on all pairs with <= 6 vertices
    each and n_S n_T <= 20, and the stronger (conjectural) form
    e(S,T)/(n_S n_T)! >= (e(S,C)/n_S!)^{n_T} (e(T,C)/n_T!)^{n_S} (reported).
Prints e(S,L_n)^{1/n}/n_S^{n_S} for a few trees as illustration.
"""
import os
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial, prod

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_chains import L, St, e, parents, rooted, hooks, count_linext  # noqa: E402

FAIL = []


def check(name, cond):
    print(("  ok  " if cond else "  FAIL ") + name)
    if not cond:
        FAIL.append(name)


def words_count(par, n):
    """Words with n copies of each letter 0..m-1, every prefix with
    #v >= #par[v] (children lead: paper orientation P = V(S)^op x [n])."""
    m = len(par)

    @lru_cache(None)
    def f(c):
        if all(x == n for x in c):
            return 1
        s = 0
        for i in range(m):
            if c[i] < n:
                d = c[:i] + (c[i] + 1,) + c[i + 1:]
                if all(par[v] < 0 or d[v] >= d[par[v]] for v in range(m)):
                    s += f(d)
        return s
    return f((0,) * m)


def depth(par):
    d = [0] * len(par)
    for v in range(1, len(par)):
        d[v] = d[par[v]] + 1
    return d


def multi(m, k):
    return factorial(m * k) // factorial(k) ** m


def valid(par, w, n):
    m = len(par)
    c = [0] * m
    for x in w:
        c[x] += 1
        if any(par[v] >= 0 and c[v] < c[par[v]] for v in range(m)):
            return False
    return c == [n] * m


def staircase_words(par, k, N):
    """All words of the staircase construction: L = N + D, letter v moves in the
    boxes j with D - h(v) <= j < D - h(v) + L, h(v) = depth(v) (children,
    deeper, start first), k copies per box."""
    dep = depth(par)
    D = max(dep)
    Lh = N + D
    m = len(par)
    boxes = []
    for j in range(Lh + D):
        movers = [v for v in range(m) if D - dep[v] <= j < D - dep[v] + Lh]
        boxes.append(sorted(set(permutations([v for v in movers for _ in range(k)]))))
    expected = prod(len(b) for b in boxes)
    out = [()]
    for b in boxes:
        out = [w + x for w in out for x in b]
    return out, k * Lh, expected


def forest_e(S, F):
    """Linear extensions of V(S)^op x V(F), F a tuple of trees (a forest)."""
    ps = parents(S)
    pf = [-1]  # build the forest as children of a virtual root, then drop it
    def go(t, p):
        for c in t:
            pf.append(p)
            go(c, len(pf) - 1)
    go(F, 0)
    def leq(par):
        n = len(par)
        le = [[False] * n for _ in range(n)]
        for v in range(n):
            u = v
            while u != -1:
                le[u][v] = True
                u = par[u]
        return le
    ls, lf = leq(ps), leq(pf)
    W = range(1, len(pf))  # drop the virtual root
    cells = [(v, w) for v in range(len(ps)) for w in W]
    below = [0] * len(cells)
    for i, (v, w) in enumerate(cells):
        for j, (v2, w2) in enumerate(cells):
            if i != j and ls[v][v2] and lf[w2][w]:
                below[i] |= 1 << j
    return count_linext(len(cells), below)


def eC(S):
    h = hooks(S)
    return factorial(len(h)) // prod(h)


def nv(S):
    return len(parents(S))


def main():
    trees5 = [t for n in range(1, 6) for t in rooted(n)]

    print("== word model")
    ok = all(words_count(parents(S), n) == e(S, L(n))
             for S in trees5 for n in range(1, 4) if nv(S) * n <= 15)
    check("e(S,L_n) = constrained words, |S| <= 5, n <= 3", ok)

    print("== staircase construction")
    ok = True
    for S in [t for n in range(2, 5) for t in rooted(n)]:
        par = parents(S)
        m = len(par)
        for k in (1, 2):
            for N in (1, 2):
                if m * k * (N + max(depth(par))) > 14:
                    continue
                ws, n, expected = staircase_words(par, k, N)
                ok &= len(set(ws)) == len(ws) == expected >= multi(m, k) ** N
                ok &= all(valid(par, w, n) for w in ws)
    check("staircase words are valid and distinct, >= multi(m,k)^N of them", ok)
    ok = True
    for S in trees5:
        par = parents(S)
        m, D = len(par), max(depth(parents(S)))
        for k in range(1, 4):
            for N in range(0, 4):
                n = k * (N + D)
                if 0 < n and m * n <= 30:
                    ok &= words_count(par, n) >= multi(m, k) ** N
    check("e(S, L_{k(N+D)}) >= multi(m,k)^N, |S| <= 5", ok)

    print("== multinomial bound and upper bounds")
    check("m^(mk) <= (mk+1)^(m-1) multi(m,k), m <= 8, k <= 40",
          all(m ** (m * k) <= (m * k + 1) ** (m - 1) * multi(m, k)
              for m in range(1, 9) for k in range(0, 41)))
    ok = True
    for S in trees5:
        par = parents(S)
        m = len(par)
        vals = [words_count(par, n) for n in range(0, 30 // m + 1)]
        ok &= all(vals[n] <= multi(m, n) for n in range(len(vals)))
        ok &= all(vals[a] * vals[b] <= vals[a + b]
                  for a in range(len(vals)) for b in range(len(vals)) if a + b < len(vals))
    check("e(S,L_n) <= (mn)!/(n!)^m and e(a)e(b) <= e(a+b), |S| <= 5", ok)

    print("== e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S}")
    trees6 = [t for n in range(1, 7) for t in rooted(n)]
    pairs = [(S, T) for S in trees6 for T in trees6 if nv(S) * nv(T) <= 20]
    ok_f = ok_r = ok_ii = True
    strong_fail = []
    for S, T in pairs:
        nS, nT = nv(S), nv(T)
        v = e(S, T)
        # T = root + forest T
        sub = [nv(c) for c in T]
        fe = forest_e(S, T) if T else 1
        mult = factorial(nS * (nT - 1)) // prod(factorial(nS * s) for s in sub)
        ok_f &= fe == mult * prod(e(S, c) for c in T)
        ok_r &= v >= eC(S) * fe
        ok_ii &= v >= eC(S) ** nT * eC(T) ** nS
        lhs = Fraction(v, factorial(nS * nT))
        rhs = Fraction(eC(S), factorial(nS)) ** nT * Fraction(eC(T), factorial(nT)) ** nS
        if lhs < rhs:
            strong_fail.append((S, T))
    check(f"forest formula e(S, F) = multinomial * prod e(S, T_i) ({len(pairs)} pairs)", ok_f)
    check(f"root step e(S,T) >= e(S,C) e(S, T - root) ({len(pairs)} pairs)", ok_r)
    check(f"e(S,T) >= e(S,C)^n_T e(T,C)^n_S ({len(pairs)} pairs)", ok_ii)
    print(f"  stronger form e/(n_S n_T)! >= prod of probabilities: "
          f"{len(pairs) - len(strong_fail)}/{len(pairs)} pairs" +
          ("" if not strong_fail else f", fails at {strong_fail[:3]}"))
    ok = all(Fraction(words_count(parents(S), n), factorial(nv(S) * n)) >=
             Fraction(eC(S), factorial(nv(S))) ** n / factorial(n) ** nv(S)
             for S in trees5 for n in range(1, 30 // nv(S) + 1))
    print(f"  stronger form for T = L_n, |S| <= 5, n_S n <= 30: {ok}")

    print("== illustration: e(S,L_n)^(1/n) / n_S^n_S")
    for name, S in [("St_2", St(2)), ("L_3", L(3)), ("St_3", St(3)),
                    ("root-(leaf, path)", ((), ((),)))]:
        par = parents(S)
        m = len(par)
        ns = [5, 10, 15, 20] if m <= 3 else [4, 8, 12]
        r = [(n, words_count(par, n) ** (1 / n) / m ** m) for n in ns]
        print("  " + name + ": " + ", ".join(f"n={n}: {x:.3f}" for n, x in r))

    if FAIL:
        print("FAILED:", FAIL)
        sys.exit(1)
    print("all growth checks passed")


if __name__ == "__main__":
    main()
