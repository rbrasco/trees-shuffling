"""Maximal chains of the shuffle lattice: e(S,T) = number of linear extensions
of P = V(S)^op x V(T) (Proposition prop:cadenas), computed by dynamic
programming over the ideals of P (= paths in the Hasse diagram of J(P)).

Trees here are tuples of children (vertices only; edges and leaves play no
role for the lattice).  L(n) has n vertices, St(a) is a root with a vertices
above it, C = L(1) is the single vertex.

Checks (exit status 1 on any failure):
  * the values of the paper: 2, 16, 1064, 4 634 056;
  * symmetry e(S,T) = e(T,S);
  * T = C: e(S,C) = n_S!/prod of hooks (Knuth), and the rectangle formula;
  * walk model: e(St_a, L_n) = number of excursions of length (a+1)n in N^a
    with steps e_1, ..., e_a, -(e_1+...+e_a) (computed independently);
  * e(St_a, L_2) = 2^a (a!)^2 (Lean: linExtCount_St_L1);
  * a = 1: Catalan; a = 2: Kreweras, 4^n (3n)!/((n+1)!(2n+1)!);
  * the functions E2, E3 of lean/ShuffleChains.lean: E3(u,v) = (2u+v)!/2^u,
    E2(a,0) = 2^a (a!)^2, and the value val(A) of every ideal A of
    V(St_a) x V(L_2)^op is the number of linear extensions above A;
  * conjectural inequality e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S} (reported).
"""
import sys
from functools import lru_cache
from math import factorial, comb, prod
from itertools import product as iproduct

C = ()


def L(n):
    t = ()
    for _ in range(n - 1):
        t = (t,)
    return t


def St(a):
    return tuple([()] * a)


def parents(t):
    par = [-1]

    def go(t, p):
        for c in t:
            par.append(p)
            go(c, len(par) - 1)
    go(t, 0)
    return par


def leq(par):
    n = len(par)
    le = [[False] * n for _ in range(n)]
    for v in range(n):
        u = v
        while u != -1:
            le[u][v] = True
            u = par[u]
    return le


def count_linext(n, below):
    """below[i] = bitmask of the elements strictly below i."""
    full = (1 << n) - 1
    memo = {full: 1}

    def f(I):
        if I in memo:
            return memo[I]
        s = 0
        for i in range(n):
            if not I >> i & 1 and below[i] & ~I == 0:
                s += f(I | 1 << i)
        memo[I] = s
        return s
    return f(0)


def poset(S, T):
    """P = V(S)^op x V(T): (v,w) <= (v',w') iff v >= v' in S and w <= w' in T."""
    ls, lt = leq(parents(S)), leq(parents(T))
    cells = [(v, w) for v in range(len(ls)) for w in range(len(lt))]
    below = [0] * len(cells)
    for i, (v, w) in enumerate(cells):
        for j, (v2, w2) in enumerate(cells):
            if i != j and ls[v][v2] and lt[w2][w]:
                below[i] |= 1 << j
    return cells, below


@lru_cache(None)
def e(S, T):
    cells, below = poset(S, T)
    return count_linext(len(cells), below)


def rooted(n):
    """All rooted unordered trees with n vertices, as canonical tuples."""
    if n == 1:
        return [()]
    out = set()

    def forests(m, bound):
        if m == 0:
            yield ()
            return
        for k in range(1, m + 1):
            for t in rooted(k):
                if bound is None or (k, t) <= bound:
                    for rest in forests(m - k, (k, t)):
                        yield ((k, t),) + rest
    for f in forests(n - 1, None):
        out.add(tuple(sorted(t for _, t in f)))
    return sorted(out)


def hooks(t):
    par = parents(t)
    h = [1] * len(par)
    for v in range(len(par) - 1, 0, -1):
        h[par[v]] += h[v]
    return h


def excursions(a, n):
    """Walks in N^a of length (a+1)n from 0 to 0, steps e_i and -(1,...,1)."""
    @lru_cache(None)
    def w(pos, left):
        if left == 0:
            return 1 if all(x == 0 for x in pos) else 0
        if sum(pos) > left * a:   # cannot come back
            return 0
        s = 0
        for i in range(a):
            s += w(pos[:i] + (pos[i] + 1,) + pos[i + 1:], left - 1)
        if min(pos) > 0:
            s += w(tuple(x - 1 for x in pos), left - 1)
        return s
    return w((0,) * a, (a + 1) * n)


@lru_cache(None)
def E3(u, v):
    if u == 0 and v == 0:
        return 1
    return (u * E3(u - 1, v + 1) if u else 0) + (v * E3(u, v - 1) if v else 0)


@lru_cache(None)
def E2(u, w):
    return E3(0, w) if u == 0 else E3(u, w) + u * E2(u - 1, w + 1)


def check_val(a):
    """Every ideal of V(St_a)^op x V(L_2) (paper orientation): number of linear
    extensions of the rest equals val of lean/ShuffleChains.lean, read in the
    dual (Lean) orientation, where the cells are r1 < r2, r1 < x1_i < x2_i,
    r2 < x2_i."""
    # Lean orientation: Q x [2], Q = V(St_a) with the root at the bottom.
    els = ['r1', 'r2'] + [('x1', i) for i in range(a)] + [('x2', i) for i in range(a)]
    idx = {x: k for k, x in enumerate(els)}
    below = [0] * len(els)
    def lt(x, y):
        below[idx[y]] |= 1 << idx[x]
    lt('r1', 'r2')
    for i in range(a):
        lt('r1', ('x1', i)); lt(('x1', i), ('x2', i)); lt('r2', ('x2', i)); lt('r1', ('x2', i))
    n = len(els)
    full = (1 << n) - 1
    memo = {full: 1}
    def f(I):
        if I in memo:
            return memo[I]
        s = sum(f(I | 1 << i) for i in range(n) if not I >> i & 1 and below[i] & ~I == 0)
        memo[I] = s
        return s
    ok = True
    for I in range(full + 1):
        if any(I >> i & 1 and below[i] & ~I for i in range(n)):
            continue   # not an ideal
        has = lambda x: bool(I >> idx[x] & 1)
        k1 = sum(has(('x1', i)) for i in range(a))
        k2 = sum(has(('x2', i)) for i in range(a))
        if not has('r1'):
            val = E2(a, 0)
        elif not has('r2'):
            val = E2(a - k1, k1)
        else:
            val = E3(a - k1, k1 - k2)
        ok &= (val == f(I))
    return ok


def main():
    fails = []

    def check(name, cond):
        print(f"  {'ok ' if cond else 'FAIL'} {name}")
        if not cond:
            fails.append(name)

    print("== values of the paper")
    annex_S, annex_T = St(2), (((),), ((),))
    check("e(L2,L2)=2", e(L(2), L(2)) == 2)
    check("e(L2,St2)=16 (Example 4.6)", e(L(2), St(2)) == 16)
    check("e(St2,St2)=1064", e(St(2), St(2)) == 1064)
    check("e(annex)=4634056", e(annex_S, annex_T) == 4634056)

    print("== symmetry e(S,T)=e(T,S)")
    trees = [t for n in range(1, 6) for t in rooted(n)]
    pairs = [(S, T) for S in trees for T in trees
             if len(parents(S)) * len(parents(T)) <= 16]
    check(f"{len(pairs)} ordered pairs", all(e(S, T) == e(T, S) for S, T in pairs))

    print("== T = C: hook length formula (Knuth); rectangles (Frame-Robinson-Thrall)")
    tr = [t for n in range(1, 10) for t in rooted(n)]
    check(f"e(S,C) = n!/prod hooks, {len(tr)} trees with <= 9 vertices",
          all(e(S, C) * prod(hooks(S)) == factorial(len(parents(S))) for S in tr))
    check("e(L_a,L_b) = (ab)!/prod(i+j-1), a,b <= 4",
          all(e(L(a), L(b)) * prod(i + j - 1 for i in range(1, a + 1) for j in range(1, b + 1))
              == factorial(a * b) for a in range(1, 5) for b in range(1, 5)))

    print("== stars against linear trees: walk model")
    cases = [(a, n) for a in range(1, 5) for n in range(1, 6) if (a + 1) * n <= 20]
    check(f"e(St_a,L_n) = excursions in N^a, {len(cases)} cases",
          all(e(St(a), L(n)) == excursions(a, n) for a, n in cases))
    check("a = 1: Catalan numbers, n <= 9",
          all(e(St(1), L(n)) == comb(2 * n, n) // (n + 1) for n in range(1, 10)))
    check("a = 2: Kreweras 4^n (3n)!/((n+1)!(2n+1)!), n <= 10",
          all(e(St(2), L(n)) * factorial(n + 1) * factorial(2 * n + 1) == 4 ** n * factorial(3 * n)
              for n in range(1, 11)))
    check("n = 2: e(St_a,L_2) = 2^a (a!)^2, a <= 7",
          all(e(St(a), L(2)) == 2 ** a * factorial(a) ** 2 for a in range(0, 8)))
    print("     e(St_3,L_n), n=1..5:", [e(St(3), L(n)) for n in range(1, 6)])

    print("== the functions of lean/ShuffleChains.lean")
    check("E3(u,v) 2^u = (2u+v)!",
          all(E3(u, v) * 2 ** u == factorial(2 * u + v) for u in range(8) for v in range(8)))
    check("E2(a,0) = 2^a (a!)^2, a <= 12",
          all(E2(a, 0) == 2 ** a * factorial(a) ** 2 for a in range(13)))
    check("val(A) = linear extensions above A, every ideal, a <= 5",
          all(check_val(a) for a in range(6)))

    print("== conjecture: e(S,T) >= e(S,C)^{n_T} e(T,C)^{n_S}")
    tr6 = [t for n in range(1, 7) for t in rooted(n)]
    pr = [(S, T) for S in tr6 for T in tr6 if len(parents(S)) * len(parents(T)) <= 20]
    check(f"{len(pr)} ordered pairs with n_S n_T <= 20",
          all(e(S, T) >= e(S, C) ** len(parents(T)) * e(T, C) ** len(parents(S)) for S, T in pr))

    if fails:
        print("FAILED:", fails)
        sys.exit(1)
    print("all chain checks passed")


if __name__ == "__main__":
    main()
