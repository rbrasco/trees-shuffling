"""The Sperner question for the shuffle lattice J(V(S)^op x V(T)) (teo:nosperner, prop:spernerfam, preg:sperner2).

Standalone (stdlib only) and independent of shuffle_poset.py, except for a
cross-check of the rank polynomials against shuffle_rank.rank_poly.

Trees are nested tuples of vertex-children (the tree format of shuffle_count.py
without bare edges: external edges do not affect the lattice).  Ideals of
P = V(S)^op x V(T) are the sets B_R of the paper (up-closed in S, down-closed
in T), encoded as bitmasks over the pairs (v, u), index v * n_T + u, with the
vertices numbered in preorder.

Checks (exit code 1 on any failure):
  * width = largest level for all unordered pairs with n_S + n_T <= 9, for
    S = C and every T with n_T <= 11, and for S = L_2 and every T with n_T <= 9;
  * the two counterexamples (C, Tstar) (n_T = 12, the only one with S = C and
    n_T <= 12) and (L_2, T10): rank polynomials (q-recursion = enumeration =
    shuffle_rank.rank_poly), width by two independent algorithms, and the
    explicit antichains of the splitting lemma, verified element by element;
  * the rank sequence of the Jacobson-Kezdy-Seif tree as a product of brooms;
  * Sperner for the two non-unimodal pairs of prop:nounimodal, for linear
    pairs (L_a, L_b) and for (St_a, L_n) in a small range.
"""
import os
import sys
import time
from collections import deque
from functools import lru_cache

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(10000)

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


# ------------------------------------------------------------------ trees ---

@lru_cache(None)
def trees(n):
    """All rooted unlabeled trees with n vertices, canonical (sorted children)."""
    if n == 1:
        return [()]
    return sorted(set(forests(n - 1)))


@lru_cache(None)
def forests(n, maxkey=None):
    if n == 0:
        return [()]
    out = []
    for k in range(n, 0, -1):
        for t in trees(k):
            if maxkey is not None and (k, t) > maxkey:
                continue
            for rest in forests(n - k, (k, t)):
                out.append(tuple(sorted((t,) + rest)))
    return out


def size(t):
    return 1 + sum(size(c) for c in t)


def parents(t):
    par = []

    def go(t, p):
        i = len(par)
        par.append(p)
        for c in t:
            go(c, i)
    go(t, -1)
    return par


def L(n):
    return () if n == 1 else (L(n - 1),)


def St(a):
    return tuple(() for _ in range(a))


# ----------------------------------------------------- rank polynomials ---

def padd(a, b):
    n = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n))


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return tuple(r)


@lru_cache(None)
def F(S, T):
    """q-recursion (prop:qrec): F = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j)."""
    p1 = (1,)
    for Si in S:
        p1 = pmul(p1, F(Si, T))
    p2 = (1,)
    for Tj in T:
        p2 = pmul(p2, F(S, Tj))
    return padd(p1, (0,) * size(S) + p2)


# ------------------------------------------------------------- lattices ---

def requirements(S, T):
    """req[e] = lower covers of e = (v,u) in P: (child of v, u) and (v, parent of u)."""
    pS, pT = parents(S), parents(T)
    nS, nT = len(pS), len(pT)
    req = [0] * (nS * nT)
    for v in range(nS):
        for u in range(nT):
            r = 0
            for c in range(nS):
                if pS[c] == v:
                    r |= 1 << (c * nT + u)
            if u:
                r |= 1 << (v * nT + pT[u])
            req[v * nT + u] = r
    return req


def lattice(S, T):
    """Ideals (bitmasks) by breadth-first search, with their upper covers."""
    req = requirements(S, T)
    m = len(req)
    pos, ideals, covers = {0: 0}, [0], []
    k = 0
    while k < len(ideals):
        x = ideals[k]
        c = []
        for i in range(m):
            b = 1 << i
            if not x & b and req[i] & ~x == 0:
                y = x | b
                if y not in pos:
                    pos[y] = len(ideals)
                    ideals.append(y)
                c.append(pos[y])
        covers.append(c)
        k += 1
    return ideals, covers, req


def is_ideal(x, req):
    return all(req[i] & ~x == 0 for i in range(len(req)) if x >> i & 1)


def levels(ideals):
    c = {}
    for x in ideals:
        r = bin(x).count("1")
        c[r] = c.get(r, 0) + 1
    return [c.get(r, 0) for r in range(max(c) + 1)]


def width_flow(N, covers):
    """Method 1: Dilworth as a minimum flow.  Start from one chain per element
    (unit flow s -> x_in -> x_out -> t) and cancel as much as possible by a
    maximum flow from t to s in the residual network of the node-split cover
    DAG (Dinic); a chain may pass through an element already covered."""
    INF = 1 << 30
    s, t = 0, 1
    head = [[] for _ in range(2 * N + 2)]
    to, cap = [], []

    def arc(u, v, c, rc):
        head[u].append(len(to)); to.append(v); cap.append(c)
        head[v].append(len(to)); to.append(u); cap.append(rc)
    for x in range(N):
        xi, xo = 2 + 2 * x, 3 + 2 * x
        arc(t, xo, 1, INF)
        arc(xi, s, 1, INF)
        arc(xi, xo, INF, 0)
        for y in covers[x]:
            arc(xo, 2 + 2 * y, INF, 0)
    V, flow = 2 * N + 2, 0
    while True:
        lvl = [-1] * V
        lvl[t] = 0
        dq = deque([t])
        while dq:
            u = dq.popleft()
            for a in head[u]:
                if cap[a] > 0 and lvl[to[a]] < 0:
                    lvl[to[a]] = lvl[u] + 1
                    dq.append(to[a])
        if lvl[s] < 0:
            break
        ptr = [0] * V
        while True:
            stack, arcs = [t], []
            while stack:
                u = stack[-1]
                if u == s:
                    break
                hu, moved = head[u], False
                while ptr[u] < len(hu):
                    a = hu[ptr[u]]
                    if cap[a] > 0 and lvl[to[a]] == lvl[u] + 1:
                        stack.append(to[a]); arcs.append(a); moved = True
                        break
                    ptr[u] += 1
                if not moved:
                    stack.pop(); lvl[u] = -1
                    if arcs:
                        arcs.pop()
                    if stack:
                        ptr[stack[-1]] += 1
            if not stack:
                break
            f = min(cap[a] for a in arcs)
            for a in arcs:
                cap[a] -= f
                cap[a ^ 1] += f
            flow += f
    return N - flow


def width_closure(N, covers):
    """Method 2: Dilworth, Hopcroft-Karp on the strict order (closure as bitsets)."""
    up = [0] * N
    for x in range(N - 1, -1, -1):        # BFS order is a linear extension
        m = 0
        for y in covers[x]:
            m |= up[y] | (1 << y)
        up[x] = m

    def bits(m):
        while m:
            b = m & -m
            yield b.bit_length() - 1
            m ^= b
    mL, mR = [-1] * N, [-1] * N
    for x in range(N):
        for y in covers[x]:
            if mR[y] == -1:
                mR[y], mL[x] = x, y
                break
    INF = 1 << 60
    while True:
        dist = [INF] * N
        dq = deque(x for x in range(N) if mL[x] == -1)
        for x in dq:
            dist[x] = 0
        found = False
        while dq:
            x = dq.popleft()
            for y in bits(up[x]):
                z = mR[y]
                if z == -1:
                    found = True
                elif dist[z] == INF:
                    dist[z] = dist[x] + 1
                    dq.append(z)
        if not found:
            break
        it = [None] * N
        for root in range(N):
            if mL[root] != -1:
                continue
            stack, path = [root], []
            it[root] = bits(up[root])
            while stack:
                x = stack[-1]
                adv = False
                for y in it[x]:
                    z = mR[y]
                    if z == -1:
                        path.append(y)
                        for xx, yy in zip(stack, path):
                            mL[xx], mR[yy] = yy, xx
                        stack = []
                        adv = True
                        break
                    if dist[z] == dist[x] + 1 and it[z] is None:
                        it[z] = bits(up[z])
                        path.append(y)
                        stack.append(z)
                        adv = True
                        break
                if not adv:
                    dist[x] = INF
                    stack.pop()
                    if path:
                        path.pop()
    return N - sum(1 for x in mL if x != -1)


def width_explicit(ideals):
    """Method 3: Kuhn's matching on comparabilities computed from the bitmasks."""
    N = len(ideals)
    above = [[y for y in range(N) if y != x and ideals[x] & ideals[y] == ideals[x]]
             for x in range(N)]
    match = [-1] * N

    def aug(x, seen):
        for y in above[x]:
            if y not in seen:
                seen.add(y)
                if match[y] == -1 or aug(match[y], seen):
                    match[y] = x
                    return True
        return False
    return N - sum(aug(x, set()) for x in range(N))


def sperner_data(S, T):
    I, cov, _ = lattice(S, T)
    return width_flow(len(I), cov), max(levels(I))


# ------------------------------------------------------------------ main ---

def split_antichain(S, T, z, k, l):
    """Splitting lemma: {I : z in I, |I| = k} u {I : z not in I, |I| = l}, k < l."""
    I, _, req = lattice(S, T)
    A = [x for x in I if x >> z & 1 and bin(x).count("1") == k]
    B = [x for x in I if not x >> z & 1 and bin(x).count("1") == l]
    return A, B, req


def verify_antichain(sets, req):
    ok = all(is_ideal(x, req) for x in sets) and len(set(sets)) == len(sets)
    for x in sets:
        for y in sets:
            if x != y and x & y == x:
                ok = False
    return ok


if __name__ == "__main__":
    t0 = time.time()
    from shuffle_rank import rank_poly

    print("== width = largest level, all unordered pairs with n_S + n_T <= 9")
    allt = [t for n in range(1, 9) for t in trees(n)]
    cnt = 0
    for i, S in enumerate(allt):
        for T in allt[i:]:
            if size(S) + size(T) <= 9:
                w, M = sperner_data(S, T)
                check(w == M, f"pair {S} {T}")
                cnt += 1
    print("   pairs:", cnt)

    print("== S = C: width = largest level for every T with n_T <= 11; n_T = 12: only Tstar fails")
    for n in range(1, 13):
        bad = [T for T in trees(n) if (lambda d: d[0] != d[1])(sperner_data((), T))]
        if n <= 11:
            check(bad == [], f"S=C, n_T={n}: {bad}")
        else:
            print("   n_T = 12: trees", len(trees(n)), "non-Sperner", len(bad))
            b33, b23 = (((), (), ()),), ((((), ()),),)
            Tstar = tuple(sorted((b33, b23, ())))
            check(bad == [Tstar], "S=C, n_T=12")

    print("== S = L_2: width = largest level for every T with n_T <= 9")
    for n in range(1, 10):
        check(all((lambda d: d[0] == d[1])(sperner_data(L(2), T)) for T in trees(n)), f"L2 n_T={n}")

    print("== the Jacobson-Kezdy-Seif tree J = B_{3,2} . B_{2,3}")
    B32, B23 = (((), (), ()),), ((((), ()),),)
    J = tuple(sorted((B32, B23)))
    fJ = F((), J)
    # rooted subtrees of a root-merge multiply: (F(J)-1)/q = (F(B32)-1)/q * (F(B23)-1)/q
    g1, g2 = F((), (B32,))[1:], F((), (B23,))[1:]
    check(fJ == (1,) + pmul(g1, g2), "JKS as product of brooms")
    check(fJ == (1, 1, 2, 3, 6, 10, 11, 10, 11, 10, 5, 1), "JKS sequence")
    print("   F_{C,J} =", fJ)

    print("== counterexample 1: (C, Tstar), Tstar = J plus a leaf y at the root")
    Tstar = tuple(sorted((B32, B23, ())))
    f = F((), Tstar)
    check(f == tuple(rank_poly((), Tstar)), "rank_poly cross-check (C,Tstar)")
    I, cov, req = lattice((), Tstar)
    check(list(f) == levels(I), "levels (C,Tstar)")
    w0, w1, w2 = width_flow(len(I), cov), width_closure(len(I), cov), width_explicit(I)
    print("   F =", f, " max level", max(f), " width (three methods)", w0, w1, w2)
    check(max(f) == 21 and w0 == w1 == w2 == 22, "widths (C,Tstar)")
    y = parents(Tstar).index(0, 1)          # preorder: the first child of the root
    check(Tstar[0] == (), "y is the first child")
    A, B, req = split_antichain((), Tstar, y, 7, 8)
    print("   splitting antichain: |X_7| =", len(A), " |Y_8| =", len(B))
    check(len(A) + len(B) == 22 and verify_antichain(A + B, req), "explicit antichain (C,Tstar)")

    print("== counterexample 2: (L_2, T10)")
    T1 = ((((), (), ((),)),),)              # path p1 p2 p3 q, q with two leaves and r1 - r2
    T1 = (T1,)                              # p1 is the root of T1
    T10 = tuple(sorted(((), T1)))
    f = F(L(2), T10)
    check(f == tuple(rank_poly(L(2), T10)), "rank_poly cross-check (L2,T10)")
    I, cov, req = lattice(L(2), T10)
    check(list(f) == levels(I), "levels (L2,T10)")
    w0, w1, w2 = width_flow(len(I), cov), width_closure(len(I), cov), width_explicit(I)
    print("   F =", f, " max level", max(f), " width (three methods)", w0, w1, w2)
    check(max(f) == 34 and w0 == w1 == w2 == 35 and len(I) == 369, "widths (L2,T10)")
    nT = size(T10)
    a = 1                                   # preorder index of the leaf a = first child of the root
    check(T10[0] == (), "a is the first child")
    z = 0 * nT + a                          # z = (root of S, a)
    X = (0,) * 4 + F(L(2), T1)
    Y = tuple(f[i] - (X[i] if i < len(X) else 0) for i in range(len(f)))
    print("   F_{L2,T1} =", F(L(2), T1))
    print("   X = q^4 F_{L2,T1}: X_12 =", X[12], "; Y = F - X:", Y, " Y_14 =", Y[14])
    A, B, req = split_antichain(L(2), T10, z, 12, 14)
    check(len(A) == X[12] == 12 and len(B) == Y[14] == 23, "split counts (L2,T10)")
    check(verify_antichain(A + B, req), "explicit antichain (L2,T10)")

    print("== Sperner although not unimodal (prop:nounimodal)")
    T6, T6b = (((), ((), ())),), ((((),), ((),)),)
    for T, expect in ((T6, 9), (T6b, 8)):
        I, cov, _ = lattice(L(2), T)
        w0, w1, w2 = width_flow(len(I), cov), width_closure(len(I), cov), width_explicit(I)
        check(w0 == w1 == w2 == max(levels(I)) == expect, f"nounimodal {T}")
    print("   widths 9 and 8 = largest levels")

    print("== families: (L_a, L_b), a, b <= 5 ; (St_a, L_n), a <= 4, n <= 5")
    for a_ in range(1, 6):
        for b_ in range(a_, 6):
            w, M = sperner_data(L(a_), L(b_))
            check(w == M, f"L{a_} L{b_}")
    for a_ in range(2, 5):
        for n_ in range(2, 6):
            w, M = sperner_data(St(a_), L(n_))
            check(w == M, f"St{a_} L{n_}")
    print("   ok")

    print("time %.1fs" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all checks passed")
