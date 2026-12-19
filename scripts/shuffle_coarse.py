#!/usr/bin/env python3
"""Coarse statistics (n, w, d; also h) do not determine sh(S, T) up to a bounded factor.

Checks (stdlib only, exits nonzero on failure):
  1. sh(rep_k A, L_m) = 1 + sum_{j<=m} sh(A, L_j)^k  (rep_k A = root with k copies of A;
     L_j = chain with j+1 vertices) for all trees A with <= 5 vertices, k <= 4, m <= 3;
  2. the gadgets P=[St2,St2], Q=[[C,C,C,L1]] (n=7,w=4,d=26, sh(.,L1)=222/213) and
     P'=[St2,L2], Q'=[C,[L1,L1]] (n=7,h=4,w=3,d=21, sh(.,L1)=161/159): equal statistics of
     rep_k for all k <= 12, closed forms, and the bounds of lean/ShuffleCoarse.lean;
  3. exhaustive table: largest ratio sh(S,T)/sh(S',T') among pairs with equal
     (n_S, n_T, w_S, w_T, d(S), d(T)), trees with <= N vertices (default N = 9).
Trees are vertex posets: a tree is the sorted tuple of its children.
"""
import sys
from functools import lru_cache
from math import prod
from collections import defaultdict

sys.setrecursionlimit(10000)


def trees_up_to(N):
    by_n = {1: [()]}
    for n in range(2, N + 1):
        out = set()

        def forests(m, maxk, maxt, acc):
            if m == 0:
                out.add(tuple(sorted(acc)))
                return
            for k in range(min(m, maxk), 0, -1):
                for t in by_n[k]:
                    if k == maxk and maxt is not None and t > maxt:
                        continue
                    forests(m - k, k, t, acc + [t])
        forests(n - 1, n - 1, None, [])
        by_n[n] = sorted(out)
    return [t for n in range(1, N + 1) for t in by_n[n]]


@lru_cache(None)
def sh(S, T):
    return prod(sh(s, T) for s in S) + prod(sh(S, t) for t in T)


@lru_cache(None)
def n(S): return 1 + sum(n(c) for c in S)
@lru_cache(None)
def w(S): return 1 if not S else sum(w(c) for c in S)
@lru_cache(None)
def h(S): return 1 + max((h(c) for c in S), default=0)
@lru_cache(None)
def d(S): return 1 + prod(d(c) for c in S)


def L(m):
    t = ()
    for _ in range(m):
        t = (t,)
    return t


def rep(k, A): return tuple([A] * k)


C = ()
St2 = ((), ())
P, Q = (St2, St2), ((C, C, C, L(1)),)
P2, Q2 = (St2, L(2)), (C, (L(1), L(1)))


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    ok = True

    def check(cond, msg):
        nonlocal ok
        if not cond:
            ok = False
            print("FAIL:", msg)

    small = trees_up_to(5)
    for A in small:
        for k in range(5):
            for m in range(4):
                check(sh(rep(k, A), L(m)) == 1 + sum(sh(A, L(j)) ** k for j in range(m + 1)),
                      f"sh_rep_L A={A} k={k} m={m}")
    check([sh(X, L(1)) for X in (P, Q, P2, Q2)] == [222, 213, 161, 159], "gadget values")
    check((n(P), w(P), d(P)) == (n(Q), w(Q), d(Q)) == (7, 4, 26), "stats P Q")
    check((n(P2), h(P2), w(P2), d(P2)) == (n(Q2), h(Q2), w(Q2), d(Q2)) == (7, 4, 3, 21),
          "stats P' Q'")
    print("k   sh(P_k,L1)/sh(Q_k,L1)   sh(P'_k,L1)/sh(Q'_k,L1)   (n, w, d of P_k)")
    for k in range(13):
        a, b = rep(k, P), rep(k, Q)
        a2, b2 = rep(k, P2), rep(k, Q2)
        check((n(a), w(a), d(a)) == (n(b), w(b), d(b)), f"stats rep {k}")
        check((n(a2), h(a2), w(a2), d(a2)) == (n(b2), h(b2), w(b2), d(b2)), f"stats rep' {k}")
        x, y = sh(a, L(1)), sh(b, L(1))
        x2, y2 = sh(a2, L(1)), sh(b2, L(1))
        check(x == 1 + 26 ** k + 222 ** k and y == 1 + 26 ** k + 213 ** k, f"closed form {k}")
        check(x2 == 1 + 21 ** k + 161 ** k and y2 == 1 + 21 ** k + 159 ** k, f"closed form' {k}")
        check(222 ** k * y <= 3 * 213 ** k * x and (213 + 9 * k) * y <= 639 * x, f"bounds {k}")
        check(161 ** k * y2 <= 3 * 159 ** k * x2 and (159 + 2 * k) * y2 <= 477 * x2, f"bounds' {k}")
        if k % 3 == 0:
            print(f"{k:<3} {x / y:<23.4f} {x2 / y2:<25.4f} {(n(a), w(a), d(a))}")

    allt = trees_up_to(N)
    print(f"\nlargest sh ratio among pairs with equal (n_S,n_T,w_S,w_T,d_S,d_T), {len(allt)} trees:")
    for M in range(6, N + 1):
        ts = [t for t in allt if n(t) <= M]
        g = defaultdict(list)
        for S in ts:
            for T in ts:
                g[(n(S), n(T), w(S), w(T), d(S), d(T))].append(sh(S, T))
        r = max(max(v) / min(v) for v in g.values())
        print(f"  n <= {M}: {r:.4f}")
    print("OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
