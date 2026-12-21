"""Coincidences |L| = |R| of the two bracketings of triple shuffles.

Trees with leaves: None = unit tree eta, a tuple = a vertex whose entries are
its inputs (open trees: no empty tuples). For open S, T, U

  L(S,T,U) = triple shuffles consistent on (S,T) = {R'' in Sh(R',U), R' in Sh(S,T)},
  R(S,T,U) = triple shuffles consistent on (T,U) = {R'' in Sh(S,R'), R' in Sh(T,U)},
  lambda_L = |L| = sum_{R' in Sh(S,T)} sh(R',U),  lambda_R = |R| = lambda_L(U,T,S).

Checked here (companion of teo:aislamiento, teo:familia in latex/extensiones/extensiones_V_asociatividad.tex and
lean/ShuffleAssoc2.lean):
 1. the size polynomials sum_{X in L} x^{|V(X)|} (recursion lamx) agree with
    brute-force enumeration;
 2. isolation: lambda_R(S,T,C_p) is strictly increasing in p and lambda_L(S,T,C_p)
    constant; lambda_L(S + j root leaves, T, U) strictly increasing in j and
    lambda_R constant; (C_m, T, C_p) has lambda_L = lambda_R iff m = p;
 3. the family S_k = C_2[L_k, eta], T = U = C_2: lambda_L = lambda_R =
    2 * sum_{i<=k+2} i^2, the minimum size is k+7 with 4 shuffles in L and 2 in R;
    for k <= 2 the shape multisets are compared by brute force;
 4. search: all triples of open trees with S, U <= 4 vertices (<= 3 inputs per
    vertex) or <= 5 vertices (<= 2 inputs), T <= 3 vertices (<= 3 inputs):
    list of the coincidences lambda_L = lambda_R not explained by eta, S = U or
    S, U linear; in all of them the size distributions differ (hence the shape
    multisets differ: Conjecture conj:asoc holds there).
Exits with status 1 on any failure.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
import sys, time

sys.setrecursionlimit(10000)

# ------------------------------------------------------------ trees ---

def key(t):
    return repr(t)

def canon(t):
    if t is None:
        return None
    return tuple(sorted((canon(c) for c in t), key=key))

def compositions(n, k):
    if k == 0:
        if n == 0:
            yield ()
        return
    for a in range(n + 1):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest

@lru_cache(None)
def gen(n, maxdeg):
    if n == 0:
        return frozenset([None])
    out = set()
    for k in range(1, maxdeg + 1):
        for parts in compositions(n - 1, k):
            for combo in product(*[gen(p, maxdeg) for p in parts]):
                out.add(tuple(sorted(combo, key=key)))
    return frozenset(out)

def open_trees(nv, maxdeg):
    return sorted(gen(nv, maxdeg), key=key)

def is_lin(t):
    return t is None or (len(t) == 1 and is_lin(t[0]))

def size(t):
    return 0 if t is None else 1 + sum(size(c) for c in t)

def prune(t):
    if t is None:
        return None
    return tuple(sorted((prune(c) for c in t if c is not None), key=key))

def chain(k):
    t = None
    for _ in range(k):
        t = (t,)
    return t

def C(m):
    return (None,) * m

def show(t):
    if t is None:
        return 'η'
    if all(c is None for c in t):
        return f'C{len(t)}'
    return f'C{len(t)}[' + ','.join(show(c) for c in t) + ']'

# ------------------------------------------------------------ counts ---

@lru_cache(None)
def sh(S, T):
    if S is None or T is None:
        return 1
    a = b = 1
    for s in S: a *= sh(s, T)
    for t in T: b *= sh(S, t)
    return a + b

@lru_cache(None)
def shapes(S, T):
    """Binary shuffles of unlabelled trees, as shapes with multiplicity."""
    if S is None: return (T,)
    if T is None: return (S,)
    return tuple(tuple(c) for c in product(*[shapes(s, T) for s in S])) + \
           tuple(tuple(c) for c in product(*[shapes(S, t) for t in T]))

@lru_cache(None)
def lamn(S, T, As, Bs):
    """The recursion lam2 of lean/ShuffleAssoc.lean (numbers)."""
    if Bs:
        B, rest = Bs[0], Bs[1:]
        if B is None:
            return lamn(S, T, As, rest)
        return lamn(S, T, tuple(sorted((B,) + As, key=key)), rest) + \
            lamn(S, T, As, tuple(sorted(tuple(B) + rest, key=key)))
    if S is None and T is None:
        return 1 if not As else 0
    tot = 0
    if S is not None:
        p = 1
        for s in S: p *= lamn(s, T, (), As)
        tot += p
    if T is not None:
        p = 1
        for t in T: p *= lamn(S, t, (), As)
        tot += p
    return tot

def Ln(S, T, U): return lamn(S, T, (), (U,))
def Rn(S, T, U): return lamn(U, T, (), (S,))

@lru_cache(None)
def shk3(S, T, U):
    if S is None and T is None and U is None:
        return 1
    def term(X, f):
        if X is None: return 0
        p = 1
        for c in X: p *= f(c)
        return p
    return term(S, lambda s: shk3(s, T, U)) + term(T, lambda t: shk3(S, t, U)) + \
        term(U, lambda u: shk3(S, T, u))

# ---------------------------------------------- size polynomials ---

def padd(a, b):
    n = max(len(a), len(b))
    return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n))

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return tuple(r)

def pshift(a, k=1):
    return (0,) * k + a

def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)

@lru_cache(None)
def lamx(S, T, As, Bs, e=0):
    """sum_{R' in Sh(S,T)} prod_A F°(R',A) prod_B F(R',B) * x^(e |V(R')|), where
    F(R,B) = sum_{X in Sh(R,B)} x^{|V(X)|} and F° counts those with root in R."""
    if Bs:
        B, rest = Bs[0], Bs[1:]
        if B is None:
            return lamx(S, T, As, rest, e + 1)
        return padd(lamx(S, T, tuple(sorted((B,) + As, key=key)), rest, e),
                    pshift(lamx(S, T, As, tuple(B) + rest, e)))
    if S is None and T is None:
        return (1,) if not As else (0,)
    tot = (0,)
    if S is not None:
        p = (1,)
        for s in S: p = pmul(p, lamx(s, T, (), As, e))
        tot = padd(tot, p)
    if T is not None:
        p = (1,)
        for t in T: p = pmul(p, lamx(S, t, (), As, e))
        tot = padd(tot, p)
    return pshift(tot, len(As) + e)

def Lpoly(S, T, U): return trim(lamx(S, T, (), (U,)))
def Rpoly(S, T, U): return trim(lamx(U, T, (), (S,)))

def low(p):
    i = min(j for j, x in enumerate(p) if x)
    return i, p[i]

def Lshapes(S, T, U):
    return Counter(canon(X) for R in shapes(S, T) for X in shapes(R, U))

# ------------------------------------------------------------ search ---

def search(P, Tp):
    classes = {}
    for B in P:
        classes.setdefault(prune(B), []).append(B)
    out = []
    for T in Tp:
        M = {(A, pb): Ln(A, T, Bs[0]) for A in P for pb, Bs in classes.items()}
        for a, Sa in classes.items():
            for b, Ub in classes.items():
                d = {}
                for S in Sa:
                    d.setdefault(M[(S, b)], []).append(S)
                for U in Ub:
                    for S in d.get(M[(U, a)], []):
                        if canon(S) == canon(U) or (is_lin(S) and is_lin(U)):
                            continue
                        out.append((S, T, U))
    return out

# -------------------------------------------------------------- main ---

def main():
    t0 = time.time()
    small = [None] + [t for k in (1, 2, 3) for t in open_trees(k, 2)]

    print("== 1. size polynomials = brute force")
    n = 0
    for S in small:
        for T in small:
            for U in small:
                if Ln(S, T, U) > 300:
                    continue
                assert Ln(S, T, U) == shk3(S, T, U) or not is_lin(U)
                d = Counter(size(X) for R in shapes(S, T) for X in shapes(R, U))
                p = Lpoly(S, T, U)
                assert p == tuple(d[i] for i in range(len(p))), (S, T, U)
                assert sum(p) == Ln(S, T, U) and Rpoly(S, T, U) == Lpoly(U, T, S)
                n += 1
    print(f"   ok on {n} triples ({time.time() - t0:.1f} s)")

    print("== 2. isolation")
    pool = [t for k in (1, 2, 3) for t in open_trees(k, 3)]
    for S in pool:
        for T in pool[:13]:
            ls = [Ln(S, T, C(p)) for p in range(0, 6)]
            rs = [Rn(S, T, C(p)) for p in range(0, 6)]
            assert len(set(ls)) == 1 and all(x < y for x, y in zip(rs, rs[1:])), (S, T)
            assert sum(l == r for l, r in zip(ls, rs)) <= 1
            for U in pool[:13]:
                lj = [Ln((None,) * j + S, T, U) for j in range(4)]
                rj = [Rn((None,) * j + S, T, U) for j in range(4)]
                assert len(set(rj)) == 1 and all(x < y for x, y in zip(lj, lj[1:]))
    for T in pool:
        for m in range(5):
            for p in range(5):
                assert (Ln(C(m), T, C(p)) == Rn(C(m), T, C(p))) == (m == p)
    print(f"   ok ({time.time() - t0:.1f} s)")

    print("== 3. the family (C_2[L_k, eta], C_2, C_2)")
    for k in range(0, 13):
        S = (chain(k), None)
        lv, rv = Ln(S, C(2), C(2)), Rn(S, C(2), C(2))
        assert lv == rv == 2 * sum(i * i for i in range(1, k + 3))
        assert 3 * lv == (k + 2) * (k + 3) * (2 * k + 5)
        if 1 <= k <= 8:
            lp, rp = Lpoly(S, C(2), C(2)), Rpoly(S, C(2), C(2))
            assert low(lp) == (k + 7, 4) and low(rp) == (k + 7, 2), (k, low(lp), low(rp))
        if 1 <= k <= 2:
            assert Lshapes(S, C(2), C(2)) != Lshapes(C(2), C(2), S)
        if k <= 6:
            print(f"   k={k}: lambda_L = lambda_R = {lv}")
    print(f"   min size k+7: 4 in L, 2 in R (k <= 8) ({time.time() - t0:.1f} s)")

    print("== 4. search for coincidences")
    P = [t for k in (1, 2, 3, 4) for t in open_trees(k, 3)] + open_trees(5, 2)
    Tp = [t for k in (1, 2, 3) for t in open_trees(k, 3)]
    co = search(P, Tp)
    seen = {}
    for S, T, U in co:
        seen.setdefault((canon(S), canon(T), canon(U)), (S, T, U))
    nontriv = sorted(seen.values(), key=lambda x: (Ln(*x), key(x)))
    for S, T, U in nontriv:
        lp, rp = Lpoly(S, T, U), Rpoly(S, T, U)
        assert lp != rp, (S, T, U)
        if key(S) <= key(U):
            print(f"   ({show(S)}, {show(T)}, {show(U)}): {Ln(S, T, U)}; "
                  f"min size {low(lp)} vs {low(rp)}")
    print(f"   {len(nontriv)} non-trivial coincidences (ordered triples, up to isomorphism) "
          f"among {len(P)}^2 x {len(Tp)} triples; size distributions differ in all")
    assert len(nontriv) == 22, len(nontriv)

    dt = time.time() - t0
    print(f"ALL OK ({dt:.1f} s)")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print("FAILED", e)
        sys.exit(1)
