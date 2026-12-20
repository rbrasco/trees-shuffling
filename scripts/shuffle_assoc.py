"""Triple shuffles and the two bracketings of the dendroidal tensor product.

For trees with leaves S, T, U (None = unit tree eta, a tuple = a vertex whose
entries are its inputs; () is a stump) we compare

  all(S,T,U) : the triple shuffles,
  L(S,T,U)   : the triple shuffles R'' of (R', U) with R' a shuffle of (S, T)
               (the maximal trees of (S (x) T) (x) U, seen in the triple product),
  R(S,T,U)   : the same for S (x) (T (x) U),

and the "pair-consistent" triple shuffles (for v in S, w in T the order in
which v and w are crossed is the same on every branch through both).

Checked here (independently of nfold_shuffles.py):
 1. open trees: L = pair-consistent on (S,T), R = pair-consistent on (T,U),
    |L| = sum_{R' in Sh(S,T)} sh(R',U) = lam2 recursion, |all| = shk recursion;
 2. stumps break 1: (L1, L1, C2[C0,C0]) has 33 pair-consistent, 27 iterated;
 3. |L| <= |all| with equality iff S = eta or T = eta or U linear (open trees),
    and symmetrically for R; |R(S,T,U)| = |L(U,T,S)|;
 4. corollas: |all| = 2^m+2^n+2^p, |L| = 2+2^m+2^n, |R| = 2+2^n+2^p;
 5. minimality of (L1, L1, C2); the multiset of shapes of the maximal trees
    separates the two bracketings whenever the counts do not trivially agree.
Exits with status 1 on any failure.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
import sys, time

# ------------------------------------------------------------ trees ---

def label(t, i, path=()):
    """Vertices become (tag, children) with tag = (tree index, path)."""
    if t is None:
        return None
    return ((i, path), tuple(label(c, i, path + (j,)) for j, c in enumerate(t)))

def canon(t):
    """Shape of an unlabelled tree up to isomorphism (forgets planar order)."""
    if t is None:
        return None
    return tuple(sorted((canon(c) for c in t), key=repr))

def open_trees(nv, maxdeg):
    """Open trees (no stumps) with nv vertices, up to isomorphism."""
    @lru_cache(None)
    def gen(n):
        if n == 0:
            return frozenset([None])
        out = set()
        for k in range(1, maxdeg + 1):
            for parts in compositions(n - 1, k):
                for combo in product(*[gen(p) for p in parts]):
                    out.add(tuple(sorted(combo, key=repr)))
        return frozenset(out)
    return sorted(gen(nv), key=repr)

def compositions(n, k):
    if k == 0:
        if n == 0:
            yield ()
        return
    for a in range(n + 1):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest

def is_lin(t):
    return t is None or (len(t) == 1 and is_lin(t[0]))

# ------------------------------------------------- labelled enumeration ---

def shuffles(trees):
    """All k-fold shuffles of labelled trees, as labelled trees (a list)."""
    trees = [t for t in trees if t is not None]
    if not trees:
        return [None]
    out = []
    for i, (tag, kids) in enumerate(trees):
        rest = [shuffles(trees[:i] + [c] + trees[i + 1:]) for c in kids]
        out.extend((tag, combo) for combo in product(*rest))
    return out

def branches(R, pre=()):
    if R is None:
        return [pre]
    tag, kids = R
    if not kids:
        return [pre + (tag,)]
    return [b for k in kids for b in branches(k, pre + (tag,))]

def pair_consistent(R, a, b):
    order = {}
    for br in branches(R):
        for x, v in enumerate(br):
            for y, w in enumerate(br):
                if v[0] == a and w[0] == b and order.setdefault((v, w), x < y) != (x < y):
                    return False
    return True

def sets(S, T, U):
    S, T, U = label(S, 0), label(T, 1), label(U, 2)
    full = shuffles([S, T, U])
    allset = set(full)
    assert len(allset) == len(full)
    left = {X for Rp in shuffles([S, T]) for X in shuffles([Rp, U])}
    right = {X for Rp in shuffles([T, U]) for X in shuffles([S, Rp])}
    lc = {X for X in allset if pair_consistent(X, 0, 1)}
    rc = {X for X in allset if pair_consistent(X, 1, 2)}
    return allset, left, right, lc, rc

# ---------------------------------------------------- numeric formulas ---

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
    """Binary shuffles of unlabelled trees, as a tuple of shapes (multiplicity)."""
    if S is None: return (T,)
    if T is None: return (S,)
    return tuple(tuple(c) for c in product(*[shapes(s, T) for s in S])) + \
           tuple(tuple(c) for c in product(*[shapes(S, t) for t in T]))

def Lcount(S, T, U): return sum(sh(R, U) for R in shapes(S, T))
def Rcount(S, T, U): return sum(sh(S, R) for R in shapes(T, U))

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

@lru_cache(None)
def lam2(S, T, As, Bs):
    """The recursion Tree.PTree.lam2 of lean/ShuffleAssoc.lean."""
    if Bs:
        B, rest = Bs[0], Bs[1:]
        if B is None:
            return lam2(S, T, As, rest)
        return lam2(S, T, (B,) + As, rest) + lam2(S, T, As, tuple(B) + rest)
    if S is None and T is None:
        return 1 if not As else 0
    total = 0
    if S is not None:
        p = 1
        for s in S: p *= lam2(s, T, (), As)
        total += p
    if T is not None:
        p = 1
        for t in T: p *= lam2(S, t, (), As)
        total += p
    return total

def Lshapes(S, T, U):
    return Counter(canon(X) for R in shapes(S, T) for X in shapes(R, U))

# ------------------------------------------------------------------ main ---

def main():
    t0 = time.time()
    L1, C2 = (None,), (None, None)
    C = lambda m: (None,) * m

    print("== 1. open trees: iterated = pair-consistent, counts = formulas")
    pool = [None] + open_trees(1, 3) + open_trees(2, 2) + open_trees(3, 2)
    n = 0
    for S in pool:
        for T in pool:
            for U in pool:
                if shk3(S, T, U) > 400:
                    continue
                allset, left, right, lc, rc = sets(S, T, U)
                assert left == lc and right == rc, (S, T, U)
                assert left <= allset and right <= allset
                assert len(allset) == shk3(S, T, U)
                assert len(left) == Lcount(S, T, U) == lam2(S, T, (), (U,)), (S, T, U)
                assert len(right) == Rcount(S, T, U) == lam2(U, T, (), (S,))
                n += 1
    print(f"   ok on {n} triples")

    print(f"   ({time.time() - t0:.1f} s)")
    print("== 2. stumps: (L1, L1, C2[C0,C0])")
    U = ((), ())
    allset, left, right, lc, rc = sets(L1, L1, U)
    print(f"   all = {len(allset)}, pair-consistent on (S,T) = {len(lc)}, "
          f"iterated (S*T)*U = {len(left)}, sum formula = {Lcount(L1, L1, U)}")
    assert (len(allset), len(lc), len(left), Lcount(L1, L1, U)) == (35, 33, 27, 28)
    assert left < lc
    allset, left, right, lc, rc = sets(L1, L1, C(0))
    assert len(left) < Lcount(L1, L1, C(0)) and len(allset) < Lcount(L1, L1, C(0))

    print("== 3. |L| <= |all|, equality iff S or T = eta or U linear; |R(S,T,U)| = |L(U,T,S)|")
    big = [None] + [t for k in (1, 2, 3) for t in open_trees(k, 3)]
    n = 0
    for S in big:
        for T in big:
            for U in big:
                a, l, r = shk3(S, T, U), Lcount(S, T, U), Rcount(S, T, U)
                assert r == Lcount(U, T, S) and a == shk3(U, T, S)
                assert l <= a and r <= a
                assert (l == a) == (S is None or T is None or is_lin(U)), (S, T, U)
                assert (r == a) == (T is None or U is None or is_lin(S)), (S, T, U)
                n += 1
    print(f"   ok on {n} triples")

    print(f"   ({time.time() - t0:.1f} s)")
    print("== 4. corollas")
    for m in range(7):
        for nn in range(7):
            for p in range(7):
                a, l, r = shk3(C(m), C(nn), C(p)), Lcount(C(m), C(nn), C(p)), Rcount(C(m), C(nn), C(p))
                assert a == 2**m + 2**nn + 2**p and l == 2 + 2**m + 2**nn and r == 2 + 2**nn + 2**p
                if min(m, nn, p) >= 1 and m + nn + p <= 7:
                    allset, left, right, _, _ = sets(C(m), C(nn), C(p))
                    assert (len(allset), len(left), len(right)) == (a, l, r)
    print("   all = 2^m+2^n+2^p, L = 2+2^m+2^n, R = 2+2^n+2^p  (m,n,p <= 6)")

    print(f"   ({time.time() - t0:.1f} s)")
    print("== 5. minimality and a finer invariant")
    witnesses = [(S, T, U) for S in open_trees(1, 3) for T in open_trees(1, 3) for U in open_trees(1, 3)
                 if Lcount(S, T, U) != Rcount(S, T, U)]
    assert all(len(S) != len(U) for S, T, U in witnesses)
    assert min(len(S) + len(T) + len(U) for S, T, U in witnesses) == 4
    pool3 = [None] + [t for k in (1, 2, 3) for t in open_trees(k, 3)]
    coincid, separated, nontriv = [], 0, 0
    for S in pool3:
        for T in pool3:
            for U in pool3:
                if None in (S, T, U) or canon(S) == canon(U) or (is_lin(S) and is_lin(U)):
                    continue
                if Lcount(S, T, U) == Rcount(S, T, U):
                    coincid.append((S, T, U))
                    assert Lshapes(S, T, U) != Lshapes(U, T, S)
                if shk3(S, T, U) <= 300:
                    nontriv += 1
                    separated += Lshapes(S, T, U) != Lshapes(U, T, S)
    assert separated == nontriv
    print(f"   {len(coincid)} triples with S != U, not both linear, and |L| = |R|; "
          f"e.g. {coincid[0]}; shape multisets differ in all of them")
    print(f"   shape multisets of L and R differ on all {nontriv} such triples with |all| <= 300")

    print("== table")
    star = ((None,), (None,))
    for name, ts in [("L1,L1,C2", (L1, L1, C2)), ("L2,L1,C2", ((L1,), L1, C2)),
                     ("L1,L1,St2", (L1, L1, star)), ("C2,C2,C2", (C2, C2, C2)),
                     ("L2,C2,C2", ((L1,), C2, C2)), ("St2,L1,C2", (star, L1, C2))]:
        print(f"   {name:10s} all = {shk3(*ts):3d}  (S*T)*U = {Lcount(*ts):3d}  S*(T*U) = {Rcount(*ts):3d}")
    dt = time.time() - t0
    print(f"ALL OK ({dt:.1f} s)")

if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print("FAILED", e)
        sys.exit(1)
