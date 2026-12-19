"""Rank structure of the shuffle lattice J(V(S)^op x V(T)).

Tree format as in shuffle_count.py (None = bare edge, tuple = vertex).

Orientation.  Heights are counted from R_1, in the B-orientation of the
paper: a shuffle R is encoded by B_R, the set of pairs (v, w) in V(S) x V(T)
with w (a vertex of T) below v (a vertex of S) in R; B_R is up-closed in
V(S) and down-closed in V(T), and R_1 (S at the root, T grafted on top of
it) has B = empty set.  h(R) = |B_R| is the number of percolations from R_1
to R.  The down-sets A of shuffle_poset.py are the complements,
A_R = V(S) x V(T) \ B_R (down-closed in V(S), up-closed in V(T), R_1 = the
full set), so h(R) = n_S n_T - |A_R|.

  rank_poly(S, T)   -> coefficients of F_{S,T}(q) = sum_R q^{h(R)}, heights
                       h(R) = |B_R| counted from R_1 as above, by the
                       q-analogue of the recursion
                           F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j)
                       (crossing the root of T first puts the n_S pairs
                       (v, root_T) into B).
  max_chains(S, T)  -> number of maximal chains of the lattice = number of
                       linear extensions of V(S)^op x V(T) = number of ways to
                       go from R_1 to R_N by single percolations.
  width(S, T)       -> size of a largest antichain (Dilworth / matching).

Run as a script to check the q-recursion against the level counts of the
lattice of shuffle_poset.py, the reversal law
F(T,S)(q) = q^{n_S n_T} F(S,T)(1/q) (swapping S and T replaces B_R by its
complement), the smallest non-unimodal examples, the hook-length check for
linear trees and the Sperner property on small lattices.

The generator of all small rooted trees (rooted_trees / all_trees) lives in
shuffle_count.py and is re-exported here.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial
import sys, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_count import vertices, sh_recursive, nverts, L, rooted_trees, all_trees  # noqa: F401
from shuffle_poset import shuffle_lattice


# ---------------------------------------------------------- polynomials ---

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

def pprod(ps):
    out = [1]
    for p in ps:
        out = pmul(out, p)
    return out

@lru_cache(maxsize=None)
def rank_poly(S, T):
    """Coefficients c_0..c_{n_S n_T} with c_k = number of shuffles at height k."""
    if S is None or T is None:
        return (1,)
    first = pprod([rank_poly(Si, T) for Si in S])
    second = [0] * nverts(S) + pprod([rank_poly(S, Tj) for Tj in T])
    return tuple(padd(first, second))

def unimodal(p):
    i = p.index(max(p))
    return all(p[k] <= p[k + 1] for k in range(i)) and all(p[k] >= p[k + 1] for k in range(i, len(p) - 1))

def symmetric(p):
    return list(p) == list(reversed(p))


# -------------------------------------------------------------- lattice ---

def lattice_levels(S, T):
    downsets, _ = shuffle_lattice(S, T)
    cells = nverts(S) * nverts(T)
    counts = Counter(cells - len(A) for A in downsets)
    return [counts[k] for k in range(cells + 1)]

def max_chains(S, T):
    downsets, covers = shuffle_lattice(S, T)
    up = defaultdict(list)
    for a, b in covers:
        up[a].append(b)
    ways = [0] * len(downsets)
    by_height = sorted(range(len(downsets)), key=lambda i: len(downsets[i]))
    ways[by_height[0]] = 1
    for i in by_height:
        for j in up[i]:
            ways[j] += ways[i]
    return ways[by_height[-1]]

def width(S, T):
    """Largest antichain, by Dilworth: n minus a maximum matching of the
    comparability bipartite graph."""
    downsets, covers = shuffle_lattice(S, T)
    n = len(downsets)
    up = defaultdict(set)
    for a, b in covers:
        up[a].add(b)
    reach = {}
    for i in sorted(range(n), key=lambda i: len(downsets[i]), reverse=True):
        r = set()
        for j in up[i]:
            r |= {j} | reach[j]
        reach[i] = r
    match = {}
    sys.setrecursionlimit(max(10000, 4 * n))
    def augment(u, seen):
        for v in reach[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match or augment(match[v], seen):
                match[v] = u
                return True
        return False
    return n - sum(augment(u, set()) for u in range(n))

def syt_rectangle(a, b):
    """Standard Young tableaux of the a x b rectangle (hook length formula)."""
    den = 1
    for i in range(a):
        for j in range(b):
            den *= (a - i) + (b - j) - 1
    return factorial(a * b) // den


# ----------------------------------------------------------------- main ---

if __name__ == "__main__":
    import random
    rng = random.Random(3)
    big_S = ((None, None, None), (None, None, None))
    big_T = (((None, None),), ((None, None),))
    ex_S, ex_T = ((None,),), (None, (None,))

    print("== q-recursion vs level counts of the lattice")
    from shuffle_count import random_tree
    for _ in range(60):
        S = random_tree(rng.randint(1, 5), rng, allow_stumps=True)
        T = random_tree(rng.randint(1, 5), rng, allow_stumps=True)
        p = rank_poly(S, T)
        assert list(p) == lattice_levels(S, T), (S, T)
        assert sum(p) == sh_recursive(S, T)
        assert list(rank_poly(T, S)) == list(reversed(p)), "reversal law"
    print("   ok (60 random pairs, reversal law included)")
    print("   annex example F_{S,T}:", list(rank_poly(big_S, big_T)))
    print("   README example  F_{S,T}:", list(rank_poly(ex_S, ex_T)))

    print("== unimodality and symmetry over all pairs of trees with <= 7 vertices")
    ts = all_trees(7)
    polys = {(S, T): rank_poly(S, T) for S in ts for T in ts}
    nonuni = sorted((nverts(S) + nverts(T), S, T) for (S, T), p in polys.items() if not unimodal(p))
    print("   pairs:", len(polys), " non-unimodal:", len(nonuni))
    for n, S, T in nonuni[:4]:
        print("     n_S+n_T =", n, " S =", S, " T =", T, " F =", list(rank_poly(S, T)))
    assert nonuni[0][0] == 8
    sym = {k for k, p in polys.items() if symmetric(p)}
    def chain(t):
        return t == () or (len(t) == 1 and chain(t[0]))
    explained = {(S, T) for (S, T) in polys if S == T or (chain(S) and chain(T))}
    assert sym == explained
    print("   symmetric:", len(sym), "= pairs with S = T or both trees linear:", len(explained))

    print("== maximal chains = linear extensions of V(S)^op x V(T)")
    for a in range(1, 4):
        for b in range(1, 4):
            assert max_chains(L(a), L(b)) == syt_rectangle(a, b)
    print("   linear trees: hook length formula ok (a, b <= 3)")
    for name, S, T in [("README example (6)", ex_S, ex_T), ("Ejemplo 4.6 (14)", ((None, None),), ((None,), (None,))),
                       ("St_2 x St_2 (50)", ((), ()), ((), ())), ("annex example (296)", big_S, big_T)]:
        print(f"   {name:22s} maximal chains = {max_chains(S, T)}")

    print("== Sperner property (largest antichain = largest level) on lattices with <= 1500 elements")
    checked, bad = 0, []
    for S in ts:
        for T in ts:
            # unordered pairs: the lattice of (T, S) is the dual of that of (S, T)
            if (nverts(S), S) > (nverts(T), T) or nverts(S) + nverts(T) > 8 or sh_recursive(S, T) > 1500:
                continue
            checked += 1
            if width(S, T) != max(rank_poly(S, T)):
                bad.append((S, T))
    print("   checked", checked, "pairs; counterexamples:", bad)
    assert not bad
