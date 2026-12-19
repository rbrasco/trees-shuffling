"""Count shuffles of two trees without enumerating them, and cross-check.

A tree is written as nested tuples: None is the unit tree (a bare edge, no
vertex); a tuple is a vertex whose entries are its input subtrees. So
()          is a stump (vertex with no inputs),
(None,)     is the 1-corolla L_1,
(None, None) is the 2-corolla,
((None,),)  is the linear tree L_2.

Three independent ways to get sh(S, T):
  sh_recursive    : the recursion of Hoffbeck-Moerdijk Prop 3.1 (memoised).
  sh_downsets     : number of subsets of V(S) x V(T) that are down-closed in
                    the S coordinate and up-closed in the T coordinate.
  sh_enumerated   : the thesis' ShuffleLattice breadth-first enumeration.

Run without arguments for the fast checks (random trees).  Run with
--exhaustive to also compare every bound against sh on ALL ordered pairs of
rooted trees with 1..7 vertices (85 trees, 7225 pairs; see rooted_trees).
"""
from functools import lru_cache
from itertools import product
from math import comb, prod
import random
import sys
import types
import os

# ----------------------------------------------------------------- trees ---

def L(n):
    t = None
    for _ in range(n):
        t = (t,)
    return t

def vertices(t, path=()):
    """Vertices of t as paths from the root. Returns a dict path -> parent path."""
    if t is None:
        return {}
    out = {path: path[:-1] if path else None}
    for i, c in enumerate(t):
        out.update(vertices(c, path + (i,)))
    return out

def height(t):
    return 0 if t is None else 1 + max((height(c) for c in t), default=0)

def nverts(t):
    return len(vertices(t))

# ------------------------------------------------- all small rooted trees ---

def partitions(n, m=None):
    """Partitions of n into parts <= m, as non-increasing tuples."""
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

@lru_cache(maxsize=None)
def rooted_trees(n):
    """Rooted trees with n vertices (vertex posets: children unordered, no
    bare edges, so () is the single vertex), one representative per
    isomorphism class, with children sorted.  Counts 1,1,2,4,9,20,48,..."""
    if n == 1:
        return [()]
    res = set()
    for parts in partitions(n - 1):
        for combo in product(*[rooted_trees(p) for p in parts]):
            res.add(tuple(sorted(combo)))
    return sorted(res)

def all_trees(max_vertices):
    """All rooted trees with 1..max_vertices vertices (85 for max_vertices = 7)."""
    out = []
    for n in range(1, max_vertices + 1):
        out += rooted_trees(n)
    return out

# ------------------------------------------------------------ recursion ---

@lru_cache(maxsize=None)
def sh_recursive(S, T):
    if S is None or T is None:
        return 1
    return prod(sh_recursive(Si, T) for Si in S) + prod(sh_recursive(S, Tj) for Tj in T)

# ------------------------------------------------------------- downsets ---

def downsets_of_tree_poset(t):
    """All down-sets of V(t) (root minimal), as frozensets of vertex paths."""
    if t is None:
        return [frozenset()]
    child_sets = [downsets_of_tree_poset(c) for c in t]
    result = [frozenset()]
    for combo in product(*child_sets):
        s = {()}
        for i, cs in enumerate(combo):
            s |= {(i,) + p for p in cs}
        result.append(frozenset(s))
    return result

def sh_downsets(S, T):
    """Count order-preserving maps w -> A_w from V(T) to the lattice J(V(S)).
    Such a map is the same thing as a subset A of V(S) x V(T) that is
    down-closed in V(S) and up-closed in V(T)."""
    J = downsets_of_tree_poset(S)
    if T is None:
        return 1
    def count(t, lower):
        # number of assignments to the vertex poset of t with every value
        # containing `lower`
        if t is None:
            return 1
        total = 0
        for A in J:
            if lower <= A:
                total += prod(count(c, A) for c in t)
        return total
    return count(T, frozenset())

def sh_downsets_bruteforce(S, T):
    VS, VT = list(vertices(S)), list(vertices(T))
    cells = [(v, w) for v in VS for w in VT]
    def leq_S(a, b):  # a below b in V(S): a is a prefix of b
        return b[:len(a)] == a
    n = 0
    for mask in range(1 << len(cells)):
        A = {cells[i] for i in range(len(cells)) if mask >> i & 1}
        ok = True
        for (v, w) in A:
            for v2 in VS:
                if leq_S(v2, v) and (v2, w) not in A:
                    ok = False; break
            if not ok: break
            for w2 in VT:
                if leq_S(w, w2) and (v, w2) not in A:
                    ok = False; break
            if not ok: break
        n += ok
    return n

# -------------------------------------------------------- thesis module ---

def _load_thesis_module():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "tree_shuffle"))
    if "igraph" not in sys.modules:          # latex_gen imports igraph; stub it
        sys.modules["igraph"] = types.ModuleType("igraph")
    import lattice, utils, operad  # noqa
    return lattice, utils, operad

def to_thesis_string(t, colour):
    """Serialise a tree (no stumps allowed) into the thesis' string format."""
    ops, counter = [], [0]
    def edge_name(k):
        return f"e{k}"
    def walk(node, trunk):
        name = f"{counter[0]}{colour}"; counter[0] += 1
        branches = []
        for c in node:
            counter[0] += 1
            b = edge_name(counter[0])
            branches.append(b)
            if c is not None:
                walk(c, b)
        ops.append(f"{name}({','.join(branches)};{trunk})")
    walk(t, "r")
    return "|".join(ops)

def sh_enumerated(S, T):
    lattice, utils, operad = _load_thesis_module()
    Ss = utils.string_to_tree_space(to_thesis_string(S, "W"), operad.Operad())
    Ts = utils.string_to_tree_space(to_thesis_string(T, "B"), operad.Operad())
    shl = lattice.ShuffleLattice(Ss, Ts)
    return len(shl.dictionary), shl.nb_percolations

# ---------------------------------------------------------------- bounds ---

def order_polynomial(P, n):
    """Omega_{V(P)}(n+1) = sh(P, L_n): number of maps V(P) -> {0..n} that are
    weakly increasing from the root towards the leaves."""
    @lru_cache(maxsize=None)
    def f(t, lo):
        if t is None:
            return 1
        return sum(prod(f(c, v) for c in t) for v in range(lo, n + 1))
    return f(P, 0)

def width(t):
    """Number of maximal vertices of V(t) (leaves of the reduced tree)."""
    if t is None:
        return 0
    return max(1, sum(width(c) for c in t))

def n_downsets(t):
    """|J(V(t))| = sh(t, L_1): the empty set plus the root-containing subtrees."""
    if t is None:
        return 1
    return 1 + prod(n_downsets(c) for c in t)

def chain_partition(t):
    """Greedy partition of V(t) into chains: each vertex joins the chain of its
    tallest child. Returns the chain lengths."""
    lengths = []
    def walk(node):
        # returns length of the chain continuing through this vertex
        if node is None:
            return 0
        childs = [walk(c) for c in node]
        best = max(childs, default=0)
        if childs:
            i = childs.index(best)
            for j, l in enumerate(childs):
                if j != i and l:
                    lengths.append(l)
        return best + 1
    top = walk(t)
    if top:
        lengths.append(top)
    return lengths

def bounds(S, T):
    """Closed-form bounds from one principle: sh is monotone in the posets.
    Deleting vertices lowers the count; deleting comparabilities raises it.

    lower: replace V(T) by a linear extension (a chain on all its vertices):
           sh(S,T) >= Omega_{V(S)}(|V(T)|+1) >= C(|V(S)|+|V(T)|, |V(S)|)
           and, with w = width (number of maximal vertices) and
           d(T) = |J(V(T))|, the induced subposet leaves(S) x V(T)^op gives
           sh(S,T) >= d(T)^{w_S} >= 2^{w_S w_T}.
    upper: cut V(T) into disjoint chains (a partition into width(T) chains):
           sh(S,T) <= prod_c Omega_{V(S)}(|c|+1)
                   <= prod_{c, c'} C(|c|+|c'|, |c|)   (also cutting S)

    Returns (binom_lower, two_pow_lower, omega_lower, omega_upper, binom_upper):
      binom_lower   = C(n_S + n_T, n_S)                 (plain binomial)
      two_pow_lower = 2^{w_S w_T}
      omega_lower   = max(Omega_{V(S)}(n_T+1), Omega_{V(T)}(n_S+1),
                          d(T)^{w_S}, d(S)^{w_T})       (Teorema 3.3)
      omega_upper   = min over the two chain partitions of prod_c Omega(|c|+1)
      binom_upper   = prod_{c in cS, c' in cT} C(|c|+|c'|, |c|)
    """
    nS, nT = nverts(S), nverts(T)
    binom_lower = comb(nS + nT, nS)
    two_pow_lower = 2 ** (width(S) * width(T))
    # leaves(S) x V(T)^op is an induced subposet made of w_S disjoint copies
    # of V(T)^op, so sh(S,T) >= D(V(T))^{w_S}; D(V(T)) = 1 + prod_j D(V(T_j)).
    width_lower = max(n_downsets(T) ** width(S), n_downsets(S) ** width(T))
    omega_lower = max(order_polynomial(S, nT), order_polynomial(T, nS), width_lower)
    cS, cT = chain_partition(S), chain_partition(T)
    omega_upper = min(prod(order_polynomial(S, l) for l in cT),
                      prod(order_polynomial(T, l) for l in cS))
    binom_upper = prod(comb(a + b, a) for a in cS for b in cT)
    return binom_lower, two_pow_lower, omega_lower, omega_upper, binom_upper

def branches(t):
    """Branches of the reduced tree of t: for every root-to-top-vertex path
    (bare edges removed, so a vertex with no child vertex is a top vertex)
    the number of vertices on it.  Their maximum is the height of t."""
    subs = [c for c in t if c is not None]
    if not subs:
        return [1]
    return [1 + b for c in subs for b in branches(c)]

def hoffbeck_moerdijk_bounds(S, T):
    """Proposition 3.3 of Hoffbeck-Moerdijk, for the reduced trees of S and T.

    With alpha running over the branches of S (root-to-top-vertex paths,
    |alpha| = number of vertices on the path), beta over those of T, and
    ht = maximal branch length:

      lower  = C(ht S + ht T, ht S)
      sharp  = prod_{alpha,beta} C(|alpha|-1+|beta|, |beta|)
             + prod_{alpha,beta} C(|alpha|+|beta|-1, |alpha|)
      coarse = prod_{alpha,beta} C(|alpha|+|beta|, |beta|)

    and lower <= sh(S,T) <= sharp <= coarse.  Returns (lower, sharp, coarse).
    """
    hS, hT = height(S), height(T)
    bS, bT = branches(S), branches(T)
    lower = comb(hS + hT, hS)
    sharp = (prod(comb(a - 1 + b, b) for a in bS for b in bT)
             + prod(comb(a + b - 1, a) for a in bS for b in bT))
    coarse = prod(comb(a + b, b) for a in bS for b in bT)
    return lower, sharp, coarse

RATIO_NAMES = ["omega_upper/sh", "binom_upper/sh", "sh/best_lower", "sh/binom_lower",
               "sh/two_pow_lower", "sh/HM_lower", "HM_sharp_upper/sh", "HM_coarse_upper/sh"]

def bound_ratios(S, T):
    """Check every bound against sh(S,T) and return the ratios listed in
    RATIO_NAMES together with the flag omega_upper <= HM_sharp_upper."""
    a = sh_recursive(S, T)
    bl, tl, ol, ou, bu = bounds(S, T)
    hl, hs, hc = hoffbeck_moerdijk_bounds(S, T)
    best_lower = max(ol, n_downsets(T) ** width(S), n_downsets(S) ** width(T))
    assert bl <= ol and tl <= ol and best_lower <= a <= ou <= bu, (S, T, bl, tl, ol, a, ou, bu)
    assert hl <= a <= hs <= hc, (S, T, hl, a, hs, hc)
    ratios = [ou / a, bu / a, a / best_lower, a / bl, a / tl, a / hl, hs / a, hc / a]
    return ratios, ou <= hs

def worst_ratios(pairs):
    """Worst ratio of every bound over the given (S, T) pairs, and the number
    of pairs where the chain-partition upper bound exceeds HM's sharp one."""
    worst = [1.0] * len(RATIO_NAMES)
    violations, n = 0, 0
    for S, T in pairs:
        ratios, ok = bound_ratios(S, T)
        worst = [max(w, r) for w, r in zip(worst, ratios)]
        violations += not ok
        n += 1
    return worst, violations, n

def print_annex_bounds(big_S, big_T):
    bl, tl, ol, ou, bu = bounds(big_S, big_T)
    hl, hs, hc = hoffbeck_moerdijk_bounds(big_S, big_T)
    print(f"   ours        : binom_lower = {bl}, two_pow_lower = {tl}, omega_lower = {ol},"
          f" omega_upper = {ou}, binom_upper = {bu}")
    print(f"   Hoffbeck-M. : lower = {hl}, sharp upper = {hs} (reduced trees, expected 1552),"
          f" coarse upper = {hc}")
    assert hs == 1552

# --------------------------------------------------------- random trees ---

def random_tree(n, rng, allow_stumps=False):
    """Random rooted tree with n vertices. Every vertex without child vertices
    gets one leaf edge unless stumps are allowed."""
    parents = [None] + [rng.randrange(i) for i in range(1, n)]
    children = [[] for _ in range(n)]
    for i in range(1, n):
        children[parents[i]].append(i)
    def build(i):
        kids = [build(c) for c in children[i]]
        extra = rng.randrange(0, 2)
        if not kids and not (allow_stumps and rng.random() < 0.3):
            extra = max(extra, 1)
        return tuple(kids + [None] * extra)
    return build(0)

# ------------------------------------------------------------------ main ---

if __name__ == "__main__":
    rng = random.Random(1)

    print("== linear trees: sh(L_n, L_m) == C(n+m, n)")
    assert all(sh_recursive(L(n), L(m)) == comb(n + m, n) for n in range(7) for m in range(7))
    print("   ok")

    print("== thesis examples")
    ex_S = ((None,),)                                   # 0W(b;a)|1W(d;b)
    ex_T = (None, (None,))                              # 0B(b,c;a)|1B(d;c)
    print("   example in README:", sh_recursive(ex_S, ex_T), "(expected 6)")
    big_S = ((None, None, None), (None, None, None))    # annex example
    big_T = (((None, None),), ((None, None),))
    print("   annex example:", sh_recursive(big_S, big_T), "(expected 296)")

    print("== recursion vs down-set count (random trees, stumps allowed)")
    for k in range(300):
        S = random_tree(rng.randrange(1, 7), rng, allow_stumps=True)
        T = random_tree(rng.randrange(1, 7), rng, allow_stumps=True)
        a, b = sh_recursive(S, T), sh_downsets(S, T)
        assert a == b, (S, T, a, b)
        if nverts(S) * nverts(T) <= 12:
            assert a == sh_downsets_bruteforce(S, T), (S, T)
    print("   ok")

    print("== recursion vs thesis enumerator (random trees, no stumps)")
    checked = 0
    for k in range(60):
        S = random_tree(rng.randrange(1, 5), rng)
        T = random_tree(rng.randrange(1, 5), rng)
        a = sh_recursive(S, T)
        if a > 400:
            continue
        n_enum, n_formula = sh_enumerated(S, T)
        assert a == n_enum == n_formula, (S, T, a, n_enum, n_formula)
        checked += 1
    print(f"   ok ({checked} pairs)")

    print("== bounds (random trees)")
    pairs = [(random_tree(rng.randrange(1, 9), rng), random_tree(rng.randrange(1, 9), rng))
             for k in range(400)]
    worst, violations, n = worst_ratios(pairs)
    for name, w in zip(RATIO_NAMES, worst):
        print(f"   worst {name:18s} = {w:.3g}")
    print(f"   omega_upper > HM_sharp_upper on {violations} of {n} pairs")

    print("== bounds on the annex example (sh = 296)")
    print_annex_bounds(big_S, big_T)

    if "--exhaustive" in sys.argv[1:]:
        print("== EXHAUSTIVE: all ordered pairs of rooted trees with 1..7 vertices")
        ts = all_trees(7)
        print(f"   trees: {len(ts)}  (expected 85)")
        assert len(ts) == 85
        pairs = [(S, T) for S in ts for T in ts]
        worst, violations, n = worst_ratios(pairs)
        print(f"   pairs: {n}  (expected 7225)")
        assert n == 7225
        for name, w in zip(RATIO_NAMES, worst):
            print(f"   worst {name:18s} = {w:.6g}")
        print(f"   omega_upper <= HM_sharp_upper on every pair: {violations == 0}"
              f"  (violations: {violations} of {n})")
        print("   annex example again (sh = 296):")
        print_annex_bounds(big_S, big_T)
