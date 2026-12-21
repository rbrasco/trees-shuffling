"""Non-degenerate dendrices (faces) of Omega[S] (x) Omega[T], counted by dimension (goal N12).

Trees are nested tuples as in shuffle_count.py: None is an edge without a vertex above it (a leaf),
a tuple is a vertex whose entries are its input subtrees.  Only trees WITHOUT stumps are used.
An edge of a tree is its path from the root (a tuple of child indices); the vertex above a
non-leaf edge s is named s, and the vertex below a non-root edge s is s[:-1].

A face of the tensor product is identified with its edge set A, a subset of E(S) x E(T); its
dimension is its number of vertices, |A| - |max A|.  The f-polynomial is f_{S,T}(z) = sum_A z^dim A.

Notes: wip/round21/n12/n12.tex (ES), n12_en.tex (EN).  Checks (all must pass; about 30 s):
  1. every shuffle R_B (built from an order ideal B of V(S)^op x V(T)) has edge set
     { (s,t) : x(s,t) in B, y(s,t) not in B }      (edge criterion, Lemma lema:n12aristas);
  2. the union of the faces of all shuffles (as edge sets) equals the set of A with
     (C) no crossing pair and (F) a minimum + cut condition        (Theorem teo:n12caras);
     the shuffles containing a face form the interval [down(X_A), complement of up(Y_A)];
  3. the Moebius / inclusion-exclusion formula over the lattice and the "new faces" form;
  4. the recursion G = 1 + zQ, Pi = 1 + (1+z)Q                         (Theorem teo:n12rec);
  5. Euler characteristic f(-1) = l_S l_T for all pairs of small trees;
  6. closed forms for (L_m, L_n), (C_k, L_n), (C_k, C_l), (C_k, St).
"""
from functools import lru_cache
from itertools import product
from math import comb, factorial
import sys
import time

# ------------------------------------------------------------------ polynomials (lists) ---

def padd(*ps):
    n = max(len(p) for p in ps)
    return trim([sum(p[i] if i < len(p) else 0 for p in ps) for i in range(n)])

def pneg(p):
    return [-c for c in p]

def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)

def ppow(p, k):
    r = [1]
    for _ in range(k):
        r = pmul(r, p)
    return r

def pprod(ps):
    r = [1]
    for p in ps:
        r = pmul(r, p)
    return r

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def peval(p, x):
    return sum(c * x ** i for i, c in enumerate(p))

Z = [0, 1]          # z
W = [1, 1]          # w = 1 + z

# ------------------------------------------------------------------------------ trees ---

def L(n):
    t = None
    for _ in range(n):
        t = (t,)
    return t

def Cor(k, subs=None):
    return tuple([None] * k) if subs is None else tuple(subs)

def St(ks):  # star C_a[C_{k_1},...,C_{k_a}]
    return tuple(Cor(k) for k in ks)

def sub(t, p):
    for i in p:
        t = t[i]
    return t

def edges(t, p=()):
    out = [p]
    if t is not None:
        for i, c in enumerate(t):
            out += edges(c, p + (i,))
    return out

def verts(t):
    return [e for e in edges(t) if sub(t, e) is not None]

def nleaves(t):
    return 1 if t is None else sum(nleaves(c) for c in t)

def pre(a, b):  # a <= b in the tree order of edges/vertices
    return len(a) <= len(b) and b[:len(a)] == a

def canon(t):
    return None if t is None else tuple(sorted((canon(c) for c in t), key=repr))

def trees_upto(size):
    """All stump-free trees (up to iso) with #vertices + #leaves <= size, at least one vertex."""
    @lru_cache(None)
    def of_size(n):  # trees (possibly None) of exact size n; None has size 1
        res = {None} if n == 1 else set()
        if n >= 2:
            for f in multisets(n - 1):
                if f:
                    res.add(canon(tuple(f)))
        return frozenset(res)
    @lru_cache(None)
    def multisets(n):
        out = set()
        def rec(rem, acc):
            if rem == 0:
                out.add(tuple(sorted(acc, key=repr)))
                return
            for k in range(1, rem + 1):
                for t in of_size(k):
                    rec(rem - k, acc + [t])
        rec(n, [])
        return frozenset(out)
    res = set()
    for n in range(2, size + 1):
        res |= {t for t in of_size(n) if t is not None}
    return sorted(res, key=lambda t: (len(edges(t)), repr(t)))

# --------------------------------------------------------- shuffles from order ideals ---

def poset_P(S, T):
    P = [(v, w) for v in verts(S) for w in verts(T)]
    # (v',w') <=_P (v,w) iff v <= v' in S and w' <= w in T
    below = {p: [q for q in P if q != p and pre(p[0], q[0]) and pre(q[1], p[1])] for p in P}
    return P, below

def ideals(S, T):
    P, below = poset_P(S, T)
    # linear extension: sort by (-depth in S, depth in T) so lower elements come first
    P.sort(key=lambda p: (-len(p[0]), len(p[1])))
    out = []
    def rec(i, B):
        if i == len(P):
            out.append(frozenset(B))
            return
        rec(i + 1, B)
        p = P[i]
        if all(q in B for q in below[p]):
            B.add(p)
            rec(i + 1, B)
            B.discard(p)
    rec(0, set())
    return out

def build(S, T, B):
    """Shuffle R_B: dict edge (s,t) -> list of input edges of the vertex above it."""
    R = {}
    def go(s, t):
        us, ut = sub(S, s) is not None, sub(T, t) is not None
        if not us and not ut:
            R[(s, t)] = []
            return
        if us and (not ut or (s, t) not in B):      # white copy u_s (x) t  (Lemma dicotomia)
            kids = [(s + (i,), t) for i in range(len(sub(S, s)))]
        else:                                       # black copy s (x) u_t
            kids = [(s, t + (j,)) for j in range(len(sub(T, t)))]
        R[(s, t)] = kids
        for k in kids:
            go(*k)
    go((), ())
    return R

def xy(S, T, a):
    """x(a) = (u_s, p(t)) and y(a) = (p(s), u_t), or None when undefined."""
    s, t = a
    x = (s, t[:-1]) if sub(S, s) is not None and t != () else None
    y = (s[:-1], t) if s != () and sub(T, t) is not None else None
    return x, y

def faces_of_tree(R, avoid=frozenset()):
    """All faces of the tree R (dict edge -> inputs) containing no edge of `avoid`
    (avoid: non-leaf edges).  Returns dict edge set -> number of vertices."""
    memo = {}
    def nontriv(e):  # nontrivial sub-structures rooted at e (e itself in the set)
        if e in memo:
            return memo[e]
        kids = R[e]
        if not kids:
            memo[e] = []
            return []
        opts = []
        for c in kids:
            o = [] if c in avoid else [(frozenset([c]), 0)]
            for X, k in nontriv(c):
                if c not in avoid:
                    o.append((X, k))
                o.append((X - {c}, k - 1))
            opts.append(o)
        res = [(frozenset([e]).union(*[x for x, _ in cb]), 1 + sum(k for _, k in cb))
               for cb in product(*opts)]
        memo[e] = res
        return res
    F = {}
    for e in R:
        if e in avoid:
            continue
        F[frozenset([e])] = 0
        for X, k in nontriv(e):
            F[X] = k
    return F

def fpoly(values):
    p = [0] * (max(values) + 1)
    for k in values:
        p[k] += 1
    return p

# ------------------------------------------------ the characterisation (C) + (F) ---

def leq2(a, b):
    return pre(a[0], b[0]) and pre(a[1], b[1])

def crossing(a, b):
    (s, t), (s2, t2) = a, b
    lt = lambda u, v: u != v and pre(u, v)
    return (lt(s, s2) and lt(t2, t)) or (lt(s2, s) and lt(t, t2))

def leaf_pairs(S, T):
    return [(l, m) for l in edges(S) if sub(S, l) is None for m in edges(T) if sub(T, m) is None]

def is_face(S, T, A, LP):
    mins = [a for a in A if all(leq2(a, b) for b in A)]
    if len(mins) != 1:
        return False
    r = mins[0]
    mx = [a for a in A if not any(a != b and leq2(a, b) for b in A)]
    if any(leq2(r, l) and not any(leq2(m, l) for m in mx) for l in LP):
        return False
    return not any(crossing(a, b) for a in A for b in A)

def faces_by_recursion(S, T):
    """Enumerate the sets A with (C)+(F) through the root decomposition (proof of teo:n12rec):
    A = {r} or {r} + disjoint union of rooted faces over a labelled rectangle partition M."""
    @lru_cache(None)
    def rooted(s, t):  # list of (frozenset, dim) rooted at (s,t), in (S_s, T_t)
        res = [(frozenset([(s, t)]), 0)]
        for M in partitions(s, t):
            if M == ((s, t),):
                continue
            for cb in product(*[rooted(*m) for m in M]):
                res.append((frozenset([(s, t)]).union(*[x for x, _ in cb]), 1 + sum(k for _, k in cb)))
        return res
    @lru_cache(None)
    def partitions(s, t):  # labelled rectangle partitions of L(s) x L(t), as sorted tuples
        out = {((s, t),)}
        us, ut = sub(S, s), sub(T, t)
        if us is not None:  # no element with S-coordinate s: product over children of s
            for cb in product(*[partitions(s + (i,), t) for i in range(len(us))]):
                out.add(tuple(sorted(sum(cb, ()))))
        if ut is not None:
            for cb in product(*[partitions(s, t + (j,)) for j in range(len(ut))]):
                out.add(tuple(sorted(sum(cb, ()))))
        return sorted(out)
    F = {}
    for s in edges(S):
        for t in edges(T):
            for A, k in rooted(s, t):
                assert A not in F
                F[A] = k
    return F

# ------------------------------------------------------------- the recursion (fast) ---

def G_Q_Pi(S, T):
    """(G, Q, Pi) for the pair (S, T) (root edges): G rooted f-polynomial."""
    return _gqp(canon(S), canon(T))

@lru_cache(None)
def _gqp(S, T):
    if S is None and T is None:
        return [1], [0], [1]
    if S is None:
        Q = pprod([_gqp(None, Tj)[2] for Tj in T])
    elif T is None:
        Q = pprod([_gqp(Si, None)[2] for Si in S])
    else:
        Q = padd(pprod([_gqp(Si, T)[2] for Si in S]),
                 pprod([_gqp(S, Tj)[2] for Tj in T]),
                 pneg(pprod([_gqp(Si, Tj)[2] for Si in S for Tj in T])))
    G = padd([1], pmul(Z, Q))
    Pi = padd([1], pmul(W, Q))
    return G, Q, Pi

def f_rec(S, T):
    return padd(*[G_Q_Pi(sub(S, s), sub(T, t))[0] for s in edges(S) for t in edges(T)])

# --------------------------------------------------------------------- brute force ---

def brute(S, T, check_char=True):
    Is = ideals(S, T)
    ES, ET = edges(S), edges(T)
    U = {}
    perR = []
    for B in Is:
        R = build(S, T, B)
        E = set(R)
        for s in ES:
            for t in ET:
                x, y = xy(S, T, (s, t))
                crit = (x is None or x in B) and (y is None or y not in B)
                assert ((s, t) in E) == crit, ("edge criterion", S, T, B, s, t)
        F = faces_of_tree(R)
        perR.append((B, R, F))
        for A, k in F.items():
            assert U.setdefault(A, k) == k
    LP = leaf_pairs(S, T)
    P, below = poset_P(S, T)
    up = {p: {q for q in P if p in below[q]} | {p} for p in P}
    down = {p: set(below[p]) | {p} for p in P}
    for A in U:   # interval property
        X = {xy(S, T, a)[0] for a in A} - {None}
        Y = {xy(S, T, a)[1] for a in A} - {None}
        I = set().union(*[down[x] for x in X]) if X else set()
        J = set(P) - (set().union(*[up[y] for y in Y]) if Y else set())
        cont = {B for B, R, F in perR if A in F}
        assert cont == {B for B in Is if I <= B <= J}, ("interval", S, T, A)
        if check_char:
            assert is_face(S, T, A, LP), ("not (C)+(F)", A)
    # (C)+(F) sets = union: enumerate independently by the root decomposition
    Frec = faces_by_recursion(S, T)
    assert Frec == U, ("characterisation", S, T)
    if check_char:
        assert all(is_face(S, T, A, LP) for A in Frec)
    fU = fpoly(U.values())
    # Moebius formula over J(P) and new faces
    mob = [0]
    new = [0]
    for B, R, F in perR:
        mx = [p for p in B if not any(q in B and p in below[q] for q in P)]
        # black corner of c=(v,w): inputs (out v, y), y in in(w)  = edges with x(e) = c
        corner_in = {c: [(c[0], c[1] + (j,)) for j in range(len(sub(T, c[1])))] for c in mx}
        for c in mx:
            assert all(e in R for e in corner_in[c])
            assert R[(c[0], c[1])] == corner_in[c]      # black copy out(v) (x) w above (out v, out w)
        for mask in range(1 << len(mx)):
            C = [mx[i] for i in range(len(mx)) if mask >> i & 1]
            D = frozenset(e for c in C for e in corner_in[c])
            Fi = faces_of_tree(R, D)
            # it is Omega[R_B] cap Omega[R_{B-C}]
            RB2 = set(build(S, T, B - set(C)))
            assert set(Fi) == {A for A in F if A <= RB2}
            sgn = (-1) ** len(C)
            mob = padd(mob, [sgn * c for c in fpoly(Fi.values())])
            assert peval(fpoly(Fi.values()), -1) == nleaves(S) * nleaves(T)
        newf = [k for A, k in F.items()
                if all(any(e in A for e in corner_in[c]) for c in mx)]
        new = padd(new, fpoly(newf))
    assert mob == fU and new == fU, ("Moebius", S, T)
    assert len([A for A in U if not any(A < A2 for A2 in U)]) == len(Is)  # maximal = shuffles
    return fU, len(Is)

# ----------------------------------------------------------------------- closed forms ---

def f_linear(m, n):
    """strict chains of [m] x [n] by length - 1"""
    return trim([sum(comb(m + 1, a + 1) * comb(n + 1, b + 1) * comb(k, a) * comb(a, k - b)
                     for a in range(m + 1) for b in range(n + 1) if 0 <= k - b <= a)
                 for k in range(m + n + 1)])

def G_linear(m, n):
    """G(L_m,L_n) = sum_k (1+z)^k (-1)^(m+n-k) k!/((k-m)!(k-n)!(m+n-k)!)"""
    r = [0]
    for k in range(max(m, n), m + n + 1):
        c = (-1) ** (m + n - k) * factorial(k) // (factorial(k - m) * factorial(k - n) * factorial(m + n - k))
        r = padd(r, [c * x for x in ppow(W, k)])
    return r

def Pn(n):  # Pi(eta, L_n) = 1 + w + ... + w^n
    return padd(*[ppow(W, j) for j in range(n + 1)])

def G_corolla_linear(k, n):
    """G(C_k,L_n) = 1 + z Q_n,  Q_n = P_n^k + P_{n-1} + z sum_{j<n} w^{n-1-j} P_j^k"""
    Q = padd(ppow(Pn(n), k), Pn(n - 1) if n >= 1 else [0],
             pmul(Z, padd([0], *[pmul(ppow(W, n - 1 - j), ppow(Pn(j), k)) for j in range(n)])))
    return padd([1], pmul(Z, Q))

def f_corolla_linear(k, n):
    return padd(*[G_corolla_linear(k, j) for j in range(n + 1)],
                *[[k * c for c in ppow(W, j)] for j in range(n + 1)])

def f_corolla_corolla(k, l):
    p = [2, 1]
    return padd([1], pmul(Z, padd(ppow(p, k), ppow(p, l), [-1])), [(k + l) * c for c in W], [k * l])

def f_corolla_star(k, ls):
    """f(C_k, C_b[C_{l_1},...,C_{l_b}])"""
    p, b = [2, 1], len(ls)
    one = lambda q: padd([1], pmul(Z, q))
    PiCC = lambda l: padd([1], pmul(W, padd(ppow(p, k), ppow(p, l), [-1])))   # Pi(C_k, C_l)
    Q = padd(ppow(padd([1], pmul(W, ppow(p, b))), k), pprod([PiCC(l) for l in ls]), pneg(ppow(p, b * k)))
    G_CS = one(Q)                                               # (root, root)
    G_CCl = [one(padd(ppow(p, k), ppow(p, l), [-1])) for l in ls]   # (root, inner edge j)
    G_eS = one(ppow(p, b))                                      # (leaf, root)
    G_eC = W                                                    # (leaf, inner edge), (root, leaf): 1+z
    nT_leaves = sum(ls)
    return padd(G_CS, *G_CCl, [k * c for c in G_eS], *[[k * c for c in G_eC] for _ in ls],
                [nT_leaves * c for c in W], [k * nT_leaves])

# --------------------------------------------------------------------------- main ---

def main():
    t0 = time.time()
    # 1-3. brute force on small pairs
    small = trees_upto(5)
    pairs = [(S, T) for S in small for T in small
             if len(verts(S)) * len(verts(T)) <= 6 and len(edges(S)) * len(edges(T)) <= 16]
    nb = 0
    for S, T in pairs:
        fU, sh = brute(S, T)
        assert fU == f_rec(S, T), ("recursion", S, T, fU, f_rec(S, T))
        assert fU[0] == len(edges(S)) * len(edges(T))
        nb += 1
    print(f"brute force (edge criterion, interval, (C)+(F), Moebius, recursion): {nb} pairs")
    # 4-5. recursion: Euler characteristic and symmetry on all pairs of small trees
    tr = trees_upto(8)
    for S in tr:
        for T in tr:
            f = f_rec(S, T)
            assert peval(f, -1) == nleaves(S) * nleaves(T)
            assert f == f_rec(T, S)
    print(f"Euler characteristic f(-1) = l_S l_T and symmetry: {len(tr)**2} pairs ({len(tr)} trees)")
    # 6. closed forms
    for m in range(6):
        for n in range(6):
            assert f_rec(L(m), L(n)) == f_linear(m, n)
            assert G_Q_Pi(L(m), L(n))[0] == G_linear(m, n)
    for k in range(1, 6):
        for n in range(6):
            assert f_rec(Cor(k), L(n)) == f_corolla_linear(k, n), (k, n)
        for l in range(1, 6):
            assert f_rec(Cor(k), Cor(l)) == f_corolla_corolla(k, l)
        for ls in [(1,), (2,), (1, 1), (1, 2), (2, 3), (1, 1, 1), (3, 1, 2), (2, 2, 2, 2)]:
            assert f_rec(Cor(k), St(ls)) == f_corolla_star(k, ls), (k, ls)
    print("closed forms (L_m,L_n), (C_k,L_n), (C_k,C_l), (C_k,St) checked")
    # tables
    print("\nf-vectors (dimension 0,1,2,...):")
    for name, S, T in [("L1,L1", L(1), L(1)), ("L2,L2", L(2), L(2)), ("L2,L3", L(2), L(3)),
                       ("C2,L1", Cor(2), L(1)), ("C2,L2", Cor(2), L(2)), ("C3,L2", Cor(3), L(2)),
                       ("C2,C2", Cor(2), Cor(2)), ("C3,C3", Cor(3), Cor(3)),
                       ("L2,C2[C1,C1]", L(2), (L(1), L(1))), ("St(1,1),St(1,1)", St((1, 1)), St((1, 1))),
                       ("C2[C2,C2],L2", St((2, 2)), L(2))]:
        f = f_rec(S, T)
        print(f"  {name:18s} sh={len(ideals(S, T)):4d}  f={f}  total={sum(f)}  chi={peval(f, -1)}")
    assert time.time() - t0 < 60
    print("all dendrex checks passed")

if __name__ == "__main__":
    main()
