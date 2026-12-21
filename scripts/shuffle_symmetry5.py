"""Palindromic rank polynomials, part V: long stems and spiders with a stem.

Usage: python3 scripts/shuffle_symmetry5.py [--nx N]

Companion of wip/round14/simetria/simetria.tex (and lean/ShuffleSymmetry5.lean).
Self-contained (standard library only), exact integer arithmetic.  Exit status 1 if a
check fails; prints "all symmetry5 checks passed" otherwise.

F_{S,T}(q) is computed with the q-recursion F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j)
(a tree is the tuple of its children), truncated modulo q^K.  Notation of the draft (root at
depth 1): nu_i(T) = #{v : |T_v| = i}, delta_j(T) = #{v at depth j}, H_T = prod_v 1/(1-q^{|T_v|}),
h_j = [q^j] H_T, U = prod_{i>=1} 1/(1-q^i), P_l = prod_{i<=l} 1/(1-q^i), N(X) = sum over maximal
v of H_{X - v}, I~_F = I_F - 1/(1-q) for a forest F (I_F = series of the ideals of F),
X^- = the forest above the root of X, C_1^k[X] = `stem(k, X)`.

Checks (default run, well under 3 minutes):
  1. lema:desc (stem decomposition, exact identity):
       F_{X, C_1^{K-1}[Y]} = sum over up-sets U of V(X) of q^{K|U|} B_U(q) G_{X-U}(q),
     B_U = monotone maps U -> J(Y) \\ {empty}, G_Q = F_{Q, L_K};  and its two corollaries
     cor:desc(i) (s <= K+1, any top) and cor:desc(ii) (s <= 2K+2, |U| <= 2)
  2. prop:casoC: S = C_1^k[C_r[L_a1..L_ar]] (a_i >= k+2), T = C_1^k[C_{r-1}[L_{k+1}^{r-2},
     C_1^j[C_2[L_{k+1},L_{k+1}]]]]: first difference Delta_{k+3} = N - r^2 + r[j=0] < 0
  3. prop:Blejos: X with every maximal hanging chain of exactly c >= 2 vertices,
     k >= c+1, T in the class B(c,w): Delta_{c+2} = w delta_{c+2}(T) - nu_{c+2}(T) > 0
  4. case k = c (lema:Bc1, lema:Bc2, lema:Bforma, prop:Bcerca, prop:Tcr): the formulas for Delta_{c+2},
     Delta_{c+3} on all trees of B(c,r) up to a size bound; the closed form of Delta mod
     q^{2c+2} on the structured trees; the family F2; the family T_{c,r}
     (Delta_{2c+2} = 0, Delta_{2c+3} = 3 C(r,3) - r[c=2] + [c=2, r=3])
  5. teo:largos (long stems, any top X): for every X with n_X <= NX vertices (default 14,
     about 30 s; argument --nx N for another bound) whose root has >= 2 children, and every Z != X with the same
     n, r and hook multiset, the order o(X,Z) of I~_Z N(X) - I~_X N(Z) is finite and
     <= n_X + 1; and, for n_X <= 10, the first difference of (C_1^k[X], C_1^k[Z]),
     k in {n-1, n}, is at c_{k+1+o} with value [q^o](I~_Z N(X) - I~_X N(Z))
  6. sanity: teo:aranastallo2 for all S with at most one branching vertex and n_S <= 8,
     against all T with n_T <= 8 (exact polynomials)
"""
import sys
import time
from math import comb
from collections import defaultdict

sys.setrecursionlimit(10000)
OK = True


def fail(msg):
    global OK
    OK = False
    print("FAIL:", msg)


# ------------------------------------------------------------------ trees ---

def canon(t):
    return tuple(sorted(canon(c) for c in t))


SIZE = {}


def size(t):
    if t not in SIZE:
        SIZE[t] = 1 + sum(size(c) for c in t)
    return SIZE[t]


def leaves(t):
    return 1 if not t else sum(leaves(c) for c in t)


def chain(n):
    t = ()
    for _ in range(n - 1):
        t = (t,)
    return t


def stem(a, x):
    for _ in range(a):
        x = (x,)
    return x


def gen_trees(nmax):
    trees = {1: [()]}
    forests = {0: {()}}
    for m in range(1, nmax):
        fs = set()
        for k in range(1, m + 1):
            for t in trees[k]:
                for f in forests[m - k]:
                    fs.add(tuple(sorted(f + (t,))))
        forests[m] = fs
        trees[m + 1] = sorted(fs)
    return [t for n in range(1, nmax + 1) for t in trees[n]]


def hooks(t):
    out = []

    def rec(x):
        s = 1 + sum(rec(y) for y in x)
        out.append(s)
        return s
    rec(t)
    return out


def nu(t, i):
    return sum(1 for h in hooks(t) if h == i)


def depth_count(t, j):
    lev = [t]
    for _ in range(j - 1):
        lev = [c for x in lev for c in x]
    return len(lev)


def branching(t):
    return (1 if len(t) >= 2 else 0) + sum(branching(c) for c in t)


# ------------------------------------------------------------ polynomials ---

def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, x in enumerate(b):
        r[i] += x
    return r


def psub(a, b):
    return padd(a, [-x for x in b])


def pmul(a, b, K):
    r = [0] * max(0, min(len(a) + len(b) - 1, K))
    for i, x in enumerate(a):
        if i >= K:
            break
        if x:
            for j, y in enumerate(b):
                if i + j >= K:
                    break
                r[i + j] += x * y
    return r


def ppow(a, e, K):
    r = [1]
    for _ in range(e):
        r = pmul(r, a, K)
    return r


def shift(a, n, K):
    return ([0] * n + list(a))[:K]


def coef(p, j):
    return p[j] if 0 <= j < len(p) else 0


def fit(p, K):
    return (list(p) + [0] * K)[:K]


MEMO = {}


def F(S, T, K):
    """F_{S,T} modulo q^K (coefficient list)."""
    key = (S, T, K)
    if key not in MEMO:
        p = [1]
        for s in S:
            p = pmul(p, F(s, T, K), K)
        n = size(S)
        if n < K:
            r = [1]
            for t in T:
                r = pmul(r, F(S, t, K), K)
            p = padd(p, shift(r, n, K))
        MEMO[key] = p
    return MEMO[key]


def FF(Ss, Ts, K):
    """F for forests: prod over components."""
    p = [1]
    for s in Ss:
        for t in Ts:
            p = pmul(p, F(s, t, K), K)
    return p


def firstdiff(S, T, K):
    a, b = F(S, T, K), F(T, S, K)
    for i in range(K):
        if coef(a, i) != coef(b, i):
            return i, coef(a, i) - coef(b, i)
    return None


def hook_from_sizes(sizes, K):
    p = [1] + [0] * (K - 1)
    for h in sizes:
        for i in range(h, K):
            p[i] += p[i - h]
    return p


def H(t, K):
    return hook_from_sizes(hooks(t), K) if t is not None else fit([1], K)


def Hforest(ts, K):
    return hook_from_sizes([h for t in ts for h in hooks(t)], K)


def Pl(l, K):
    return hook_from_sizes(list(range(1, l + 1)), K)


def Useries(K):
    return Pl(K, K)


def ideals_tree(t, K):
    r = [1]
    for c in t:
        r = pmul(r, ideals_tree(c, K), K)
    return fit(padd([1], shift(r, 1, K)), K)


def ideals_forest(ts, K):
    p = [1]
    for t in ts:
        p = pmul(p, ideals_tree(t, K), K)
    return fit(p, K)


def Itilde(ts, K):
    """I~_F = I_F - 1/(1-q)."""
    return [x - 1 for x in ideals_forest(ts, K)]


def minus_leaf(t):
    """trees V(t) minus one maximal vertex (one entry per maximal vertex); t has >= 2 vertices."""
    res = []
    for i, c in enumerate(t):
        rest = t[:i] + t[i + 1:]
        if not c:
            res.append(rest)
        else:
            for c2 in minus_leaf(c):
                res.append(rest + (c2,))
    return res


def Nser(t, K):
    tot = [0] * K
    for t2 in minus_leaf(t):
        tot = padd(tot, H(t2, K))
    return fit(tot, K)


def inv_pow_1mq(r, K):
    """(1-q)^{-r}"""
    return [comb(r + i - 1, i) for i in range(K)]


# ------------------------------------------------ 1. the stem decomposition ---

def upsets(t):
    """pairs (U, D): U the list of components (subtrees) of an up-set of V(t), D = t - U
    (a tree containing the root, or None if U = V(t))."""
    out = [((t,), None)]
    opts = [upsets(c) for c in t]

    def rec(i, Us, Ds):
        if i == len(t):
            out.append((Us, canon(tuple(Ds))))
            return
        for (u, d) in opts[i]:
            rec(i + 1, Us + u, Ds + ([d] if d is not None else []))
    rec(0, (), [])
    return out


def Bseries(Ucomps, Yplus, K):
    """monotone maps U -> J(Y^+) minus {empty}, weight = sum of sizes."""
    p = [1]
    for u in Ucomps:
        tot = FF([u], Yplus, K)
        empty_root = [1]
        for c in u:
            empty_root = pmul(empty_root, FF([c], Yplus, K), K)
        p = pmul(p, psub(tot, empty_root), K)
    return fit(p, K)


def check_stem_decomposition():
    n = 0
    tops = [f for f in gen_trees(5)]          # Y^+ = forest of the children of a tree with <= 5 vertices
    for X in gen_trees(6):
        ups = upsets(X)
        for Yt in tops:
            Yplus = list(Yt)
            if not Yplus:
                continue
            for K in (1, 2, 3):
                Y = stem(K - 1, Yt)
                top = size(X) * size(Y) + 1
                tot = [0] * top
                for (Us, D) in ups:
                    u = sum(size(x) for x in Us)
                    G = F(D, chain(K), top) if D is not None else [1]
                    tot = padd(tot, shift(pmul(Bseries(Us, Yplus, top), G, top), K * u, top))
                n += 1
                if fit(tot, top) != fit(F(X, Y, top), top):
                    fail("stem decomposition X=%s Y=%s" % (X, Y))
    MEMO.clear()
    # first and second order corollaries
    m1 = m2 = 0
    for X in gen_trees(7):
        if not X:
            continue
        for Yt in gen_trees(6):
            if not Yt:
                continue
            for K in (1, 2, 3):
                Y = stem(K - 1, Yt)
                top = 3 * K + 3
                c = F(X, Y, top)
                h = H(X, top)
                It = Itilde(list(Yt), top)
                Ns = Nser(X, top)
                for s in range(1, K + 2):              # cor:desc(i)
                    pred = h[K + s] + sum(It[i] * Ns[s - i] for i in range(1, s + 1))
                    m1 += 1
                    if coef(c, K + s) != pred:
                        fail("cor:desc(i) X=%s Y=%s s=%d" % (X, Y, s))
                # cor:desc(ii): sum over |U| <= 2 with G^{<=K}
                pred = list(h)
                for (Us, D) in upsets(X):
                    u = sum(size(x) for x in Us)
                    if u == 0 or u > 2:
                        continue
                    G = F(D, chain(K), top) if D is not None else [1]
                    Bm = psub(Bseries(Us, list(Yt), top),
                              shift(Hforest(list(Us), top), u, top))
                    pred = padd(pred, shift(pmul(Bm, G, top), K * u, top))
                for j in range(K + 1, min(3 * K + 3, top)):
                    m2 += 1
                    if coef(c, j) != coef(pred, j):
                        fail("cor:desc(ii) X=%s Y=%s j=%d" % (X, Y, j))
        MEMO.clear()
    print("1. stem decomposition: %d exact identities; first order %d coefficients, "
          "second order %d coefficients" % (n, m1, m2))


# ------------------------------------------------------------ 2. case (C) (the paper's case (b)) ---

def spider(lens):
    return canon(tuple(chain(a) for a in lens))


def check_caseC():
    n = 0
    for k in range(1, 5):
        K = k + 1
        for r in range(3, 6):
            lens_opts = [tuple(sorted(x)) for x in
                         __import__("itertools").combinations_with_replacement(range(K + 1, K + 4), r)]
            for a in lens_opts:
                S = stem(k, spider(a))
                N = sum(1 for x in a if x >= K + 2)
                for j in range(0, 3):
                    Y = stem(j, (chain(K), chain(K)))
                    T = stem(k, canon(tuple([chain(K)] * (r - 2) + [Y])))
                    d = firstdiff(S, T, K + 3)
                    n += 1
                    if d != (K + 2, N - r * r + r * (j == 0)):
                        fail("case C k=%d r=%d a=%s j=%d: %s" % (k, r, a, j, d))
            MEMO.clear()
    print("2. case (C) (paper's case (b)): %d pairs, first difference Delta_{k+3} = N - r^2 + r[j=0] < 0" % n)


# --------------------------------------------- the class B(c, r) of trees ---

def forests_from(G, s, mincount, maxcount=None):
    allt = sorted(t for n in range(1, s + 1) for t in G.get(n, []))
    out = []

    def rec(start, rem, cur):
        if rem == 0:
            if len(cur) >= mincount and (maxcount is None or len(cur) <= maxcount):
                out.append(tuple(sorted(cur)))
            return
        for i in range(start, len(allt)):
            t = allt[i]
            st = size(t)
            if st <= rem:
                rec(i, rem - st, cur + [t])
    rec(0, s, [])
    return out


def gen_hanging(L, nmax):
    """G[n]: trees with n vertices hanging below a branching vertex, all of whose maximal
    hanging chains have >= L vertices."""
    G = {}
    for n in range(1, nmax + 1):
        res = set()
        if n >= L:
            res.add(chain(n))
        for j in range(0, n):
            for f in forests_from(G, n - j - 1, 2):
                res.add(stem(j, f))
        G[n] = sorted(res)
    return G


def classB(c, r, nmax):
    """T = C_1^{c-1}[C_2[T1,T2]] with r maximal vertices, all hanging chains >= c+1."""
    G = gen_hanging(c + 1, nmax)
    out = []
    for n in range(c + 2, nmax + 1):
        for f in forests_from(G, n - c, 2, 2):
            T = stem(c - 1, f)
            if leaves(T) == r:
                out.append(T)
    return out


def iota(ts, i, K=12):
    return coef(ideals_forest(ts, K), i)


def check_caseB_far():
    n = 0
    c2tops = [spider([2, 2, 2]), canon((chain(2), (chain(2), chain(2)))),
              spider([2, 2, 2, 2]), canon((chain(2), chain(2), (chain(2), chain(2))))]
    c3tops = [spider([3, 3, 3]), canon((chain(3), (chain(3), chain(3))))]
    for c, tops, nmax in ((2, c2tops, 16), (3, c3tops, 19)):
        for X in tops:
            w = leaves(X)
            for T in classB(c, w, nmax):
                pred = w * depth_count(T, c + 2) - nu(T, c + 2)
                for k in (c + 1, c + 2):
                    S = stem(k, X)
                    d = firstdiff(S, T, c + 3)
                    n += 1
                    if d is None or d[0] > c + 2 or coef(F(S, T, c + 3), c + 2) - coef(F(T, S, c + 3), c + 2) != pred or pred <= 0:
                        fail("case B far c=%d X=%s T=%s k=%d: %s pred %d" % (c, X, T, k, d, pred))
            MEMO.clear()
    print("3. case (B) (paper's case (e)), k >= c+1: %d pairs, Delta_{c+2} = w delta_{c+2} - nu_{c+2} > 0" % n)


# ---------------------------------------------------------- 4. case k = c ---

def x_children(T, c):
    """the two vertices x_1, x_2 at depth c+1 (as subtrees)"""
    t = T
    for _ in range(c - 1):
        t = t[0]
    return list(t)


def check_caseB_equal():
    n1 = n2 = 0
    for c, r, nmax in ((2, 3, 16), (2, 4, 17), (3, 3, 19)):
        S = stem(c, spider([c] * r))
        for T in classB(c, r, nmax):
            dl, nl = depth_count(T, c + 2), nu(T, c + 2)
            a = F(S, T, c + 4)
            b = F(T, S, c + 4)
            D2 = coef(a, c + 2) - coef(b, c + 2)
            n1 += 1
            if any(coef(a, j) != coef(b, j) for j in range(c + 2)):
                fail("k=c: low coefficients differ T=%s" % (T,))
            if D2 != r * dl - nl - r * (r - 1):
                fail("lema:Bc1 T=%s" % (T,))
            if D2 == 0:
                xs = x_children(T, c)
                i3 = iota(xs, 3)
                D3 = coef(a, c + 3) - coef(b, c + 3)
                n2 += 1
                if D3 != r * i3 - nu(T, c + 3) - r * (c == 2) - r * comb(r + 1, 2):
                    fail("lema:Bc2 T=%s" % (T,))
                if (dl, nl) == (r - 1, 0) and D3 >= 0:
                    fail("lema:Bc2 sign T=%s" % (T,))
                if (dl, nl) not in ((r - 1, 0), (r, r)):
                    fail("lema:Bc1 solutions T=%s" % (T,))
        MEMO.clear()
    print("4a. k = c: %d trees of B(c,r) (c,r = 2,3 / 2,4 / 3,3): Delta_{c+2} formula; "
          "%d with Delta_{c+2} = 0: Delta_{c+3} formula" % (n1, n2))
    # closed form mod q^{2c+2} on structured trees
    import itertools
    n3 = 0
    for c in range(2, 6):
        for r in range(3, 6):
            S = stem(c, spider([c] * r))
            K = 2 * c + 2
            Us = Useries(K)
            Ur = ppow(Us, r, K)
            for d1 in range(1, r // 2 + 1):
                d2 = r - d1
                lens = range(c + 2, c + 2 + 3) if c >= 3 else (4, 5)
                for L1 in itertools.combinations_with_replacement(lens, d1):
                    for L2 in itertools.combinations_with_replacement(lens, d2):
                        if (c, r) in ((5, 5), (4, 5)) and len(set(L1 + L2)) > 2:
                            continue
                        A1 = chain(1 + L1[0]) if d1 == 1 else canon(tuple(chain(e) for e in L1))
                        A2 = canon(tuple(chain(e) for e in L2))
                        if d1 == 1:
                            chains = [1 + L1[0]] + list(L2)
                        else:
                            chains = list(L1) + list(L2)
                        if min(chains) < c + 2:
                            continue
                        T = stem(c - 1, canon((A1, A2)))
                        # predicted Delta mod q^{2c+2}
                        Nj = lambda j: sum(1 for e in chains if e >= j)
                        lin = [0] * K
                        for j in range(c + 1, K):
                            lin[j] = r - Nj(j)
                        Gs = [0] * K
                        if d1 >= 2:
                            Ii = pmul(padd([1], shift(inv_pow_1mq(d1, K), 1, K)),
                                      padd([1], shift(inv_pow_1mq(d2, K), 1, K)), K)
                            Ii = psub(Ii, [1] * K)            # minus 1/(1-q)
                            Gs = psub(fit(Ii[1:], K), inv_pow_1mq(r, K))
                        pred2 = padd(pmul(Ur, lin, K), [r * x for x in shift(pmul(Ur, Gs, K), c + 1, K)])
                        pred2[2 * c + 1] -= r
                        got = psub(F(S, T, K), F(T, S, K))
                        n3 += 1
                        if fit(got, K) != fit(pred2, K):
                            fail("lema:Bforma c=%d r=%d T=%s" % (c, r, T))
            MEMO.clear()
    print("4b. closed form of Delta mod q^{2c+2} (lema:Bforma): %d structured trees, 2 <= c <= 5" % n3)
    # the arithmetic of lema:Bforma (expansion of G) and prop:Tcr (A, B as polynomials in r)
    for d1 in range(2, 7):
        for d2 in range(2, 7):
            K = 6
            Ii = pmul(padd([1], shift(inv_pow_1mq(d1, K), 1, K)),
                      padd([1], shift(inv_pow_1mq(d2, K), 1, K)), K)
            Gs = psub(fit(psub(Ii, [1] * K)[1:], K), inv_pow_1mq(d1 + d2, K))
            if Gs[:3] != [0, 0, -(d1 - 1) * (d2 - 1)] or ((d1, d2) == (2, 2) and Gs[3] != -3):
                fail("expansion of G, d = (%d, %d): %s" % (d1, d2, Gs[:4]))
    for r in range(3, 12):
        A2 = comb(r, 2) - r * r + r
        A3 = 2 * comb(r, 2) + 2 * r - r * comb(r + 1, 2) - r * r
        B2 = 3 * comb(r, 2) + r - r * r
        B3 = comb(r, 2) * (7 * r + 2) - 2 * r ** 3 + r * r + r
        if A2 + B2 != 0 or r * A2 + A3 + B3 != 3 * comb(r, 3):
            fail("prop:Tcr polynomial identity, r = %d" % r)
    # F2 and T_{c,r}
    for c in range(3, 7):
        S = stem(c, spider([c] * 4))
        T = stem(c - 1, canon((spider([c + 2] * 2), spider([c + 2] * 2))))
        d = firstdiff(S, T, c + 5)
        if d != (c + 4, -8 - 4 * (c == 3)):
            fail("F2 c=%d: %s" % (c, d))
        MEMO.clear()
    n4 = 0
    for c in range(2, 7):
        for r in range(3, 8):
            if c * r > 30:
                continue
            S = stem(c, spider([c] * r))
            T = stem(c - 1, canon((chain(2 * c), spider([2 * c] * (r - 1)))))
            d = firstdiff(S, T, 2 * c + 4)
            exp = 3 * comb(r, 3) - r * (c == 2) + (1 if (c, r) == (2, 3) else 0)
            n4 += 1
            if d != (2 * c + 3, exp) or exp <= 0:
                fail("T_{c,r} c=%d r=%d: %s expected %s" % (c, r, d, exp))
            MEMO.clear()
    print("4c. family F2 (3 <= c <= 6): Delta_{c+4} = -8 - 4[c=3]; family T_{c,r} (%d pairs): "
          "Delta_{2c+3} = 3C(r,3) - r[c=2] + [c=2,r=3] > 0" % n4)


# --------------------------------------------- 5. long stems, any top X ---

def check_long_stems(NX):
    L = 3 * NX
    groups = defaultdict(list)
    for X in gen_trees(NX):
        if len(X) < 2:
            continue
        groups[(size(X), len(X), tuple(sorted(hooks(X))))].append(X)
    pairs = 0
    worst = 0
    tops = sum(len(v) for v in groups.values())
    tops2 = sum(1 for v in groups.values() for X in v if 2 in hooks(X))
    data = {}
    for key, Xs in groups.items():
        if len(Xs) < 2:
            continue
        for X in Xs:
            data[X] = (Itilde(list(X), L), Nser(X, L))
        for X in Xs:
            for Z in Xs:
                if X == Z:
                    continue
                a = pmul(data[Z][0], data[X][1], L)
                b = pmul(data[X][0], data[Z][1], L)
                o = next((i for i in range(L) if coef(a, i) != coef(b, i)), None)
                pairs += 1
                if o is None or o > size(X) + 1:
                    fail("teo:largos X=%s Z=%s order %s" % (X, Z, o))
                    continue
                worst = max(worst, o)
                if size(X) <= 10:
                    n = size(X)
                    for k in (n - 1, n):
                        K = k + 1
                        d = firstdiff(stem(k, X), stem(k, Z), K + o + 1)
                        if d != (K + o, coef(a, o) - coef(b, o)):
                            fail("teo:largos first difference X=%s Z=%s k=%d: %s" % (X, Z, k, d))
                    MEMO.clear()
    print("5. long stems: %d tops X with 2 <= r_X, n_X <= %d (%d of them with nu_2(X) >= 1); %d ordered "
          "pairs (X,Z) with the same n, r, hooks; max order o(X,Z) = %d" % (tops, NX, tops2, pairs, worst))


# -------------------------------------------------------------- 6. sanity ---

def check_sanity(nmax):
    trees = [t for t in gen_trees(nmax)]
    few = [S for S in trees if branching(S) <= 1 and branching(S) == 1]
    lin = lambda t: branching(t) == 0
    n = 0
    for S in few:
        for T in trees:
            K = size(S) * size(T) + 1
            sym = F(S, T, K) == F(T, S, K)
            n += 1
            if sym != (S == T or (lin(S) and lin(T))):
                fail("sanity S=%s T=%s" % (S, T))
        MEMO.clear()
    print("6. sanity: %d pairs (S with one branching vertex, n_S, n_T <= %d): palindromic iff S = T" % (n, nmax))


if __name__ == "__main__":
    t0 = time.time()
    NX = int(sys.argv[sys.argv.index("--nx") + 1]) if "--nx" in sys.argv else 14
    check_stem_decomposition()
    check_caseC()
    check_caseB_far()
    check_caseB_equal()
    check_long_stems(NX)
    check_sanity(8)
    print("(%.1fs)" % (time.time() - t0))
    if OK:
        print("all symmetry5 checks passed")
    else:
        print("SOME CHECK FAILED")
    sys.exit(0 if OK else 1)
