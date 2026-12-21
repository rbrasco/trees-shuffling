"""Palindromic rank polynomials, part IV: brooms C_1^k[St_m] with k >= 3.

Companion of teo:escobas3 in latex/extensiones/extensiones_II_rangos.tex and lean/ShuffleSymmetry4.lean.
Self-contained (standard library only).  Exit status 1 if a check fails.

F_{S,T}(q) is computed with the q-recursion F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j)
(a tree is the tuple of its children), truncated modulo q^K when only low coefficients
are needed.  Notation of the draft (root at depth 1): nu_i(T) = #{v : |T_v| = i},
h_j(T) = [q^j] prod_v 1/(1-q^{|T_v|}), I_T = F_{C,T} (ideals of V(T)), D_j(T) = A_j(T) - h_j(T)
with A_j(T) = c_j(C_1^j[St_m], T) (the stable coefficient), m = w_T.

Checks:
  1. lema:tallo3 (stem formula): if Y = C_1^k[St_m], K = k+1 and 1 <= s <= K+1, then
     c_{K+s}(X,Y) = h_{K+s}(X) + sum_{i=1}^{s} (C(m,i)-1) N_{s-i}(X),
     N_r(X) = sum over maximal v of h_r(V(X) minus v)     (all X with <= 7 vertices,
     1 <= m <= 3, 0 <= k <= 3); and, for the exceptional trees T with hanging chains of
     length >= 3, N_0 = m, N_1 = m^2, N_2 = m(C(m+1,2)+m)  (<= 16 vertices, 3 <= k <= 6)
  2. lema:fondo (bottom parts): the depth-by-depth enumeration of the trees whose ideal
     series agrees with P_l = prod_{i<=l} 1/(1-q^i) modulo q^K, with the chain conditions,
     gives exactly B1, ..., B6 (K = 5, 6, 7) and nothing for K = 8; ideal counts of B1..B6
  3. the small regime (prop:pequeno): for 3 <= m <= 7, the relaxed search over the
     bottom parts T_{(d)} and the counts nu_4, nu_5, ... finds no tree with
     D_j = 0 (j <= k+1) and D_{k+1+s} = E_s(m) (s = 1, 2, 3) when k + 2 >= max(m, 5); the
     states with D_j = 0 for all j <= d die (so the search is exhaustive)
  4. sanity: every exceptional non-spider tree T with hanging chains >= 3 and at most 17
     vertices, against C_1^k[St_m] (3 <= k <= 7): F is not palindromic and its first
     asymmetric coefficient c_j has j <= k + 4 and j <= 9
"""
import sys
import time
from math import comb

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


def linear(t):
    return not t or (len(t) == 1 and linear(t[0]))


def chain(n):
    t = ()
    for _ in range(n - 1):
        t = (t,)
    return t


def stem(a, x):
    for _ in range(a):
        x = (x,)
    return x


def star(m):
    return tuple(() for _ in range(m))


def is_spider(t):
    return all(linear(c) for c in t)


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


def nu(t):
    c = {}

    def rec(x):
        s = 1 + sum(rec(y) for y in x)
        c[s] = c.get(s, 0) + 1
        return s
    rec(t)
    return c


# ------------------------------------------------------------ polynomials ---

def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, x in enumerate(b):
        r[i] += x
    return r


def pmul(a, b, K):
    r = [0] * min(len(a) + len(b) - 1, K)
    for i, x in enumerate(a):
        if i >= K:
            break
        if x:
            for j, y in enumerate(b):
                if i + j >= K:
                    break
                r[i + j] += x * y
    return r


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
            p = padd(p, ([0] * n + r)[:K])
        MEMO[key] = p
    return MEMO[key]


def coef(p, j):
    return p[j] if 0 <= j < len(p) else 0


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


def subtree_sizes(forest):
    out = []

    def rec(x):
        s = 1 + sum(rec(y) for y in x)
        out.append(s)
        return s
    for t in forest:
        rec(t)
    return out


def hook(T, K):
    return hook_from_sizes(subtree_sizes([T]), K)


def hser(nus, K):
    """prod_i (1-q^i)^{-nu_i}, nus[i] = nu_i (nus[0] unused)."""
    sizes = [i for i in range(1, len(nus)) for _ in range(nus[i])]
    return hook_from_sizes(sizes, K)


def Pl(l, K):
    return hook_from_sizes(list(range(1, l + 1)), K)


def ideals(t, K):
    """I_t = F_{C,t}: ideals of V(t) by size."""
    p = [1]
    for c in t:
        p = pmul(p, ideals(c, K), K)
    return ([1] + p)[:K]


# ---------------------------------------------- 1. the stem formula (tallo3) ---

def minus_leaf(t):
    """list of trees V(t) minus one maximal vertex (t has >= 2 vertices)."""
    res = []
    for i, c in enumerate(t):
        rest = t[:i] + t[i + 1:]
        if not c:
            res.append(rest)
        else:
            for c2 in minus_leaf(c):
                res.append(rest + (c2,))
    return res


def N_series(X, K):
    if not X:
        return [1] + [0] * (K - 1)          # V(X) minus its only vertex is empty
    tot = [0] * K
    for Y in minus_leaf(X):
        tot = padd(tot, hook(Y, K))
    return tot[:K]


def Ecorr(m, s):
    N = [m, m * m, m * (comb(m + 1, 2) + m)]
    return sum((comb(m, i) - 1) * N[s - i] for i in range(1, s + 1)) if s >= 1 else 0


def check_stem_formula():
    n = 0
    for X in gen_trees(7):
        for m in (1, 2, 3):
            for k in range(0, 4):
                Kst = k + 1
                Y = stem(k, star(m))
                top = 2 * Kst + 2
                c = F(X, Y, top)
                h = hook(X, top)
                Ns = N_series(X, top)
                for s in range(1, Kst + 2):
                    j = Kst + s
                    pred = h[j] + sum((comb(m, i) - 1) * Ns[s - i] for i in range(1, s + 1))
                    n += 1
                    if coef(c, j) != pred:
                        fail("stem formula X=%s m=%d k=%d s=%d" % (X, m, k, s))
        MEMO.clear()
    print("1. stem formula (lema:tallo3): %d coefficients" % n)


# ------------------------------------ exceptional trees with chains >= 3 -------

def msets(items, s, start=0):
    if s == 0:
        yield ()
        return
    for i in range(start, len(items)):
        t, st = items[i]
        if st <= s:
            for r in msets(items, s - st, i):
                yield (t,) + r


def candidates(nmax):
    """T = C_2[C_1[A_1], C_1[A_2]], every hanging chain of length >= 3, not a spider."""
    B = {}
    for n in range(1, nmax + 1):
        lst = []
        if n - 1 in B:
            lst += [(b,) for b in B[n - 1]]
        items = []
        for s in range(3, n):
            items.append((chain(s), s))
            for b in B.get(s, []):
                items.append((b, s))
        for ms in msets(items, n - 1):
            if len(ms) >= 2:
                lst.append(canon(ms))
        B[n] = sorted(set(lst))
    X = []
    for s in range(3, nmax):
        X.append((chain(s), s))
        for b in B.get(s - 1, []):
            X.append(((b,), s))
    out = []
    for i in range(len(X)):
        for j in range(i, len(X)):
            if X[i][1] + X[j][1] + 1 <= nmax:
                T = canon((X[i][0], X[j][0]))
                if not is_spider(T):
                    out.append(T)
    return out


def check_class_formula(nmax):
    n = 0
    for T in candidates(nmax):
        m = leaves(T)
        H = hook(T, 12)
        for k in range(3, 7):
            S = stem(k, star(m))
            b = F(T, S, k + 5)
            for s in range(0, 4):
                n += 1
                if coef(b, k + 1 + s) != H[k + 1 + s] + Ecorr(m, s):
                    fail("E_s formula T=%s k=%d s=%d" % (T, k, s))
        MEMO.clear()
    print("   E_s(m) for the exceptional trees with chains >= 3: %d coefficients" % n)


# ------------------------------------------------- 2. the bottom parts (fondo) ---

def frontier(t, depth, d):
    if depth == d:
        return 1
    return sum(frontier(c, depth + 1, d) for c in t)


def grow(t, depth, d, alloc):
    if depth == d:
        n = alloc.pop(0)
        return tuple(() for _ in range(n))
    return tuple(grow(c, depth + 1, d, alloc) for c in t)


def compositions(n, k):
    if k == 0:
        if n == 0:
            yield ()
        return
    for i in range(n + 1):
        for r in compositions(n - i, k - 1):
            yield (i,) + r


def complete_chains(t, d):
    """lengths of the hanging chains whose maximal vertex has depth < d (root depth 1)."""
    out = []

    def rec(x, depth, path):
        if depth < d and not x:
            L = 1
            for deg in reversed(path):
                if deg == 1:
                    L += 1
                else:
                    break
            out.append(L)
            return
        for c in x:
            rec(c, depth + 1, path + [len(x)])
    rec(t, 1, [])
    return out


def chain_rule(t, d, l, K):
    for L in complete_chains(t, d):
        if L < 3:
            return False
        if l < K - 1 and L != l:
            return False
        if l >= K - 1 and L < K - 1:
            return False
    return True


START = (((),), ((),))    # root, x1, x2, y1, y2 (depth 3)


def bottoms(l, K):
    """bottom parts B = T_{(K-1)} with I_T = P_l (mod q^K) and the chain rule."""
    P = Pl(l, K + 2)
    level = {START}
    for d in range(3, K - 1):
        new = set()
        for t in level:
            need = P[d + 1] - ideals(t, d + 2)[d + 1]
            if need < 0:
                continue
            for comp in compositions(need, frontier(t, 1, d)):
                nt = canon(grow(t, 1, d, list(comp)))
                if chain_rule(nt, d + 1, l, K):
                    new.add(nt)
        level = new
    return level


B_EXPECTED = {
    # (K, l) : bottom parts, with (need_K, need_{K+1}) = P_l - I_B at K, K+1
    (5, 3): {canon((chain(3), chain(3))): (2, 5)},
    (5, 4): {canon((chain(3), (((), ()),))): (1, 5)},
    (6, 3): {canon((chain(3), stem(2, ((), ())))): (2, 4), canon((chain(4), chain(4))): (3, 5)},
    (7, 3): {canon((chain(3), stem(2, (chain(2), chain(2))))): (0, 2),
             canon((chain(5), stem(3, ((), ())))): (1, 4)},
}


def check_bottoms():
    found = 0
    for K in (5, 6, 7, 8):
        for l in range(3, K):
            got = bottoms(l, K)
            exp = B_EXPECTED.get((K, l), {})
            if set(got) != set(exp):
                fail("bottom parts K=%d l=%d: %s" % (K, l, sorted(got)))
            for B, (n0, n1) in exp.items():
                P = Pl(l, K + 2)
                I = ideals(B, K + 2)
                if (P[K] - I[K], P[K + 1] - I[K + 1]) != (n0, n1):
                    fail("need values K=%d l=%d %s" % (K, l, B))
            found += len(got)
    print("2. bottom parts (lema:fondo): %d (B1..B6), none for K = 8" % found)


# ------------------------------------------- 3. the small regime: the search ---

def leafcount(t, d):
    def rec(x, depth):
        if depth == d or not x:
            return 1
        return sum(rec(c, depth + 1) for c in x)
    return rec(t, 1)


def nu_ok(nus, chs, m):
    for i in range(5, min(len(nus), 7)):
        if nus[i] > nus[i - 1]:
            return False
    for i in range(4, len(nus)):
        if nus[i] < sum(1 for L in chs if L >= i):
            return False
        if i <= 6 and nus[i] > m - sum(1 for L in chs if L < i):
            return False
    return True


def search(m, kapmin, smax=3, dmax=20):
    """States (t, nus, kappa): t = T_{(d)}, nus = [_, nu_1, ..., nu_d], kappa = k+2 or None.
    Returns (survivors, depth at which the states with D = 0 die)."""
    states = [(START, [0, m, m, m], None)]
    d = 3
    surv = []
    died = None
    while states and d < dmax:
        K = d + 3
        S = stem(K + 2, star(m))
        new = []
        for t, nus, kap in states:
            f = frontier(t, 1, d)
            R = hser(nus, K)[d + 1] - coef(F(S, t, K), d + 1)
            if kap is None:
                targets = [(0, None)] + ([(m * (m - 1), d + 1)] if d + 1 >= kapmin else [])
            else:
                targets = [(Ecorr(m, d + 2 - kap), kap)]
            for target, nk in targets:
                for nv in range(m + 1):
                    num = R + target + nv
                    if num % m or num < 0:
                        continue
                    for comp in compositions(num // m, f):
                        nt = canon(grow(t, 1, d, list(comp)))
                        if leafcount(nt, d + 1) > m:
                            continue
                        chs = complete_chains(nt, d + 1)
                        if any(L < 3 for L in chs) or not nu_ok(nus + [nv], chs, m):
                            continue
                        st = (nt, nus + [nv], nk)
                        if nk is not None and d + 2 - nk >= smax:
                            surv.append(st)
                        else:
                            new.append(st)
        MEMO.clear()
        seen, states = set(), []
        for s in new:
            key = (s[0], tuple(s[1]), s[2])
            if key not in seen:
                seen.add(key)
                states.append(s)
        d += 1
        if died is None and not any(s[2] is None for s in states):
            died = d
    if states:
        fail("search for m=%d did not terminate" % m)
    return surv, died


def check_small_regime():
    for m in range(3, 8):
        surv, died = search(m, max(m, 5))
        if surv:
            fail("small regime m=%d: %d survivors" % (m, len(surv)))
        if died is None:
            fail("small regime m=%d: states with D=0 do not die" % m)
        print("3. small regime m=%d: no survivor; D = 0 impossible beyond depth %d" % (m, died - 1))


# ---------------------------------------------------------------- 4. sanity ---

def check_sanity(nmax):
    n = 0
    worst = 0
    for T in candidates(nmax):
        m = leaves(T)
        for k in range(3, 8):
            S = stem(k, star(m))
            d = firstdiff(S, T, k + 6)
            n += 1
            if d is None or d[0] > k + 4 or d[0] > 9:
                fail("sanity T=%s k=%d: %s" % (T, k, d))
            else:
                worst = max(worst, d[0] - k)
        MEMO.clear()
    print("4. %d pairs (exceptional trees <= %d vertices, 3 <= k <= 7): not palindromic, "
          "first asymmetric c_j with j <= k + %d" % (n, nmax, worst))


if __name__ == "__main__":
    t0 = time.time()
    check_stem_formula()
    check_class_formula(16)
    check_bottoms()
    check_small_regime()
    check_sanity(17)
    print("(%.1fs)" % (time.time() - t0))
    print("ALL OK" if OK else "SOME CHECK FAILED")
    sys.exit(0 if OK else 1)
