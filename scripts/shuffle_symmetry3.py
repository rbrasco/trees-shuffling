"""Palindromic rank polynomials, part III: second order, stemmed spiders, brooms.

F_{S,T}(q) = sum over ideals I of P = V(S)^op x V(T) of q^{|I|}, computed by the
q-recursion F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j) (a tree is the
tuple of its children; () is a vertex without children), here truncated modulo
q^K when only low coefficients are needed.  F_{S,T} is palindromic iff
F_{S,T} = F_{T,S}.  Companion of teo:segunda in latex/extensiones/extensiones_II_rangos.tex and
lean/ShuffleSymmetry3.lean.

Notation (root at depth 1): nu_i(S) = #{v : |S_v| = i}, delta_j(T) = #{u at
depth j}, w = w_S, a_S = nu_2(S), h_j(X) = [q^j] prod_v 1/(1 - q^{|X_v|}),
M_c(Y) = F_{L_c, Y} (multichains of c ideals of V(Y)).

Checks (exit status 1 if one fails), all with exact integer arithmetic:
  1. second stem coefficient (teo:tallo2): if Y_{(K)} = L_K then
     c_{K+2}(X,Y) = h_{K+2}(X) + (rho-1)(w(w-1)+a_X) + w(C(rho,2)+g-1),
     rho = delta_{K+1}(Y), g = delta_{K+2}(Y)                     (<= 7 vertices)
  2. second difference (teo:segunda): if the truncations of level m-1 agree,
     c_{m+1}(S,T) - c_{m+1}(T,S) = Phi_m(S,T) - Phi_m(T,S)         (<= 7 vertices)
  3. lemma E: with T_k = C_1^k[C_2[L_k,L_k]] and S_inf = C_1^{k-1}[C_2[L_inf,L_inf]],
     M_inf(T_k) - M_k(S_inf) = q^{2k+1} (mod q^{2k+2}) for 1 <= k <= 12 and
     = q^{2k+1}(1+2q+4q^2+8q^3) (mod q^{2k+5}) for 4 <= k <= 12; also the
     partition identities (a)-(f) used in its proof
  4. family B: S = C_1^{k-1}[C_2[L_a,L_b]], T = C_1^{k'-1}[C_2[L_k,L_k]],
     k' > k >= 2, a, b >= k+1: the first asymmetric coefficient and its value are
     the ones predicted in prop:famB (2 <= k <= 9; k = 2 and (k, a) = (3, 6),
     b > 6, are the cases proved in Lean)
  5. stemmed spiders (at most one vertex with two or more children): all pairs
     with <= 14 vertices, evaluated at a point modulo 2^61-1; equal values only
     for pairs of linear trees (S = T excluded)
  6. brooms against the exceptional trees: the formulas for c_3 and c_4 of
     prop:escobas2 (exceptional trees with <= 14 vertices, 1 <= k <= 6), and
     non-palindromicity for every exceptional non-spider T with <= 16 vertices
     and every k >= 1 (for each T, k grows until the first asymmetric coefficient
     c_j has j <= k+1; by locality it is then the same for all larger k)
"""
import sys
import time
from math import comb

OK = True


def fail(msg):
    global OK
    OK = False
    print("FAIL:", msg)


# ------------------------------------------------------------------ trees ---

def canon(t):
    return tuple(sorted(canon(c) for c in t))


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
    return trees


def all_trees(nmax):
    tr = gen_trees(nmax)
    return [t for n in range(1, nmax + 1) for t in tr[n]]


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


def spider(*legs):
    return canon(tuple(chain(l) for l in legs))


def is_spider(t):
    return all(linear(c) for c in t)


def depth_counts(t):
    out, lvl = [], [t]
    while lvl:
        out.append(len(lvl))
        lvl = [c for x in lvl for c in x]
    return out


def delta(t, j):
    d = depth_counts(t)
    return d[j - 1] if 1 <= j <= len(d) else 0


def nu(t):
    c = {}

    def rec(x):
        s = 1 + sum(rec(y) for y in x)
        c[s] = c.get(s, 0) + 1
        return s
    rec(t)
    return c


def stemlen(t):
    k = 1
    while len(t) == 1:
        t = t[0]
        k += 1
    return k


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
FULL = 10 ** 9


def F(S, T, K=FULL):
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


def hook_series(X, K):
    p = [1] + [0] * (K - 1)
    for h, mult in nu(X).items():
        for _ in range(mult):
            for i in range(h, K):
                p[i] += p[i - h]
    return p


# ------------------------------------------------- 1. second stem coefficient

def check_stem2(trees):
    cnt = 0
    for X in trees:
        w, aX = leaves(X), nu(X).get(2, 0)
        h = hook_series(X, size(X) + 12)
        for Y in trees:
            for K in range(1, stemlen(Y) + 1):
                rho, g = delta(Y, K + 1), delta(Y, K + 2)
                pred = h[K + 2] + (rho - 1) * (w * (w - 1) + aX) + w * (comb(rho, 2) + g - 1)
                cnt += 1
                if coef(F(X, Y), K + 2) != pred:
                    fail("stem2 %s %s K=%d" % (X, Y, K))
    print("second stem coefficient: %d cases" % cnt)


# ---------------------------------------------------- 2. second difference

def copa(S, m):
    out = []

    def rec(x):
        if size(x) <= m:
            out.append(canon(x))
        else:
            for c in x:
                rec(c)
    rec(S)
    return tuple(sorted(out))


def tronco(T, m):
    def rec(x, d):
        return () if d == m else canon(tuple(rec(c, d + 1) for c in x))
    return rec(T, 1)


def s_stats(S):
    nuc, lam, o = {}, {}, {}

    def rec(x, only):
        s, l = 1, (1 if not x else 0)
        for c in x:
            cs, cl = rec(c, len(x) == 1)
            s, l = s + cs, l + cl
        nuc[s] = nuc.get(s, 0) + 1
        lam[s] = lam.get(s, 0) + l
        if only:
            o[s] = o.get(s, 0) + 1
        return s, l
    rec(S, False)
    return nuc, lam, o


def t_stats(T):
    dl, eps, kap = {}, {}, {}

    def rec(x, d, pathdeg):
        pd = pathdeg + len(x)
        dl[d] = dl.get(d, 0) + 1
        eps[d] = eps.get(d, 0) + pd - (d - 1)
        kap[d + 1] = kap.get(d + 1, 0) + comb(len(x), 2)
        for c in x:
            rec(c, d + 1, pd)
    rec(T, 1, 0)
    return dl, eps, kap


def Phi(S, T, m):
    w = leaves(S)
    nuc, lam, o = s_stats(S)
    dl, eps, kap = t_stats(T)

    def g(D, k):
        return D.get(k, 0)
    A = 0
    for i in range(1, m + 1):
        if m % i == 0:
            j = m // i
            A += ((w * g(nuc, i) - g(lam, i) + (g(o, i) if j >= 2 else 0)) * g(dl, j)
                  + g(lam, i) * g(eps, j))
    A -= w * (g(dl, m + 1) + g(kap, m))
    return A + sum(g(nuc, i) * g(dl, (m + 1) // i) for i in range(1, m + 2) if (m + 1) % i == 0)


def check_second_difference(trees):
    cnt = new = 0
    for S in trees:
        for T in trees:
            if S == T:
                continue
            a, b = F(S, T), F(T, S)
            for m in range(3, min(len(a), len(b)) - 1):
                if copa(S, m - 1) != copa(T, m - 1) or tronco(S, m - 1) != tronco(T, m - 1):
                    break
                cnt += 1
                new += copa(S, m) != copa(T, m) or tronco(S, m) != tronco(T, m)
                if coef(a, m + 1) - coef(b, m + 1) != Phi(S, T, m) - Phi(T, S, m):
                    fail("second difference %s %s m=%d" % (S, T, m))
    print("second difference: %d cases (%d with non-isomorphic truncations of level m)" % (cnt, new))


# ------------------------------------------------------------- 3. lemma E

def series_mul(a, b, K):
    return pmul(a, b, K) + [0] * (K - min(len(a) + len(b) - 1, K))


def partitions_gf(K, maxpart=None, maxparts=None):
    """GF of partitions with parts <= maxpart and at most maxparts parts, mod q^K."""
    P = maxpart if maxpart is not None else K
    N = maxparts if maxparts is not None else K
    box = [0] * K
    memo = {}

    def cnt(n, parts, mx):
        if n == 0:
            return 1
        if parts == 0 or mx == 0:
            return 0
        key = (n, parts, mx)
        if key not in memo:
            memo[key] = sum(cnt(n - x, parts - 1, x) for x in range(1, min(mx, n) + 1))
        return memo[key]
    for n in range(K):
        box[n] = cnt(n, N, P)
    return box


def check_lemma_E():
    for k in range(1, 13):
        K = 2 * k + 5
        T = canon(stem(k, spider(k, k)))
        Sinf = canon(stem(k - 1, spider(K, K)))
        A, B = F(chain(K), T, K), F(chain(k), Sinf, K)
        E = [coef(A, i) - coef(B, i) for i in range(K)]
        if any(E[:2 * k + 1]) or E[2 * k + 1] != 1:
            fail("lemma E (first term) k=%d" % k)
        if k >= 4 and E[2 * k + 1:2 * k + 5] != [1, 2, 4, 8]:
            fail("lemma E k=%d: %s" % (k, E[2 * k + 1:]))
    # the identities (a)-(f) of the proof, for 4 <= k <= 10
    for k in range(4, 11):
        K = 2 * k + 5
        U = partitions_gf(K)
        geo = [1] * K
        geo2 = [i + 1 for i in range(K)]

        def sh(p, s):
            return ([0] * s + list(p))[:K] + [0] * max(0, K - len(p) - s)
        UG = series_mul(U, geo, K)
        UG2 = series_mul(U, geo2, K)
        # (a) P_{k+1} = U - q^{k+2} U/(1-q)
        lhs = partitions_gf(K, maxpart=k + 1)
        rhs = [U[i] - sh(UG, k + 2)[i] for i in range(K)]
        if lhs != rhs:
            fail("(a) k=%d" % k)
        # (b) G_{k,k} = U - 2(q^{k+1}U/(1-q) - q^{2k+3} - 2q^{2k+4}) + q^{2k+1}U/(1-q)^2
        lhs = partitions_gf(K, maxpart=k, maxparts=k)
        rhs = [U[i] - 2 * sh(UG, k + 1)[i] + sh(UG2, 2 * k + 1)[i] for i in range(K)]
        rhs[2 * k + 3] += 2
        rhs[2 * k + 4] += 4
        if lhs != rhs:
            fail("(b) k=%d" % k)
        # (c) G_{k-1,k} = U - q^k U/(1-q) - q^{k+1} U/(1-q)  mod q^{k+4}
        lhs = partitions_gf(k + 4, maxpart=k, maxparts=k - 1)
        rhs = [U[i] - sh(UG, k)[i] - sh(UG, k + 1)[i] for i in range(k + 4)]
        if lhs != rhs:
            fail("(c) k=%d" % k)
        # (d) B_1^{(k)} = B_1 - 2 q^{k+1}/(1-q)^2 mod q^{k+4};  (e) G_{k-2,k} = U mod q^3
        b1k = [0] + [sum(1 for x in range(k + 1) if 0 <= i - x <= k) for i in range(1, k + 4)]
        b1 = [0] + [i + 1 for i in range(1, k + 4)]
        d = [b1[i] - b1k[i] for i in range(k + 4)]
        if d != [0] * (k + 1) + [2, 4, 6]:
            fail("(d) k=%d" % k)
        if partitions_gf(3, maxpart=k, maxparts=k - 2) != U[:3]:
            fail("(e) k=%d" % k)
    # (f) B_2 = 2q^2 + 4q^3 + 9q^4 (mod q^5): pairs x <= y in N^2 \ 0
    pts = [(i, j) for i in range(5) for j in range(5) if (i, j) != (0, 0)]
    b2 = [0] * 5
    for x in pts:
        for y in pts:
            if x[0] <= y[0] and x[1] <= y[1] and sum(x) + sum(y) < 5:
                b2[sum(x) + sum(y)] += 1
    if b2 != [0, 0, 2, 4, 9]:
        fail("(f) %s" % b2)
    print("lemma E and identities (a)-(f): checked")


# ------------------------------------------------------------- 4. family B

def predicted(k, kp, a, b):
    N = (a >= k + 2) + (b >= k + 2)
    if kp >= k + 2:
        return (k + 2, N - 4)
    if a == k + 1:
        return (k + 2, N - 2)
    if a <= 2 * k - 1:
        return (a + 1, -1 - (a == b))
    if a >= 2 * k + 1:
        return (2 * k + 1, 1)
    if k == 2:
        return None
    return {0: (2 * k + 1, -1), 1: (2 * k + 2, -1), 2: (2 * k + 3, -1),
            3: (2 * k + 4, 1)}.get(b - 2 * k, (2 * k + 4, 2))


def check_family_B():
    cnt = 0
    for k in range(2, 10):
        for kp in range(k + 1, k + 4):
            T = canon(stem(kp - 1, spider(k, k)))
            for a in range(k + 1, 3 * k + 3):
                for b in range(a, max(a, 2 * k + 6) + 1):
                    S = canon(stem(k - 1, spider(a, b)))
                    p = predicted(k, kp, a, b)
                    d = firstdiff(S, T, (p[0] if p else 2 * k + 6) + 2)
                    cnt += 1
                    if d is None or (p is not None and d != p):
                        fail("family B k=%d k'=%d a=%d b=%d: %s vs %s" % (k, kp, a, b, d, p))
        MEMO.clear()
    print("family B: %d pairs, first differences as predicted" % cnt)


# ------------------------------------------------------ 5. stemmed spiders

def check_stemmed_spiders(nmax):
    P = (1 << 61) - 1
    x0 = 1234567891011

    def parts(n, mx):
        if n == 0:
            yield ()
            return
        for p in range(min(n, mx), 0, -1):
            for r in parts(n - p, p):
                yield (p,) + r
    trees = set()
    for n in range(1, nmax + 1):
        for s in range(n):
            for pa in parts(n - s - 1, n):
                if len(pa) == 1:
                    continue
                trees.add(canon(stem(s, canon(tuple(chain(l) for l in pa)))))
    trees = sorted(trees, key=lambda t: (size(t), t))
    memo = {}

    def G(S, T):
        if (S, T) not in memo:
            p = 1
            for s in S:
                p = p * G(s, T) % P
            r = 1
            for t in T:
                r = r * G(S, t) % P
            memo[(S, T)] = (p + pow(x0, size(S), P) * r) % P
        return memo[(S, T)]
    lin = 0
    for i, S in enumerate(trees):
        for T in trees[i + 1:]:
            if G(S, T) == G(T, S):
                if linear(S) and linear(T):
                    lin += 1
                else:
                    fail("stemmed spiders %s %s" % (S, T))
    print("stemmed spiders with <= %d vertices: %d trees, equal values only for %d pairs of "
          "linear trees" % (nmax, len(trees), lin))


# ---------------------------------------------- 6. brooms, exceptional trees

def exceptional_trees(nmax):
    """Root with two children, every leaf an only child, not a spider."""
    flat = []

    def msets(s, maxi):
        if s == 0:
            yield ()
            return
        for i in range(maxi, -1, -1):
            t, st = flat[i]
            if st <= s:
                for r in msets(s - st, i):
                    yield (t,) + r
    for n in range(2, nmax):
        lst = [((),)] if n == 2 else []
        lst += [canon(f) for f in msets(n - 1, len(flat) - 1)]
        flat.extend((t, n) for t in lst)
    out = []
    for i in range(len(flat)):
        for j in range(i, len(flat)):
            if flat[i][1] + flat[j][1] + 1 <= nmax:
                T = canon((flat[i][0], flat[j][0]))
                if not is_spider(T):
                    out.append(T)
    return out


def hanging_ge(T, L):
    """Number of vertices v with T_v a chain of exactly L vertices (= hanging chains >= L)."""
    c = 0

    def rec(x):
        nonlocal c
        lin = linear(x)
        if lin and size(x) == L:
            c += 1
        for y in x:
            rec(y)
    rec(T)
    return c


def check_brooms(nformula, nall):
    cnt = 0
    for T in exceptional_trees(nformula):
        m = leaves(T)
        for k in range(1, 7):
            S = canon(stem(k, star(m)))
            a, b = F(S, T, 6), F(T, S, 6)
            g, l3 = delta(T, 3), hanging_ge(T, 3)
            d3 = coef(a, 3) - coef(b, 3)
            pred3 = m * (g - (m if k == 1 else 1)) - l3
            if d3 != pred3:
                fail("broom c3 %s k=%d" % (T, k))
            if d3 == 0:
                cnt += 1
                d4 = coef(a, 4) - coef(b, 4)
                if k == 1:
                    ds = sorted(leaves(c) for c in T)
                    pred4 = m * (delta(T, 4) - ds[0] * ds[1] - 1) + (m == 3)
                    ok = pred4 < 0
                else:
                    pred4 = m * (delta(T, 4) - 2) - hanging_ge(T, 4) + (m == 3) - (m * (m - 1) if k == 2 else 0)
                    ok = k >= 3 or pred4 < 0
                if d4 != pred4 or not ok:
                    fail("broom c4 %s k=%d: %d vs %d" % (T, k, d4, pred4))
        MEMO.clear()
    exc = exceptional_trees(nall)
    worst = 0
    for T in exc:
        m = leaves(T)
        k = 1
        while True:
            S = canon(stem(k, star(m)))
            d, K = None, k + 3
            while d is None and K <= 2 * size(S) * size(T):
                d = firstdiff(S, T, K)
                K *= 2
            if d is None:
                fail("broom palindromic %s k=%d" % (T, k))
                break
            if d[0] <= k + 1:
                worst = max(worst, d[0])
                break
            k += 1
        MEMO.clear()
    print("brooms: c3/c4 formulas on %d pairs with c3 equal; %d exceptional non-spider trees "
          "with <= %d vertices, all k: not palindromic (first difference <= c_%d)"
          % (cnt, len(exc), nall, worst))


if __name__ == "__main__":
    t0 = time.time()
    t7 = all_trees(7)
    check_stem2(t7)
    check_second_difference(t7)
    MEMO.clear()
    check_lemma_E()
    MEMO.clear()
    check_family_B()
    check_stemmed_spiders(14)
    check_brooms(14, 16)
    print("(%.1fs)" % (time.time() - t0))
    print("ALL OK" if OK else "SOME CHECK FAILED")
    sys.exit(0 if OK else 1)
