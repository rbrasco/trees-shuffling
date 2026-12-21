"""Palindromic rank polynomials, part VI: case (B) of teo:largos for every top X.

Usage: python3 scripts/shuffle_symmetry6.py [--nx N]

Companion of wip/round18/sim6/sim6.tex (and lean/ShuffleSymmetry6.lean).  Standard library
only, exact integer arithmetic; imports the tree/series helpers of shuffle_symmetry5.py.
Exit status 1 if a check fails; prints "all symmetry6 checks passed" otherwise.

Notation (as in the draft): hooks h_u = |S_u|, nu_i = #{u : h_u = i}, w = nu_1, delta_j =
#vertices at depth j (root at depth 1), H_T = prod_v 1/(1-q^{h_v}), I_T = ideal series,
P_3 = 1/((1-q)(1-q^2)(1-q^3)), rho_T = (I_T - 1)/(q I_T), sigma_S = min hook of a non-maximal
vertex, class T_w = root with two children, each with exactly one child, every maximal vertex
at the end of a hanging chain with >= 3 vertices.  F is computed with the q-recursion.

Checks:
  1. lema:sim6fact: F_{S,T} == I_T^w (1 + sum_u q^{h_u} rho_T^{w_u}) mod q^8 whenever every
     non-maximal vertex of S has h_u >= 4 (all S = C_1^k[X], n_X <= 9, k in {0,2}, all T, n_T <= 7)
  2. lema:sim6tres: Delta_3 = w (delta_3(T) - 1) + nu_3(S) - nu_3(T) for S = C_1^2[X],
     nu_2(X) = 0, and T in the exceptional class (root with two children, w_T = w, hanging
     chains >= 2), all n_X <= 8, n_T <= 12
  3. prop:sim6cuatro: for sigma_S = 4 and T in T_w, [q^j] (F_{S,T} - H_T)/P_3^w =
     w theta_j + E_j - nu_j(T), j = 4..7 (j = 7 when delta_4(T) = 2), with I_T/P_3 = 1 + sum
     theta_j q^j and E_j the explicit polynomials in s, a, b, nu_6(S), W_6, nu_7(S) of the draft
  4. lema:sim6tronco: no trunk T_(5) of a tree of T_w with hanging chains >= 4 has
     iota_4 = 5 and iota_5 in {6, 7}
  5. teo:sim6B, exhaustive: every X with r_X >= 2, nu_2(X) = 0, n_X <= 9, k = max(n_X - 1, 6),
     every T of the exceptional class with n_T <= 13: some Delta_j != 0 with j <= 7
     (j <= 3 if nu_3(X) >= 1); plus families built to pass the first levels (sigma = 4 both
     routes, the broom C_1^k[St_3], sigma = 5, 6, 7, 8): first difference at j <= 7
  6. cor:sim6largos (case (A)): for every X with 2 <= r_X and n_X <= NX (default 16), every
     Z != X with the same n, r, hooks: o(X,Z) <= n_X + 1, and o = min(i_0, j_0 + 1), where i_0, j_0
     are the first orders where I~_X, I~_Z and N(X), N(Z) differ (no cancellation)
"""
import sys
import time
from math import comb
from collections import defaultdict, Counter

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
from shuffle_symmetry5 import (canon, size, leaves, chain, stem, hooks, gen_trees, gen_hanging,
                               forests_from, classB, ideals_tree, ideals_forest, Itilde, Nser,
                               H, coef, pmul, fit, depth_count)

sys.setrecursionlimit(10000)
OK = True


def fail(msg):
    global OK
    OK = False
    print("FAIL:", msg)


# ------------------------------------------------- fast F (interned trees) ---

ID, CH, SZ = {}, [], []


def intern(t):
    if t in ID:
        return ID[t]
    cs = [intern(c) for c in t]
    i = len(CH)
    ID[t] = i
    CH.append(cs)
    SZ.append(1 + sum(SZ[c] for c in cs))
    return i


def mul(a, b, K):
    r = [0] * K
    for i, x in enumerate(a[:K]):
        if x:
            for j in range(K - i):
                y = b[j]
                if y:
                    r[i + j] += x * y
    return r


class Fq:
    """F_{S,T} mod q^K by the q-recursion F(S,T) = prod F(S_i,T) + q^{n_S} prod F(S,T_j)."""

    def __init__(self, K):
        self.K, self.m = K, {}

    def __call__(self, S, T):
        return self.f(intern(S), intern(T))

    def f(self, a, b):
        key = (a, b)
        r = self.m.get(key)
        if r is not None:
            return r
        K = self.K
        p = [1] + [0] * (K - 1)
        for c in CH[a]:
            p = mul(p, self.f(c, b), K)
        n = SZ[a]
        if n < K:
            qq = [1] + [0] * (K - 1)
            for c in CH[b]:
                qq = mul(qq, self.f(a, c), K)
            p = p[:]
            for i in range(K - n):
                p[i + n] += qq[i]
        self.m[key] = p
        return p


def firstdiff(S, T, K):
    E = Fq(K)
    a, b = E(S, T), E(T, S)
    for j in range(K):
        if a[j] != b[j]:
            return j, a[j] - b[j]
    return None


# --------------------------------------------------------------- series ---

def inv(a, K):
    """1/a mod q^K, a[0] = 1."""
    r = [1] + [0] * (K - 1)
    for n in range(1, K):
        r[n] = -sum(coef(a, i) * r[n - i] for i in range(1, n + 1))
    return r


def spow(a, e, K):
    r = [1] + [0] * (K - 1)
    for _ in range(e):
        r = mul(r, a, K)
    return r


def rho(T, K):
    """rho_T = (I_T - 1)/(q I_T) mod q^K."""
    I = fit(ideals_tree(T, K + 1), K + 1)
    num = I[1:K + 1]
    return mul(num, inv(I, K), K)


def internal_data(S):
    """list of (h_u, w_u) over the non-maximal vertices u of S."""
    out = []

    def rec(x):
        if not x:
            return 1, 1
        h, w = 1, 0
        for c in x:
            hc, wc = rec(c)
            h += hc
            w += wc
        out.append((h, w))
        return h, w
    rec(S)
    return out


def nu(t, i):
    return sum(1 for h in hooks(t) if h == i)


def is_star(X):
    return len(X) >= 1 and all(c == () for c in X)


def sigma(S):
    return min(h for h, _ in internal_data(S))


def pend_chains(T):
    """lengths of the maximal hanging chains of T (one per maximal vertex)."""
    out = []

    def rec(x, run):
        # run = length of the chain of single-child vertices ending at x (x included)
        if not x:
            out.append(run)
            return
        for c in x:
            rec(c, run + 1 if len(x) == 1 else 1)
    for c in T:
        rec(c, 1 if len(T) >= 2 else 2)
    return out


P3 = None


def P(l, K):
    p = [1] + [0] * (K - 1)
    for i in range(1, l + 1):
        for j in range(i, K):
            p[j] += p[j - i]
    return p


# ------------------------------------------------------ 1. factorization ---

def check_fact():
    K = 8
    tops = [X for X in gen_trees(9) if len(X) >= 1 and all(h >= 4 for h, _ in internal_data(X))]
    Ts = [T for T in gen_trees(7) if T != ()]
    n = 0
    for X in tops:
        for k in (0, 2):
            S = stem(k, X)
            w = leaves(S)
            data = internal_data(S)
            E = Fq(K)
            for T in Ts:
                r = rho(T, K)
                corr = [1] + [0] * (K - 1)
                for h, wu in data:
                    if h < K:
                        t = spow(r, wu, K - h)
                        for i in range(K - h):
                            corr[h + i] += t[i]
                pred = mul(spow(fit(ideals_tree(T, K), K), w, K), corr, K)
                if E(S, T) != pred:
                    fail("lema:sim6fact S=%s T=%s" % (S, T))
                n += 1
    print("1. factorization mod q^8: %d pairs (S with all non-maximal hooks >= 4, n_T <= 7)" % n)


# -------------------------------------------------------- 2. Delta_3 ---

def check_delta3():
    n = pos = zero = 0
    for X in gen_trees(8):
        if len(X) < 2 or nu(X, 2) != 0:
            continue
        w = leaves(X)
        S = stem(2, X)
        for T in classB(1, w, 12):
            d = firstdiff(S, T, 4)
            d3 = 0 if d is None or d[0] != 3 else d[1]
            if d is not None and d[0] < 3:
                fail("Delta_j != 0 for j < 3: X=%s T=%s" % (X, T))
            pred = w * (depth_count(T, 3) - 1) + nu(S, 3) - nu(T, 3)
            if d3 != pred:
                fail("lema:sim6tres X=%s T=%s: %s vs %s" % (X, T, d3, pred))
            if pred < nu(S, 3):
                fail("lema:sim6tres bound")
            if pred == 0 and not (depth_count(T, 3) == 2 and nu(T, 3) == w and nu(S, 3) == 0):
                fail("lema:sim6tres equality")
            n += 1
            pos += pred > 0
            zero += pred == 0
    print("2. Delta_3 formula: %d pairs (S = C_1^2[X], nu_2(X) = 0, n_X <= 8, T exceptional, n_T <= 12); "
          "%d with Delta_3 > 0, %d with Delta_3 = 0" % (n, pos, zero))


# ------------------------------------------------- class T_w (generator) ---

def hang(maxw, chains, maxj):
    """trees hanging below a branching vertex: chains with lengths in `chains`, or stem(j, forest
    of >= 2 such trees), j <= maxj; indexed by the number of maximal vertices."""
    Hh = {1: set(chain(c) for c in chains)}
    for wl in range(2, maxw + 1):
        res = set()
        items = sorted((t, l) for l in range(1, wl) for t in Hh[l])

        def rec(rem, start, cur):
            if rem == 0:
                if len(cur) >= 2:
                    f = tuple(sorted(cur))
                    for j in range(maxj + 1):
                        res.add(stem(j, f))
                return
            for i in range(start, len(items)):
                t, l = items[i]
                if l <= rem:
                    rec(rem - l, i, cur + [t])
        rec(wl, 0, [])
        Hh[wl] = res
    return Hh


def classTw(w, chains, maxj, nmax):
    """trees of T_w: C_2[A, B], A and B with a single child at the bottom, built from `hang`."""
    Hh = hang(w - 1, chains, maxj)
    sides = defaultdict(set)
    for l in range(1, w):
        for t in Hh[l]:
            if len(t) == 1 and t != ((),):
                sides[l].add(t)
            for j in (1, 2):
                if len(t) >= 2:
                    sides[l].add(stem(j, t))
    out = set()
    for l in range(1, w):
        for A in sides[l]:
            for B in sides[w - l]:
                T = canon((A, B))
                if size(T) <= nmax:
                    out.add(T)
    return sorted(out)


def in_Tw(T, w):
    return (len(T) == 2 and all(len(c) == 1 for c in T) and leaves(T) == w
            and min(pend_chains(T)) >= 3)


# ------------------------------------------- 3. the levels for sigma = 4 ---

def Edata(S):
    d = internal_data(S)
    s = sum(1 for h, _ in d if h == 4)
    a = sum(1 for h, wu in d if h == 5 and wu == 4)
    b = sum(1 for h, wu in d if h == 5 and wu == 3)
    n6 = sum(1 for h, _ in d if h == 6)
    W6 = sum(wu for h, wu in d if h == 6)
    n7 = sum(1 for h, _ in d if h == 7)
    return s, a, b, n6, W6, n7


def Epoly(S):
    s, a, b, n6, W6, n7 = Edata(S)
    return {4: s, 5: 3 * s + a + b, 6: 3 * s + 4 * a + 3 * b + n6,
            7: -2 * s + 6 * a + 3 * b + W6 + n7}


def check_levels4():
    K = 8
    p3 = P(3, K)
    tops = [X for X in gen_trees(11) if len(X) >= 2 and not is_star(X)
            and all(h >= 4 for h, _ in internal_data(X)) and sigma(X) == 4]
    tops += [((), (), ())]                       # the broom C_1^k[St_3]
    byw = defaultdict(list)
    for X in tops:
        byw[leaves(X)].append(X)
    n = n7 = 0
    for w, Xs in sorted(byw.items()):
        if w > 6:
            continue
        Ts = classTw(w, (3, 4, 5), 1, 3 * w + 6)
        for X in Xs:
            S = stem(6, X)
            Ep = Epoly(S)
            s, a, b = Edata(S)[:3]
            if not (w >= 3 * s + 4 * a and b <= s and min(wu for _, wu in internal_data(S)) >= 3):
                fail("sigma=4 inequalities for S=%s" % (S,))
            E = Fq(K)
            for T in Ts:
                if not in_Tw(T, w):
                    fail("generator T_w: %s" % (T,))
                c = E(S, T)
                hT = H(T, K)
                th = mul(fit(ideals_tree(T, K), K), inv(p3, K), K)
                G = mul([x - y for x, y in zip(c, hT)], inv(spow(p3, w, K), K), K)
                for j in range(4, 8):
                    if j == 7 and depth_count(T, 4) != 2:
                        continue
                    if G[j] != w * th[j] + Ep[j] - nu(T, j):
                        fail("prop:sim6cuatro level %d S=%s T=%s" % (j, S, T))
                if all(c[j] == hT[j] for j in range(K)):
                    fail("teo:sim6B (k_S = 7): D_j = 0 for all j <= 7, S=%s T=%s" % (S, T))
                n += 1
                n7 += depth_count(T, 4) == 2
    print("3. sigma = 4 level identities [q^j](F-H)/P_3^w = w theta_j + E_j - nu_j(T): %d tops (n_X <= 11 and the broom), "
          "%d pairs (S, T in T_w), j = 4..6 (and j = 7 in %d pairs with delta_4 = 2); "
          "in every pair (k_S = 7) some D_j, j <= 7, is non-zero" % (len(tops), n, n7))


# ----------------------------------------------------- 4. trunk lemma ---

def check_trunk():
    # T_(5) of a tree of T_w with hanging chains >= 4: root, x_i, y_i (one child each);
    # y_i has d_i >= 1 children (depth 4), none maximal; each has e >= 1 children (depth 5)
    import itertools
    seen = 0
    for d1 in range(1, 4):
        for d2 in range(d1, 4):
            for es in itertools.product(range(1, 4), repeat=d1 + d2):
                St = lambda m: tuple(() for _ in range(m))
                A = (tuple(St(e) for e in es[:d1]),)
                B = (tuple(St(e) for e in es[d1:]),)
                T = canon((A, B))
                I = ideals_tree(T, 7)
                seen += 1
                if coef(I, 4) == 5 and coef(I, 5) in (6, 7):
                    fail("lema:sim6tronco %s" % (T,))
    print("4. trunk lemma: %d trunks of depth 5 (chains >= 4): none has iota_4 = 5 and iota_5 in {6,7}" % seen)


# ------------------------------------------------- 5. the theorem itself ---

def check_theorem():
    n = 0
    worst = Counter()
    for X in gen_trees(9):
        if len(X) < 2 or nu(X, 2) != 0 or is_star(X):
            continue
        w = leaves(X)
        k = max(size(X) - 1, 6)
        S = stem(k, X)
        sg = sigma(S)
        bound = 3 if sg == 3 else (sg if sg in (5, 6, 7) else 7)
        for T in classB(1, w, 13):
            d = firstdiff(S, T, 9)
            if d is None or d[0] > bound:
                fail("teo:sim6B X=%s T=%s: %s" % (X, T, d))
            worst[sg] = max(worst[sg], d[0] if d else 99)
            n += 1
    print("5a. exhaustive: %d pairs (X non-star, r_X >= 2, nu_2(X) = 0, n_X <= 9; T exceptional, n_T <= 13); "
          "largest first-difference index by sigma: %s" % (n, dict(sorted(worst.items()))))
    # families built to survive the first levels
    fam = 0
    deep = Counter()

    def run(X, Ts, bound, label, k=6):
        nonlocal fam
        S = stem(k, X)
        for T in Ts:
            d = firstdiff(S, T, 9)
            if d is None or d[0] > bound:
                fail("teo:sim6B family %s X=%s T=%s: %s" % (label, X, T, d))
            deep[label, d[0] if d else None] += 1
            fam += 1
    St = lambda m: tuple(() for _ in range(m))
    # sigma = 4, route theta_6 = -1: X = C_2[St_3, St_3], T = C_2[L_3, C_1^3[Y]], Y with two branches
    X = canon((St(3), St(3)))
    Ts = [canon((chain(3), stem(3, Y))) for Y in hang(5, (3, 4), 1)[5] if len(Y) == 2]
    Ts = [T for T in Ts if Counter(hooks(T))[4] == 2 and Counter(hooks(T))[5] == 0][:150]
    run(X, Ts, 7, "s4a", k=8)
    # sigma = 4, route theta_6 = -2: X = C_2[C_1[St_3], C_1[St_3]]
    X = canon(((St(3),), (St(3),)))
    Ts = [canon((chain(3), stem(4, Y))) for Y in hang(5, (3, 4, 5), 1)[5]]
    Ts = [T for T in Ts if Counter(hooks(T))[4] == 2 and Counter(hooks(T))[5] == 2
          and Counter(hooks(T))[6] == 0][:150]
    run(X, Ts, 7, "s4b", k=10)
    # the broom C_1^k[St_3] (sigma = 4), T = C_2[L_a, C_1^j[C_2[L_b, L_c]]]
    Ts = [canon((chain(a), stem(j, (chain(b), chain(c))))) for a in range(3, 8)
          for j in range(1, 6) for b in range(3, 8) for c in range(b, 8)]
    run(St(3), Ts, 7, "broom3")
    # sigma = 5, 6, 7, 8: X = C_2[St_p, C] (w = p + 1), T in T_w with hanging chains >= p
    # (and, for sigma = 7, 8, also all hanging chains = 3), T = combs C_2[L, C_1^j[C_2[L, ...]]]
    import itertools

    def comb(lens, js):
        t = (chain(lens[-2]), chain(lens[-1]))
        for i in reversed(range(len(lens) - 2)):
            t = (chain(lens[i]), stem(js[i], t))
        return canon(t)
    for p in (4, 5, 6, 7):
        X = canon((St(p), ()))
        w = p + 1
        Ts = classTw(w, (p, p + 1), 1, 6 * w)[:30] if p <= 5 else []
        for lens in itertools.product((p, p + 1), repeat=w):
            for js in ((1,) * (w - 2), (2,) + (0,) * (w - 3), (1,) + (0,) * (w - 3)):
                Ts.append(comb(lens, js))
        if p >= 6:
            Ts += [comb((3,) * w, js) for js in ((1,) * (w - 2), (2,) + (0,) * (w - 3), (1, 2) + (1,) * (w - 4))]
        run(X, sorted(set(Ts))[:60], min(p + 1, 7), "sigma%d" % (p + 1))
    print("5b. families built to pass the first levels: %d pairs, (family, first difference) counts: %s"
          % (fam, dict(sorted(deep.items(), key=str))))


# ------------------------------------------------------- 6. case (A) ---

def check_caseA(NX):
    by = defaultdict(list)
    for X in gen_trees(NX):
        if len(X) >= 2:
            by[(size(X), len(X), tuple(sorted(hooks(X))))].append(X)
    stats = {}
    pairs = 0
    for (n, r, hk), Xs in by.items():
        if len(Xs) < 2:
            continue
        L = n + 2
        data = {X: (Itilde(list(X), L), Nser(X, L)) for X in Xs}
        for i, X in enumerate(Xs):
            for Z in Xs[i + 1:]:
                IX, NX_ = data[X]
                IZ, NZ = data[Z]
                a = pmul(IZ, NX_, L)
                b = pmul(IX, NZ, L)
                o = next((t for t in range(L) if coef(a, t) != coef(b, t)), None)
                i0 = next((t for t in range(L) if coef(IX, t) != coef(IZ, t)), None)
                j0 = next((t for t in range(L) if coef(NX_, t) != coef(NZ, t)), None)
                cand = min(x for x in (i0, None if j0 is None else j0 + 1) if x is not None) \
                    if (i0 is not None or j0 is not None) else None
                if cand is not None and cand >= L:
                    cand = None
                pairs += 1
                if o is None or o > n + 1:
                    fail("case (A) X=%s Z=%s o=%s" % (X, Z, o))
                if o != cand:
                    fail("no-cancellation X=%s Z=%s o=%s i0=%s j0=%s" % (X, Z, o, i0, j0))
                st = stats.setdefault(n, [0, 0, 0])
                st[0] += 1
                st[1] = max(st[1], o if o is not None else 99)
                st[2] += i0 is None
    print("6. case (A), n_X <= %d: %d unordered pairs (X, Z) with the same n, r >= 2, hooks; o(X,Z) <= n+1 and "
          "o = min(i_0, j_0 + 1) in all; per n: (pairs, max o, pairs with I~_X = I~_Z): %s"
          % (NX, pairs, {n: tuple(v) for n, v in sorted(stats.items())}))


if __name__ == "__main__":
    t0 = time.time()
    NX = int(sys.argv[sys.argv.index("--nx") + 1]) if "--nx" in sys.argv else 16
    for f in (check_fact, check_delta3, check_levels4, check_trunk, check_theorem):
        t = time.time()
        f()
        print("   (%.1fs)" % (time.time() - t))
    t = time.time()
    check_caseA(NX)
    print("   (%.1fs)" % (time.time() - t))
    print("(%.1fs)" % (time.time() - t0))
    if OK:
        print("all symmetry6 checks passed")
    else:
        print("SOME CHECK FAILED")
    sys.exit(0 if OK else 1)
