"""Limit laws for the rank of a uniform shuffle (goal N2; wip/round20/n2/n2.tex).

H = h(R) = |B_R| for R uniform in Sh(S,T); P(H = k) = [q^k] F_{S,T}(q) / sh(S,T).
Trees are tuples of children (a vertex with no children is ()), root minimal in V(S).

Checks (exact arithmetic unless said otherwise):
 1. F_{S,L_n} = sum_sigma q^{comaj sigma} [n - des sigma + p choose p]_q   (P-partitions)
    against the q-recursion, all trees with <= 6 vertices, n <= 5.
 2. c(S) = E[p des/2 - maj] = (1/4) sum_j (2j-p) pi_j = (p/4) E depth(sigma_p) - (1/2) sum depth,
    all trees <= 8 vertices; c(S) <= 0 with equality iff S linear; E_n H, Var_n H exact
    (mixture formula) against F_{S,L_n}; E_n H - pn/2 -> c(S), Var_n H - p(n^2+(2+kbar)n)/12 = O(1);
    F_{S,L_n} monotone outside |k - pn/2| <= (p-1)^2/8 (p <= 8, n <= 6).
 3. Irwin-Hall limit: Kolmogorov and local bounds of teo:n2IH at n = 300 (floats).
 4. M_{m,a} = (L_m, St_a): layer formula vs q-recursion; sqrt(a) * Kolmogorov distance to
    N(m(a+2)/2, a m(m+2)/12) bounded on a grid (floats).
 5. Slack lemma: V (c_k - c_{k-1})/c_k = s + tau + O(1/b) for the generators of lema:analitica*,
    (St_2, St_b), (St_3, St_b) and uniform {0..m} (floats, b <= 4000).
 6. General pairs: moments by a Taylor expansion of eq:qrec at q = 1 (exact, checked against F);
    two chains do not maximise Var H; skewness/kurtosis for random and extremal pairs of growing size.
Prints "all ranklaw checks passed".
"""
import math, random, sys
from fractions import Fraction as Fr
from functools import lru_cache

# ---------------------------------------------------------------- trees, q-recursion
def canon(t): return tuple(sorted(canon(c) for c in t))
def nv(t): return 1 + sum(nv(c) for c in t)
def chain(n): return () if n == 1 else (chain(n - 1),)
def star(a): return tuple(() for _ in range(a))

def trees(n):
    """All rooted trees with n vertices (canonical)."""
    if n == 1: return [()]
    out = set()
    def forests(k, maxt):
        if k == 0: yield (); return
        for s in range(1, k + 1):
            for t in trees(s):
                if maxt is not None and (s, t) > maxt: continue
                for f in forests(k - s, (s, t)): yield (t,) + f
    for f in forests(n - 1, None): out.add(canon(f))
    return sorted(out)
trees = lru_cache(None)(trees)

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return r
def padd(a, b):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += x
    return r

@lru_cache(None)
def F(S, T):
    """eq:qrec: F_{S,T} = prod_i F_{S_i,T} + q^{n_S} prod_j F_{S,T_j}."""
    a = [1]
    for c in S: a = pmul(a, F(c, T))
    b = [0] * nv(S) + [1]
    for c in T: b = pmul(b, F(S, c))
    return tuple(padd(a, b))

def moments(poly):
    Z = sum(poly); m = Fr(sum(k * c for k, c in enumerate(poly)), Z)
    v = Fr(sum(k * k * c for k, c in enumerate(poly)), Z) - m * m
    return Z, m, v

# ---------------------------------------------------------------- linear extensions of V(S)
def poset(S):
    """Vertices 0..p-1 in BFS order (a natural labelling), parent list, depth list."""
    par, dep, kids, order = [-1], [0], [], [S]
    i = 0
    while i < len(order):
        kids.append([])
        for c in order[i]:
            kids[i].append(len(order)); order.append(c); par.append(i); dep.append(dep[i] + 1)
        i += 1
    return par, dep, kids

def linexts(S):
    par, dep, kids = poset(S)
    p = len(par); out = []
    def rec(avail, seq):
        if len(seq) == p: out.append(tuple(seq)); return
        for v in sorted(avail):
            rec((avail - {v}) | set(kids[v]), seq + [v])
    rec({0}, [])
    return out, par, dep

def des_maj(sig):
    D = [j for j in range(1, len(sig)) if sig[j - 1] > sig[j]]   # labels = BFS indices
    return len(D), sum(D)

@lru_cache(None)
def gauss(N, k):
    """[N choose k]_q as a coefficient tuple (q-Pascal)."""
    if k < 0 or k > N: return (0,)
    if k == 0 or k == N: return (1,)
    return tuple(padd(list(gauss(N - 1, k - 1)), [0] * k + list(gauss(N - 1, k))))

def c_formulas(S):
    exts, par, dep = linexts(S)
    p = len(par); E = len(exts)
    cA = Fr(sum(Fr(p * d, 2) - m for d, m in map(des_maj, exts)), E)
    cB = Fr(sum(sum(2 * j - p for j in range(1, p) if par[s[j]] == s[j - 1]) for s in exts), 4 * E)
    cC = Fr(p, 4) * Fr(sum(dep[s[-1]] for s in exts), E) - Fr(sum(dep), 2)
    kbar = Fr(sum(sum(1 for j in range(1, p) if par[s[j]] == s[j - 1]) for s in exts), E)
    return cA, cB, cC, kbar, exts

def mixture_moments(S, n, exts):
    """Exact E H, Var H for (S, L_n) from the P-partition mixture."""
    p = nv(S); W = M1 = M2 = 0
    for s in exts:
        d, mj = des_maj(s); N = n - d
        if N < 0: continue
        w = math.comb(N + p, p)
        mu = Fr(p * N, 2) + (p * d - mj)          # comaj = p d - maj
        var = Fr(p * N * (N + p + 1), 12)
        W += w; M1 += w * mu; M2 += w * (var + mu * mu)
    m = M1 / W
    return m, M2 / W - m * m

def check_part1():
    for p in range(1, 7):
        for S in trees(p):
            exts, par, dep = linexts(S)
            for n in range(1, 6):
                tot = [0]
                for s in exts:
                    d, mj = des_maj(s)
                    tot = padd(tot, [0] * (p * d - mj) + list(gauss(n - d + p, p)))
                while len(tot) > 1 and tot[-1] == 0: tot.pop()
                assert tuple(tot) == F(S, chain(n)), (S, n)
    cnt = 0
    for p in range(1, 9):
        for S in trees(p):
            cA, cB, cC, kbar, exts = c_formulas(S)
            assert cA == cB == cC, (S, cA, cB, cC)
            lin = S == chain(p)
            assert (cA == 0) if lin else (cA < 0), (S, cA)
            if p <= 5:
                for n in (1, 2, 4):
                    _, m, v = moments(F(S, chain(n)))
                    assert (m, v) == mixture_moments(S, n, exts)
            if p <= 6:
                e = [mixture_moments(S, n, exts) for n in (100, 200, 400)]
                r = [abs(m - Fr(p * n, 2) - cA) * n for (m, _), n in zip(e, (100, 200, 400))]
                assert r[2] <= r[1] * 1.05 and r[2] < 10 * p * p, (S, r)
                rv = [abs(v - Fr(p, 12) * (n * n + (2 + kbar) * n)) for (_, v), n in zip(e, (100, 200, 400))]
                assert max(rv) < 2 * p ** 3, (S, rv)
            cnt += 1
    nonuni = 0                                   # prop:n2ventana: monotone outside pn/2 +- (p-1)^2/8
    for p in range(1, 9):
        for S in trees(p):
            for n in range(1, 7 if p <= 7 else 5):
                c = F(S, chain(n)); M = Fr((p - 1) ** 2, 8); mid = Fr(p * n, 2)
                for k in range(1, len(c)):
                    if k <= mid - M: assert c[k] >= c[k - 1], (S, n, k)
                    if k - 1 >= mid + M: assert c[k] <= c[k - 1], (S, n, k)
                d = [x > y for x, y in zip(c[1:], c) if x != y]
                nonuni += any(d[i] < d[i + 1] for i in range(len(d) - 1))
    assert nonuni == 15, nonuni
    star_c = [c_formulas(star(a))[0] for a in range(1, 7)]
    assert star_c == [Fr(1 - a, 4) for a in range(1, 7)]
    print(f"  part 1: P-partition formula (trees<=6, n<=5); c(S) three ways, c<=0 (=0 iff linear),"
          f" mean/variance asymptotics: {cnt} trees;\n     F_(S,L_n) monotone outside the window"
          f" (p<=8, n<=6; {nonuni} non-unimodal cases, all inside)")

# ---------------------------------------------------------------- Irwin-Hall
def ih_cdf(p, t):
    if t <= 0: return 0.0
    if t >= p: return 1.0
    return sum((-1) ** j * math.comb(p, j) * (t - j) ** p for j in range(int(math.floor(t)) + 1)) / math.factorial(p)
def ih_pdf(p, t):
    if t < 0 or t > p: return 0.0
    if p == 1: return 1.0
    return sum((-1) ** j * math.comb(p, j) * (t - j) ** (p - 1) for j in range(int(math.floor(t)) + 1)) / math.factorial(p - 1)

def gauss_int(N, k):
    """[N choose k]_q (exact), q-Pascal over N with rows r <= k."""
    rows = [[1]] + [[0]] * k
    for n in range(1, N + 1):
        new = [[1]]
        for r in range(1, k + 1):
            a, b = rows[r - 1], rows[r]
            x = [0] * max(len(a), r + len(b))
            for i, y in enumerate(a): x[i] += y
            for i, y in enumerate(b): x[r + i] += y
            new.append(x)
        rows = new
    x = rows[k]
    while len(x) > 1 and x[-1] == 0: x.pop()
    return x

def check_irwin_hall():
    n = 300
    for S in [chain(3), star(2), star(3), ((), ((),)), chain(4)]:
        exts, par, dep = linexts(S); p = len(par)
        cnt = [0] * (p * n + 1); cache = {}
        for s in exts:
            d, mj = des_maj(s)
            if d not in cache: cache[d] = gauss_int(n - d + p, p)
            for i, y in enumerate(cache[d]): cnt[p * d - mj + i] += y
        Z = sum(cnt)
        dist = [c / Z for c in cnt]
        cdf, acc = [], 0.0
        for x in dist: acc += x; cdf.append(acc)
        hook = math.factorial(p) // len(exts)               # p!/e(S) = prod of hooks
        eps = hook * ((1 + 1 / n) ** p - 1); epsl = hook * ((1 + 1 / n) ** (p - 1) - 1)
        dK = max(max(abs(cdf[k] - ih_cdf(p, k / n)), abs((cdf[k - 1] if k else 0) - ih_cdf(p, k / n)))
                 for k in range(p * n + 1))
        dL = max(abs(n * dist[k] - ih_pdf(p, k / n)) for k in range(p * n + 1))
        assert dK <= 2 * eps / (1 - eps) and dL <= (eps + epsl) / (1 - eps), (S, dK, dL, eps)
        assert dK * n < 2 * p and dL * n < 4 * p    # actual rate O(1/n)
    print(f"  part 1: Kolmogorov and local bounds for the Irwin-Hall limit at n={n}")

# ---------------------------------------------------------------- M_{m,a}
def layer_poly(m, a):
    tot = [0]
    for r in range(m + 1):
        x = [0] * r + [1]
        for _ in range(a): x = pmul(x, [1] * (r + 1))
        tot = padd(tot, x)
    return tuple(tot)

def window(x, r):
    """coefficients of x(q) (1+q+...+q^r)/(r+1), floats, by prefix sums."""
    out, acc = [], 0.0
    for i in range(len(x) + r):
        if i < len(x): acc += x[i]
        if i - r - 1 >= 0: acc -= x[i - r - 1]
        out.append(acc / (r + 1))
    return out

def check_stars_layers():
    for m in range(1, 5):
        for a in range(1, 6):
            assert layer_poly(m, a) == F(chain(m), star(a))
    worst = 0.0
    grid = [(m, a) for m in (1, 2, 3, 5, 8, 13, 20) for a in (5, 10, 20, 40, 80)] + [(40, 10), (40, 30), (2, 300)]
    for m, a in grid:
        lw = [a * math.log(r + 1) for r in range(m + 1)]; mx = max(lw)
        w = [math.exp(x - mx) for x in lw]; sw = sum(w); w = [x / sw for x in w]
        dist = [0.0] * (m * (a + 1) + 1)
        for r in range(m + 1):
            if w[r] < 1e-15: continue
            x = [1.0]
            for _ in range(a): x = window(x, r)
            for i, y in enumerate(x): dist[r + i] += w[r] * y
        mu = m * (a + 2) / 2; sd = math.sqrt(a * m * (m + 2) / 12)
        acc = 0.0; dK = 0.0
        for k, y in enumerate(dist):
            Ph = 0.5 * math.erfc(-(k - mu) / (sd * math.sqrt(2)))
            dK = max(dK, abs(acc - Ph)); acc += y; dK = max(dK, abs(acc - Ph))
        worst = max(worst, dK * math.sqrt(a))
    assert worst < 0.6, worst
    print(f"  part 2: M_(m,a) layer formula; max sqrt(a)*d_K(H, N(m(a+2)/2, am(m+2)/12)) = {worst:.3f}"
          f" on {len(grid)} pairs (m<=40, a<=300)")

# ---------------------------------------------------------------- slack lemma
def coeffs_near(kind, b, ks):
    """exact c_k = [q^k] f(q)^b for the k in ks."""
    out = {}
    for k in ks:
        if kind[0] == 'U':                       # f = 1+q+...+q^m
            m = kind[1]
            out[k] = sum((-1) ** j * math.comb(b, j) * math.comb(k - j * (m + 1) + b - 1, b - 1)
                         for j in range(0, min(b, k // (m + 1)) + 1))
        else:                                    # f = (1+q)^e + q^t   (D_e = B_e + top)
            e, t = kind[1], kind[2]
            out[k] = sum(math.comb(b, i) * math.comb(e * (b - i), k - t * i)
                         for i in range(0, min(b, k // t) + 1) if 0 <= k - t * i <= e * (b - i))
    return out

def slack_check():
    gens = {  # name: (kind, coefficient list of f, targets b -> list of k)
        'lema:analitica  [4]_q': (('U', 3), [1] * 4, lambda b: [(3 * b) // 2, (3 * b) // 2 + 1]),
        'lema:analitica4 [5]_q': (('U', 4), [1] * 5, lambda b: [2 * b]),
        'lema:analitica5 [6]_q': (('U', 5), [1] * 6, lambda b: [(5 * b) // 2]),
        'lema:analitica6 [7]_q': (('U', 6), [1] * 7, lambda b: [3 * b]),
        'lema:analiticaD D_2':   (('D', 2, 3), [1, 2, 1, 1], lambda b: [round(7 * b / 5) + t for t in (-1, 0, 1)]),
        'lema:analiticast3 D_3': (('D', 3, 4), [1, 3, 3, 1, 1], lambda b: [round(16 * b / 9) + t for t in (-1, 0, 1)]),
        '(L_5,St_b) [6]_q':      (('U', 5), [1] * 6, lambda b: [(5 * b) // 2 + t for t in (-2, 0, 3)]),
    }
    exact_tau = {'lema:analiticaD D_2': Fr(47, 130), 'lema:analiticast3 D_3': Fr(233, 936)}
    rows = []
    for name, (kind, f, ks) in gens.items():
        Z = sum(f); mu = Fr(sum(j * c for j, c in enumerate(f)), Z)
        s2 = Fr(sum((j - mu) ** 2 * c for j, c in enumerate(f)), Z)
        k3 = Fr(sum((j - mu) ** 3 * c for j, c in enumerate(f)), Z)
        tau = Fr(1, 2) - k3 / (2 * s2)
        if name in exact_tau: assert tau == exact_tau[name], (name, tau)
        errs = []
        for b in (125, 250, 500, 1000):
            K = ks(b); c = coeffs_near(kind, b, K + [k - 1 for k in K])
            V = s2 * b; worst = 0.0
            for k in K:
                s = mu * b - k
                worst = max(worst, abs(float(V * Fr(c[k] - c[k - 1], c[k]) - (s + tau))))
                cc = c[k] / Z ** b * math.sqrt(2 * math.pi * float(V))
                assert abs(cc - 1) < 5.0 / b * 10, (name, b, cc)
            errs.append(worst * b)
        assert max(errs) < 3.5 and errs[-1] < 1.2 * errs[-2] + 1e-6, (name, errs)
        rows.append(f"{name.split()[0]}: tau={tau}, b*err<={max(errs):.2f}")
    print("  part 2: slack lemma V*gap = s+tau+O(1/b), b<=1000:\n     " + "\n     ".join(rows))

# ---------------------------------------------------------------- general pairs
D = 5  # Taylor order at q = 1
def tmul(a, b):
    r = [0] * D
    for i in range(D):
        for j in range(D - i): r[i + j] += a[i] * b[j]
    return r
@lru_cache(None)
def FT(S, T):
    """F_{S,T}(1+t) mod t^5 (exact): coefficient j = sum_R C(h(R), j)."""
    a = [1] + [0] * (D - 1)
    for c in S: a = tmul(a, FT(c, T))
    b = [math.comb(nv(S), j) for j in range(D)]
    for c in T: b = tmul(b, FT(S, c))
    return tuple(x + y for x, y in zip(a, b))

def cumulants(fm):
    """skewness and excess kurtosis from factorial-moment sums fm[j] = sum C(h,j)."""
    Z = fm[0]; f = [Fr(fm[j] * math.factorial(j), Z) for j in range(D)]   # E[(H)_j]
    m1 = f[1]; m2 = f[2] + f[1]; m3 = f[3] + 3 * f[2] + f[1]; m4 = f[4] + 6 * f[3] + 7 * f[2] + f[1]
    v = m2 - m1 ** 2; c3 = m3 - 3 * m1 * m2 + 2 * m1 ** 3
    c4 = m4 - 4 * m1 * m3 + 6 * m1 ** 2 * m2 - 3 * m1 ** 4 - 3 * v ** 2
    return m1, v, float(c3) / float(v) ** 1.5, float(c4) / float(v) ** 2

def broom(L, k):
    t = star(k)
    for _ in range(L - 1): t = (t,)
    return t

def check_general():
    cnt = 0; ratio = 0.0
    ts = [t for p in range(1, 8) for t in trees(p)]
    chainvar = lambda a, b: Fr(a * b * (a + b + 1), 12)
    for S in ts:
        for T in ts:
            m, v = cumulants(FT(S, T))[:2]
            if nv(S) * nv(T) <= 36:
                assert (m, v) == moments(F(S, T))[1:]; cnt += 1
            if min(nv(S), nv(T)) >= 2:          # obs:n2varianza: chains maximise Var for 2 <= n_S, n_T <= 7
                r = v / chainvar(nv(S), nv(T))
                assert r < 1 or (r == 1 and S == chain(nv(S)) and T == chain(nv(T))), (S, T, r)
    # ... but not in general (obs:n2varianza)
    B1, B2 = broom(5, 2), broom(29, 3)
    v1 = cumulants(FT(chain(1), B1))[1]; v2 = cumulants(FT(chain(2), B2))[1]
    r2 = v2 / chainvar(2, nv(B2))
    assert nv(B1) == 7 and v1 > chainvar(1, 7) and r2 > Fr(107, 100), (v1, v2)
    random.seed(1)
    def rtree(n):
        par = [-1] + [random.randrange(i) for i in range(1, n)]
        ch = [[] for _ in range(n)]
        for i in range(1, n): ch[par[i]].append(i)
        def b(i): return canon(tuple(b(j) for j in ch[i]))
        return b(0)
    def cat(L):
        t = ()
        for _ in range(L - 1): t = canon((t, ()))
        return t
    rows = []
    for k in (16, 32, 64, 128):
        sk = ku = 0.0
        g = int(math.log2(k)) - 1
        pairs = [(rtree(k), rtree(k)) for _ in range(3)] if k <= 64 else []
        pairs += [(chain(k), broom(k - g, g)), (broom(k - g, g), broom(k - g, g)), (star(k - 1), broom(k - g, g)),
                  (star(k - 1), star(k - 1)), (cat(k // 2), cat(k // 2)), (star(k - 1), chain(k))]
        for S, T in pairs:
            _, v, g1, g2 = cumulants(FT(S, T))
            sk = max(sk, abs(g1)); ku = max(ku, abs(g2))
        rows.append((k, sk, ku))
    assert all(rows[i + 1][2] < rows[i][2] for i in range(3)) and rows[-1][1] < 0.05 and rows[-1][2] < 0.05, rows
    print(f"  part 3: moments by Taylor at q=1 = exact ({cnt} pairs); Var <= chains for 2<=n_S,n_T<=7;\n     Var(L_1,broom)>chains, "
          f"Var(L_2,broom(29,3)) = {float(r2):.3f} x chains;"
          "\n     random/broom/star/caterpillar pairs of size k, max|skew|, max|exc.kurt|: "
          + "; ".join(f"k={k}: {s:.3f}, {u:.3f}" for k, s, u in rows))

if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    check_part1()
    check_irwin_hall()
    check_stars_layers()
    slack_check()
    check_general()
    print("all ranklaw checks passed")
