"""Eventual unimodality of the rank polynomial F_{S,L_n}: goal N3 (wip/round20/n3/n3.tex).

Notation as in II-sec:n2ley: p = n_S, sigma a linear extension (BFS labels, natural),
e_sigma = (p/2) des sigma - maj sigma = comaj sigma - p des sigma / 2, c(S) = mean of e_sigma,
F_{S,L_n} = sum_sigma q^{comaj sigma} [n - des sigma + p choose p]_q,
a_N(k) = [q^k][N+p choose p]_q, D_N(t) = a_N(k) - a_N(k-1) with k = pN/2 + 1/2 + t, and
Delta F(k) = sum_sigma D_{n - des sigma}(t - e_sigma) with t = k - 1/2 - pn/2.
P*(m) = #partitions of m into parts 2..p; (1-q)[N+p choose p]_q = prod_i (1-q^{N+i}) / prod_{i=2}^p (1-q^i).

Default run (< 1 min, stdlib only, exit code 1 on failure; ends "all unimodal checks passed"):
 1. P-partition expansion = q-recursion (trees <= 6 vertices, n <= 5).
 2. Census: trees <= 8 vertices, 1 <= n <= 30: exactly 15 non-unimodal F_{S,L_n}, all n in {2,4}.
 3. n3:amplitud: spread(e) <= 1  =>  unimodal (n <= 30); every tree with p <= 4 has spread <= 1.
 4. n3:local: P* = Q + E (Q polynomial, deg E <= floor(p/2)-1) per residue mod lcm(2..p);
    D_N antisymmetric; N^{3-p} D_N(t) -> -gamma_p t / p!, gamma_p = 2(f_{p-2}(p/2-1) - f_{p-2}(p/2)).
 5. n3:certificado: explicit n_0(S) (exact rational arithmetic) for every tree with p = 5, 6
    (p = 7, 8 with --full, ~75 s), and window check of every n < n_0(S): unimodal unless in 2.
 6. n3:moda: |mode - pn/2 - c(S)| < 1 for n >= n_0(S) (checked at n = n_0 .. n_0 + 3, p = 5, 6).
 7. n3:lc: c_{pn-1}^2 < c_{pn} c_{pn-2} always (p >= 2, n >= 2); for p >= 5 at n = 100, 200 the
    log-concavity failures lie within K(S) of the ends and are those of the stable sequences.
 8. n3:tallo: F_{S,C_1^k[X]} = sum_U q^{k|U|} F_{S-U,L_{k-1}} prod_c F_{U_c,X} (exact, small);
    (L_2, C_1^k[St_4]) non-unimodal for 3 <= k <= 60 with a k-independent top tail; the tail valley
    of (L_5, C_1^k[St_14]) (k = 45, 80); maxima within 1 of pk/2 + c_X(S) (teo:n3tallos), k = 100.
"""
import sys, time
from fractions import Fraction as Fr
from math import lcm, comb, factorial
from functools import lru_cache
from collections import Counter

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from shuffle_ranklaw import trees, nv, chain, F, linexts, des_maj

FAIL = []
def check(cond, msg):
    if not cond:
        FAIL.append(msg); print("FAIL:", msg)

# ---------------------------------------------------------------- basic objects
@lru_cache(None)
def gb(M, p):
    """[M choose p]_q as a tuple."""
    if p < 0 or p > M: return ()
    a = [1]
    for i in range(1, p + 1):
        e = M - p + i; b = a + [0] * e
        for j in range(len(a)): b[j + e] -= a[j]
        for j in range(i, len(b)): b[j] += b[j - i]
        while b and b[-1] == 0: b.pop()
        a = b
    return tuple(a)

@lru_cache(None)
def classes(S):
    """p and Counter{(des, comaj): multiplicity} over linear extensions."""
    exts, par, dep = linexts(S); p = len(par); C = Counter()
    for s in exts:
        d, mj = des_maj(s); C[(d, p * d - mj)] += 1
    return p, C

def evals(S):
    p, C = classes(S); h = Fr(p, 2)
    return [(d, c, m, Fr(c) - h * d) for (d, c), m in C.items()]

def cS(S):
    E = evals(S); return sum(m * e for d, c, m, e in E) / sum(m for d, c, m, e in E)

def spread(S):
    es = [e for *_, e in evals(S)]; return max(es) - min(es)

def Fn(S, n):
    p, C = classes(S); r = [0] * (p * n + 1)
    for (d, c), m in C.items():
        if n - d >= 0:
            for i, x in enumerate(gb(n - d + p, p)): r[i + c] += m * x
    return r

def unimodal(a):
    i = 0
    while i + 1 < len(a) and a[i + 1] >= a[i]: i += 1
    while i + 1 < len(a) and a[i + 1] <= a[i]: i += 1
    return i == len(a) - 1

# ---------------------------------------------------------------- 1, 2, 3
KNOWN = 15
def check_census():
    for p in range(1, 7):
        for S in trees(p):
            for n in range(1, 6):
                check(tuple(Fn(S, n)) == F(S, chain(n)), f"P-partition expansion {S} {n}")
    bad = []
    for p in range(1, 9):
        for S in trees(p):
            for n in range(1, 31):
                if not unimodal(Fn(S, n)): bad.append((p, n, S))
    check(len(bad) == KNOWN and {n for _, n, _ in bad} == {2, 4}, f"census {len(bad)}")
    for p, n, S in bad:                                   # second method: the q-recursion
        check(not unimodal(F(S, chain(n))) and tuple(Fn(S, n)) == F(S, chain(n)), f"census twice {S} {n}")
    by = Counter((p, n) for p, n, _ in bad)
    print(f"  census (trees <= 8 vertices, n <= 30): {len(bad)} non-unimodal, by (p,n): {dict(sorted(by.items()))}")
    small = Counter(); tot = Counter()
    for p in range(1, 9):
        for S in trees(p):
            tot[p] += 1
            if spread(S) <= 1:
                small[p] += 1
                check(all(unimodal(Fn(S, n)) for n in range(1, 31)), f"spread<=1 unimodal {S}")
            if p <= 4: check(spread(S) <= 1, f"spread p<=4 {S}")
    print("  spread(e) <= 1 (unimodal for all n by n3:amplitud), per p:",
          ", ".join(f"{p}: {small[p]}/{tot[p]}" for p in range(1, 9)))
    return bad

# ---------------------------------------------------------------- 4: quasi-polynomial structure
_PS = {}
def pstar(p, M):
    """[P*(0), ..., P*(M')] with M' >= M (cached, grown by doubling)."""
    a = _PS.get(p)
    if a is None or len(a) <= M:
        M2 = max(M, 2 * len(a) if a else 64); a = [0] * (M2 + 1); a[0] = 1
        for i in range(2, p + 1):
            for m in range(i, M2 + 1): a[m] += a[m - i]
        _PS[p] = a
    return a

def interp(xs, ys):
    n = len(xs); A = [[Fr(x) ** k for k in range(n)] + [Fr(y)] for x, y in zip(xs, ys)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]

def peval(P, x):
    r = Fr(0)
    for c in reversed(P): r = r * x + c
    return r

@lru_cache(None)
def quasi(p):
    """P*(m) = Q(m) + E(m) for m >= 0; returns Q (coefficients) and eps with
    |E(m)| <= sum_i eps_i m^i, deg E <= floor(p/2) - 1."""
    L = lcm(*range(2, p + 1)); D = p - 2; T = pstar(p, L * (D + 3) + 1); Ps = []
    for r in range(L):
        xs = [r + i * L for i in range(D + 1)]
        P = interp(xs, [T[x] for x in xs])
        for i in (D + 1, D + 2): check(peval(P, r + i * L) == T[r + i * L], f"quasi {p} {r}")
        Ps.append(P)
    Q = [sum(P[i] for P in Ps) / L for i in range(D + 1)]
    d = p // 2 - 1; eps = [Fr(0)] * (D + 1)
    for P in Ps:
        for i in range(D + 1):
            v = abs(P[i] - Q[i]); eps[i] = max(eps[i], v)
            if i > d: check(v == 0, f"deg E {p}")
    check(Q[-1] == Fr(1, factorial(p - 2) * factorial(p)), f"lead Q {p}")
    return tuple(Q), tuple(eps[:d + 1])

@lru_cache(None)
def subsets(p):
    """Counter{(|I|, sum I): number of I subset [p]}."""
    C = Counter({(0, 0): 1})
    for i in range(1, p + 1):
        C2 = Counter(C)
        for (j, s), m in C.items(): C2[(j + 1, s + i)] += m
        C = C2
    return dict(C)

def DA(p, N, k):
    """a_N(k) - a_N(k-1) by inclusion-exclusion over P*."""
    if N < 0: return 0
    T = pstar(p, max(0, p * N + p * p + 4)); tot = 0
    for (j, s), cnt in subsets(p).items():
        m = k - j * N - s
        if m >= 0: tot += (-1) ** j * cnt * T[m]
    return tot

def ih_pdf(p, x):
    x = Fr(x)
    return sum((-1) ** j * comb(p, j) * (x - j) ** (p - 1) for j in range(p + 1) if j <= x) / factorial(p - 1) if 0 <= x <= p else Fr(0)

def gamma(p):
    return 2 * (ih_pdf(p - 2, Fr(p, 2) - 1) - ih_pdf(p - 2, Fr(p, 2)))

def check_local():
    for p in range(2, 7):
        g = gb(30 + p, p)
        check(all(DA(p, 30, k) == g[k] - (g[k - 1] if k else 0) for k in range(len(g))), f"DA {p}")
    rows = []
    for p in range(3, 9):
        Q, eps = quasi(p)
        g = gamma(p); check(g > 0, f"gamma {p}")
        N = 4000 if p <= 6 else 1500; worst = 0
        for par in (0, 1):
            NN = N + par; c = Fr(p * NN, 2)
            for u in range(-3, 4):
                t = u + (Fr(1, 2) - c) % 1
                k = int(c + Fr(1, 2) + t)
                v = DA(p, NN, k); w = DA(p, NN, int(p * NN + 1 - k))
                check(v == -w, f"antisym {p}")
                if t: worst = max(worst, abs(float(Fr(v, NN ** (p - 3)) / t) * factorial(p) + float(g)))
        rows.append(f"p={p}: gamma={g} ({float(g):.4f}), |N^(3-p) p! D/t + gamma| <= {worst:.3f}, deg E <= {p//2-1}")
    print("  local profile of [N+p choose p]_q (N ~ 4000 / 1500):\n    " + "\n    ".join(rows))

# ---------------------------------------------------------------- 5: certificate
def padd(a, b):
    r = [Fr(0)] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += x
    return r
def pmulp(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def compose(P, A, B):
    """P(A n + B) as a polynomial in n."""
    r = [Fr(0)]
    for c in reversed(P): r = padd(pmulp(r, [Fr(B), Fr(A)]), [c])
    return r

def first_good(H):
    """least integer a >= 0 such that H(a + x) has nonnegative coefficients and H(a) > 0."""
    ok = lambda a: (lambda S: S[0] > 0 and all(c >= 0 for c in S))(compose(H, 1, a))
    if ok(0): return 0
    hi = 1
    while not ok(hi): hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid
    return hi

def certificate(S):
    """n_0 such that for n >= n_0 and every lattice t in the window with |t - c(S)| >= 1/2,
    sign Delta F = sign(c(S) - t) (rigorous: main polynomial minus error polynomial > 0)."""
    p, C = classes(S); Q, eps = quasi(p); h = Fr(p, 2)
    E = evals(S); es = [e for *_, e in E]; emin, emax = min(es), max(es); c0 = cS(S)
    W = {}                                   # W[j][hh] = sum mult*cnt over comaj - j des + s = hh
    for (d, c), m in C.items():
        for (j, s), cnt in subsets(p).items():
            W.setdefault(j, Counter())[c - j * d + s] += m * cnt
    n0 = 1
    for rho in (0, 1):
        off = (Fr(1, 2) - p * rho * Fr(1, 2)) % 1
        t = emin + (off - emin) % 1
        if t == emin: t += 1
        while t < emax:
            if abs(t - c0) < Fr(1, 2): t += 1; continue
            sg = 1 if t < c0 else -1
            G = [Fr(0)]; B = [Fr(0)]; nval = 0
            for j, Wj in W.items():
                A = h - j
                for hh, w in Wj.items():
                    beta = Fr(1, 2) + t - hh          # m_I = A n + beta
                    if 2 * j < p:
                        G = padd(G, [(-1) ** j * w * x for x in compose(Q, A, beta)])
                        B = padd(B, [w * x for x in compose(eps, A, beta)])
                        nval = max(nval, -beta / A)
                    elif 2 * j == p:
                        if beta >= 0: G = padd(G, [Fr((-1) ** j * w * pstar(p, 400)[int(beta)])])
                    else:
                        nval = max(nval, beta / (-A) + Fr(1, 10 ** 6))
            H = padd([sg * x for x in G], [-x for x in B])
            while len(H) > 1 and H[-1] == 0: H.pop()
            check(H[-1] > 0 and len(H) == p - 2, f"certificate leading term {S} {t}")
            n0 = max(n0, first_good(H), int(nval) + 1)
            t += 1
    return n0

def window_unimodal(S, n):
    """Delta F on the window min e <= t <= max e (prop:n2ventana handles the rest)."""
    p, C = classes(S); E = evals(S); es = [e for *_, e in E]
    lo = int(Fr(p * n, 2) + min(es)) - 1; hi = int(Fr(p * n, 2) + max(es)) + 3
    seq = []
    for k in range(lo, hi):
        seq.append(sum(m * DA(p, n - d, k - c) for (d, c), m in C.items()))
    nz = [x for x in seq if x]
    return all(not (a < 0 < b) for a, b in zip(nz, nz[1:]))

def mode_ok(S, n):
    a = Fn(S, n); M = max(a); p = nv(S)
    return all(abs(k - Fr(p * n, 2) - cS(S)) < 1 for k in range(len(a)) if a[k] == M)

def check_certificate(ps, bad):
    badset = {(n, S) for _, n, S in bad}
    for p in ps:
        t0 = time.time(); n0s = {}
        for S in trees(p):
            n0 = certificate(S); n0s[S] = n0
            for n in range(31, n0):
                check(window_unimodal(S, n), f"window {S} {n}")
            for n in range(1, min(n0, 31)):
                check(unimodal(Fn(S, n)) == ((n, S) not in badset), f"small n {S} {n}")
            for n in range(max(n0, 40), max(n0, 40) + 4):
                check(mode_ok(S, n), f"mode {S} {n}")
        worst = max(n0s.values()); arg = max(n0s, key=n0s.get)
        print(f"  p={p}: certified n_0(S) <= {worst} for all {len(n0s)} trees (max at {arg}); "
              f"median {sorted(n0s.values())[len(n0s)//2]}; n < n_0 checked exactly; "
              f"every maximiser within 1 of pn/2+c(S) for 4 values n >= max(n_0,40)  [{time.time()-t0:.1f}s]")

# ---------------------------------------------------------------- 7: log-concavity
def lc_fail(a, lo=1, hi=None):
    hi = len(a) - 1 if hi is None else hi
    return [k for k in range(lo, hi) if a[k] * a[k] < a[k - 1] * a[k + 1]]

def stable_seq(S, K, top):
    """c_k for k <= K (bottom) or c_{pn-k} (top) with n = K + 2 (stable range)."""
    a = Fn(S, K + 2)
    return a[:K + 2] if not top else a[::-1][:K + 2]

def check_lc():
    for p in range(2, 9):
        for S in trees(p):
            for n in range(2, 13):
                a = Fn(S, n); check(a[-2] ** 2 < a[-1] * a[-3], f"top LC {S} {n}")
    rows = []
    for p in range(5, 9):
        Kmax = 0
        for S in trees(p):
            n1, n2 = 100, 200
            f1 = lc_fail(Fn(S, n1)); f2 = lc_fail(Fn(S, n2))
            K = max([min(k, p * n1 - k) for k in f1] + [0]); Kmax = max(Kmax, K)
            b1 = [k for k in f1 if k < n1 * p // 2]; t1 = sorted(p * n1 - k for k in f1 if k > n1 * p // 2)
            b2 = [k for k in f2 if k < n2 * p // 2]; t2 = sorted(p * n2 - k for k in f2 if k > n2 * p // 2)
            check(K < n1 - 2 and b1 == b2 and t1 == t2, f"LC ends {S}")
            check(b1 == lc_fail(stable_seq(S, n1, False), 1, n1 - 1), f"LC bottom stable {S}")
            check(t1 == lc_fail(stable_seq(S, n1, True), 1, n1 - 1), f"LC top stable {S}")
        rows.append(f"p={p}: K <= {Kmax}")
    cen = sum(1 for p in range(2, 5) for S in trees(p) if any(abs(k - p * 50) < 10 for k in lc_fail(Fn(S, 100))))
    print("  log-concavity: never (top: 1, 1, 1 + #children of root); n = 100, 200: failures only within K of the ends,"
          f" equal to those of the stable sequences: {', '.join(rows)}; p <= 4: {cen} trees fail near the centre")

# ---------------------------------------------------------------- 8: growing stems
def stem(k, X):
    for _ in range(k): X = (X,)
    return X

def upsets(S):
    """Up-sets U of V(S) (BFS indices) as frozensets."""
    exts, par, dep = linexts(S); p = len(par); out = []
    for mask in range(1 << p):
        U = {v for v in range(p) if mask >> v & 1}
        if all((par[v] < 0) or (par[v] not in U) or (v in U) for v in range(p)): out.append(frozenset(U))
    return out, par

def subtree(S, root, keep, par):
    """the tree induced on keep (closed under parent within keep), rooted at root, as a tuple."""
    kids = {v: [] for v in keep}
    for v in keep:
        if par[v] in keep: kids[par[v]].append(v)
    def build(v): return tuple(sorted(build(w) for w in kids[v]))
    return build(root)

def pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r

def stem_formula(S, X, k):
    p = nv(S); out, par = upsets(S); tot = [0] * (p * (k + nv(X)) + 1)
    for U in out:
        D = set(range(p)) - U
        a = list(Fn(subtree(S, 0, D, par), k - 1)) if D else [1]
        for r in U:
            if par[r] < 0 or par[r] not in U:
                a = pm(a, list(F(subtree(S, r, U, par), X)))
        for i, x in enumerate(a): tot[i + k * len(U)] += x
    return tot

def check_stems():
    cnt = 0
    for p in range(1, 5):
        for S in trees(p):
            for X in [()] + trees(2) + trees(3):
                for k in range(1, 5):
                    check(stem_formula(S, X, k) == list(F(S, stem(k, X))), f"stem formula {S} {X} {k}"); cnt += 1
    St4 = ((), (), (), ()); tails = set()
    for k in range(3, 61):
        a = F(chain(2), stem(k, St4)); check(not unimodal(a), f"L2 St4 {k}"); tails.add(tuple(a[::-1][:9]))
    check(len(tails) == 1, "stable tail")
    tail = list(tails.pop())
    check(F(chain(2), St4)[::-1][:9] == (1, 4, 10, 16, 19, 17, 14, 10, 5), "F_{L_2,St_4}")
    St14 = tuple(() for _ in range(14)); T14 = None
    for k in (45, 80):
        a = F(chain(5), stem(k, St14)); check(not unimodal(a), f"L5 St14 {k}")
        t = a[::-1][39:45]; check(T14 is None or t == T14, "L5 St14 tail"); T14 = t
    check(tuple(stem_formula(chain(5), St14, 45)[::-1][39:45]) == T14, "L5 St14 by n3:tallo")
    check(T14 == (5572187416, 5559763565, 5546706173, 5544466536, 5560683494, T14[5]) and T14[5] > T14[3], "L5 St14 values")
    for S, X in [(chain(5), ()), (((), (), (), ()), ((), ())), ((((), ()), ()), (((),), ())), (((), (), (), (), ()), ((), ()))]:
        p = nv(S); a = F(S, stem(100, X)); M = max(a); c = cX(S, X)
        check(all(abs(m - Fr(p * 100, 2) - c) < 1 for m in range(len(a)) if a[m] == M), f"c_X {S} {X}")
    print(f"  stems: formula n3:tallo checked on {cnt} triples; (L_2, C_1^k[St_4]) non-unimodal for 3 <= k <= 60,"
          f" top tail {tail}; (L_5, C_1^k[St_14]) non-unimodal (k = 45, 80), tail_39..44 = {list(T14)};"
          "\n    mode within 1 of pk/2 + c_X(S) for 4 pairs at k = 100")

def ih_dpdf(p, x):
    x = Fr(x)
    return sum((-1) ** j * comb(p, j) * (x - j) ** (p - 2) for j in range(p + 1) if j <= x) / factorial(p - 2)

def cX(S, X):
    """c_X(S) of teo:n3tallos."""
    p = nv(S); out, par = upsets(S); tot = Fr(0)
    for U in out:
        if len(U) != 1: continue
        D = set(range(p)) - U; l = next(iter(U))
        tot += sum(F((), X)) * len(linexts(subtree(S, 0, D, par))[0]) * ih_dpdf(p - 1, Fr(p - 2, 2)) / factorial(p - 1)
    return cS(S) - Fr(p, 2) + factorial(p) * tot / (gamma(p) * len(linexts(S)[0]))

if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    full = '--full' in sys.argv
    t0 = time.time()
    bad = check_census()
    check_local()
    check_certificate([5, 6, 7, 8] if full else [5, 6], bad)
    check_lc()
    check_stems()
    print(f"  [{time.time()-t0:.1f}s]")
    if FAIL: print(f"{len(FAIL)} failures"); sys.exit(1)
    print("all unimodal checks passed")
