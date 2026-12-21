"""e(St_a, L_n): integral formula, gap formula and a -> infinity asymptotics
(round 19, goal N10; notes in wip/round19/n10/n10.tex).

Notation: N = n(a+1); Delta_n = {0 < t_1 < ... < t_n < 1};
phi_n(t) = vol{0 < y_1 < ... < y_n : y_k < t_k}; B_n = ballot vectors
g in N^{n+1}, |g| = n, g_0 + ... + g_{k-1} >= k (k = 1..n).

Checks (exit status 1 on any failure):
  * e(St_a,L_n) by three independent counts: linear extensions of
    V(St_a)^op x [n] (bitmask DP over ideals), the word model with leaves
    grouped by multiplicity (multiset DP), and the gap formula
    e = sum_{(g^1..g^a) in B_n^a} prod_k multinomial(g^1_k, ..., g^a_k);
    paper values (Catalan, Kreweras, 2^a (a!)^2, 24444, 2738592, 361998432);
  * phi_n by iterated integration = (1/n!) sum_{g in B_n} multinomial(g)
    prod (t_{k+1}-t_k)^{g_k}  (lema:n10phi), and the integral formulas
    e = N! int_{Delta_n} phi_n^a = (N-1)! int_{Delta_{n-1}} phi_n(x,1)^a
    (teo:n10integral), exactly over Q;
  * n = 2: int_0^1 x^a (1-x/2)^a dx = 2^a (a!)^2/(2a+1)!;
  * the bounds of teo:n10asint, with I = (n!)^a e/N!:
    (i) a^{H_n} I <= n^{H_n} prod Gamma(1+1/j), (ii) the explicit lower bound,
    against exact values (n <= 4) and a quadrature of I for n = 3 up to
    a = 10^10; (iii) the upper bound with eta = a^{-1/(n+1)} at a = 10^8;
    the two-term expansion 1 - gamma_n a^{-1/(n(n-1))} (n = 3);
  * n = 2: the ratio to the asymptotic formula is 1 + O(1/a) (a <= 10^6);
  * informative: e(St_3,L_n) for a <= 94 satisfies a recurrence in a of order
    4 and degree 12 (mod 2^61-1) and none of order <= 3 in the tested range;
    the exponent alpha with e(St_3,L_n) ~ C 256^n n^{-alpha} (ratio method).
"""
import sys
from fractions import Fraction as Fr
from math import factorial, comb, gamma, lgamma, log, log1p, exp, cos, pi
from itertools import product
from collections import defaultdict

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


def multinom(parts):
    r = factorial(sum(parts))
    for p in parts:
        r //= factorial(p)
    return r


# ---------------------------------------------------------------- three counts
def e_poset(a, n):
    """linear extensions of V(St_a)^op x [n]: elements (x,k), x in 0..a
    (0 = root r), with (x,k) < (x,k+1) and (leaf,k) < (r,k)."""
    els = [(x, k) for x in range(a + 1) for k in range(n)]
    idx = {e: i for i, e in enumerate(els)}
    pred = [0] * len(els)
    for (x, k), i in idx.items():
        if k > 0:
            pred[i] |= 1 << idx[(x, k - 1)]
        if x == 0:
            for l in range(1, a + 1):
                pred[i] |= 1 << idx[(l, k)]
    f = {0: 1}
    for _ in range(len(els)):
        g = defaultdict(int)
        for m, v in f.items():
            for i in range(len(els)):
                if not m >> i & 1 and pred[i] & m == pred[i]:
                    g[m | 1 << i] += v
        f = g
    return sum(f.values())


def e_words(a, n):
    """word model (lema:palabras): state = (#r, multiplicities of leaf counts)."""
    cur = {(0, (a,) + (0,) * n): 1}
    for _ in range(n * (a + 1)):
        nxt = defaultdict(int)
        for (cr, mu), f in cur.items():
            for k in range(n):
                if mu[k]:
                    m = list(mu)
                    m[k] -= 1
                    m[k + 1] += 1
                    nxt[(cr, tuple(m))] += f * mu[k]
            if cr < n and mu[cr] == 0:
                nxt[(cr + 1, mu)] += f
        cur = nxt
    return sum(cur.values())


def ballot(n):
    out = []
    for g in product(range(n + 1), repeat=n + 1):
        if sum(g) == n and all(sum(g[:k]) >= k for k in range(1, n + 1)):
            out.append(g)
    return out


def e_gap(a, n):
    """gap formula: sum over B_n^a of prod_k multinomial, via the polynomial
    beta_n(x) = sum_{g in B_n} prod_k x_k^{g_k}/g_k! (x_0..x_{n-1}):
    e = sum_G prod_k G_k! [x^G] beta_n^a."""
    B = ballot(n)
    beta = defaultdict(Fr)
    for g in B:
        c = Fr(1)
        for x in g:
            c /= factorial(x)
        beta[g[:n]] += c
    P = {(0,) * n: Fr(1)}
    for _ in range(a):
        Q = defaultdict(Fr)
        for m1, c1 in P.items():
            for m2, c2 in beta.items():
                Q[tuple(x + y for x, y in zip(m1, m2))] += c1 * c2
        P = Q
    s = Fr(0)
    for m, c in P.items():
        w = c
        for x in m:
            w *= factorial(x)
        s += w
    assert s.denominator == 1
    return int(s)


# ------------------------------------------------- polynomials and integrals
def padd(p, q, s=1):
    r = defaultdict(Fr, p)
    for m, c in q.items():
        r[m] += s * c
    return {m: c for m, c in r.items() if c}


def pmul(p, q):
    r = defaultdict(Fr)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            r[tuple(x + y for x, y in zip(m1, m2))] += c1 * c2
    return {m: c for m, c in r.items() if c}


def ppow(p, a, nv):
    r = {(0,) * nv: Fr(1)}
    for _ in range(a):
        r = pmul(r, p)
    return r


def subst_int(p, v, lo, hi):
    """integrate polynomial p (dict over variable tuples) in variable v from
    lo to hi, where lo, hi are polynomials (dicts) not involving v."""
    res = {}
    for m, c in p.items():
        e = m[v]
        base = list(m)
        base[v] = 0
        mono = {tuple(base): c / (e + 1)}
        res = padd(res, pmul(mono, padd(ppow(hi, e + 1, len(m)), ppow(lo, e + 1, len(m)), -1)))
    return res


def phi_iterated(n):
    """phi_n(t) in variables (t_1..t_n, y_1..y_n): int_0^{t_1} dy_1
    int_{y_1}^{t_2} dy_2 ... int_{y_{n-1}}^{t_n} dy_n 1 (t ordered)."""
    nv = 2 * n

    def var(i):
        m = [0] * nv
        m[i] = 1
        return {tuple(m): Fr(1)}
    p = {(0,) * nv: Fr(1)}
    for k in range(n - 1, -1, -1):
        lo = var(n + k - 1) if k > 0 else {}
        p = subst_int(p, n + k, lo, var(k))
    return {m[:n]: c for m, c in p.items()}


def phi_gaps(n):
    """(1/n!) sum_{g in B_n} multinomial(g) prod_k (t_{k+1}-t_k)^{g_k}."""
    def var(i):
        m = [0] * n
        if i is not None:
            m[i] = 1
        return {tuple(m): Fr(1)}
    tt = [{}] + [var(i) for i in range(n)] + [{(0,) * n: Fr(1)}]
    tot = {}
    for g in ballot(n):
        term = {(0,) * n: Fr(multinom(g), factorial(n))}
        for k in range(n + 1):
            term = pmul(term, ppow(padd(tt[k + 1], tt[k], -1), g[k], n))
        tot = padd(tot, term)
    return tot


def int_simplex(p):
    """int over 0<t_1<...<t_n<1 of a polynomial: t^alpha -> prod_k 1/(alpha_1+..+alpha_k+k)."""
    s = Fr(0)
    for m, c in p.items():
        acc, w = 0, Fr(1)
        for k, x in enumerate(m):
            acc += x + 1
            w /= acc
        s += c * w
    return s


# ------------------------------------------------------------ asymptotics
def H(n):
    return sum(1 / j for j in range(1, n + 1))


def Kc(n):
    r = 1.0
    for j in range(1, n + 1):
        r *= gamma(1 + 1 / j) * comb(n, j) ** (-1 / j)
    return r


def Uc(n):
    r = n ** H(n)
    for j in range(1, n + 1):
        r *= gamma(1 + 1 / j)
    return r


def gc(n, j):
    cj, cj1 = comb(n, j), comb(n, j + 1)
    return gamma(2 / j) * cj1 ** (1 / (j + 1)) / (gamma(1 / j) * gamma(1 + 1 / (j + 1)) * cj ** (1 / j))


def lower(n, a):
    return 1 - sum(gc(n, j) * a ** (-1 / (j * (j + 1))) for j in range(1, n)) \
        - (H(n) + H(n) ** 2) / a - 2 ** H(n) * exp(-a / 4)


def upper_eta(n, a, eta):
    """upper bound of teo:n10asint(iii) divided by K_n (needs eta*d_1 <= 1/2)."""
    d = [n - j + 2 ** (n - j) - 1 for j in range(1, n + 1)]
    assert eta * d[0] <= 0.5 and eta <= 1
    pre = 1.0
    for j in range(1, n + 1):
        pre *= (1 - eta * d[j - 1]) ** (-1 / j)
    dl = 1 / (n * (n - 1))
    gam = gc(n, n - 1)
    c1 = n * (1 - eta * d[n - 2])            # c'_{n-1}
    k = n - 1                                 # u_{n-1} has density ~ exp(-c1 u^k)
    mom = gamma((n + 2) / k) / (gamma(1 / k) * c1 ** ((n + 1) / k))   # E'[u^{n+1}]
    slab = gam * a ** (-dl) - a ** (-(n + 1) * dl) * mom / ((n + 1) * gamma(1 + 1 / n))
    X = a ** (1 / n) * eta
    tail = Uc(n) * X ** (1 - n) * exp(-X ** n / n) / (gamma(1 + 1 / n) * n ** (1 / n))
    return pre * (1 - max(slab, 0)) + tail / Kc(n)


def ratio_exact(n, a, e):
    """a^{H_n} I_n(a) / K_n with I_n(a) = (n!)^a e / N!."""
    lr = log(e) - lgamma(n * (a + 1) + 1) + a * log(factorial(n)) + H(n) * log(a)
    return exp(lr) / Kc(n)


def gl(N):
    xs, ws = [], []
    for i in range(1, N + 1):
        x = cos(pi * (i - 0.25) / (N + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, N + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = N * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs, ws


def ratio_quad3(a, NG=20):
    """a^{H_3} I_3(a)/K_3 by Gauss-Legendre in u_j = a^{1/j} sigma_j, with
    1 - n! phi = p(sigma) = P(some #{U_i > 1-sigma_j} >= j) summed exactly."""
    n = 3
    bad = []
    for g in product(range(n + 1), repeat=n):       # shell counts m_1..m_n
        if sum(g) <= n and any(sum(g[:j]) >= j for j in range(1, n + 1)):
            bad.append((multinom(list(g) + [n - sum(g)]), g, n - sum(g)))

    def p_of(s):
        w = [s[0], s[1] - s[0], s[2] - s[1]]
        r = 1 - s[2]
        tot = 0.0
        for c, m, k in bad:
            t = c * r ** k
            for wj, mj in zip(w, m):
                t *= wj ** mj
            tot += t
        return tot
    X, W = gl(NG)
    c = [comb(n, j) for j in (1, 2, 3)]
    U = [(38 / c[j]) ** (1 / (j + 1)) for j in range(3)]
    sc = [a ** (-1 / j) for j in (1, 2, 3)]

    def integ(f, lo, hi, brk):
        pts = [lo] + sorted(b for b in brk if lo < b < hi) + [hi]
        s = 0.0
        for A, B in zip(pts, pts[1:]):
            h, m = (B - A) / 2, (A + B) / 2
            s += sum(w * f(m + h * x) for x, w in zip(X, W)) * h
        return s

    def f3(u3):
        def f2(u2):
            def f1(u1):
                p = p_of((u1 * sc[0], u2 * sc[1], u3 * sc[2]))
                return exp(a * log1p(-p)) if p < 1 else 0.0
            return integ(f1, 0, min(U[0], u2 * sc[1] / sc[0]), [])
        return integ(f2, 0, min(U[1], u3 * sc[2] / sc[1]), [U[0] * sc[0] / sc[1]])
    return integ(f3, 0, min(U[2], 1 / sc[2]), [U[1] * sc[1] / sc[2]]) / Kc(n)


# ---------------------------------------------------------------- main
def main():
    # 1. three independent counts and paper values
    for n in range(1, 5):
        for a in range(0, 5):
            if (a + 1) * n <= 16:
                ep = e_poset(a, n)
                check(ep == e_words(a, n), f"poset vs words a={a} n={n}")
                if a <= 4 and n <= 4 and (a <= 3 or n <= 3):
                    check(ep == e_gap(a, n), f"poset vs gaps a={a} n={n}")
    check([e_words(1, n) for n in range(1, 9)] == [comb(2 * n, n) // (n + 1) for n in range(1, 9)], "Catalan")
    check([e_words(2, n) for n in range(1, 8)] ==
          [4 ** n * factorial(3 * n) // (factorial(n + 1) * factorial(2 * n + 1)) for n in range(1, 8)], "Kreweras")
    check(all(e_words(a, 2) == 2 ** a * factorial(a) ** 2 for a in range(0, 25)), "2^a (a!)^2")
    check([e_words(3, n) for n in (3, 4, 5)] == [24444, 2738592, 361998432], "paper values St_3")
    check(all(e_gap(a, 3) == e_words(a, 3) for a in range(5, 8)), "gap formula n=3, a<=7")

    # 2. phi_n and the integral formulas, exactly
    for n in range(1, 5):
        ph = phi_iterated(n)
        check(ph == phi_gaps(n), f"lema:n10phi n={n}")
        for a in range(0, 5 if n <= 3 else 3):
            N = n * (a + 1)
            e = e_words(a, n)
            I = int_simplex(ppow(ph, a, n))
            check(factorial(N) * I == e, f"teo:n10integral a={a} n={n}")
            if n >= 2:   # homogeneous version: t_n = 1
                ps = defaultdict(Fr)
                for m, c in ppow(ph, a, n).items():
                    ps[m[:-1]] += c
                check(factorial(N - 1) * int_simplex(ps) == e, f"homogeneous a={a} n={n}")
    for a in range(0, 12):   # n = 2: int_0^1 x^a (1-x/2)^a
        s = sum(Fr(comb(a, k) * (-1) ** k, 2 ** k * (a + k + 1)) for k in range(a + 1))
        check(s == Fr(2 ** a * factorial(a) ** 2, factorial(2 * a + 1)), f"n=2 integral a={a}")

    # 3. asymptotics: bounds (i), (ii) on exact values
    tab = {2: range(1, 61), 3: range(1, 61), 4: range(1, 26)}
    last = {}
    for n, rng in tab.items():
        prev = 0
        for a in rng:
            r = ratio_exact(n, a, e_words(a, n))
            check(r * Kc(n) <= Uc(n), f"(i) n={n} a={a}")
            check(r >= lower(n, a), f"(ii) n={n} a={a}")
            check(r > prev, f"ratio increasing n={n} a={a}")
            prev = r
        last[n] = r
    for a in (10, 100, 1000, 10 ** 4, 10 ** 6):   # n = 2: exact formula
        le = a * log(2) + 2 * lgamma(a + 1)
        r = exp(le - lgamma(2 * a + 3) + a * log(2) + 1.5 * log(a)) / Kc(2)
        check(abs(r - 1) <= 2 / a, f"n=2 ratio a={a}")
    # quadrature for n = 3 (agrees with the exact value at a = 100)
    rq = ratio_quad3(100)
    check(abs(rq - ratio_exact(3, 100, e_words(100, 3))) < 1e-7, "quadrature vs exact a=100")
    g3 = gc(3, 2)
    qv = {}
    for a in (10 ** 6, 10 ** 8, 10 ** 10):
        r = ratio_quad3(a)
        qv[a] = r
        check(lower(3, a) <= r <= Uc(3) / Kc(3), f"(i)-(ii) quadrature a={a}")
        check(abs(r - (1 - g3 * a ** (-1 / 6))) <= a ** (-1 / 4), f"two-term n=3 a={a}")
    a = 10 ** 8
    check(qv[a] <= upper_eta(3, a, a ** (-1 / 4)), "(iii) upper bound n=3 a=1e8")

    # 4. informative: P-recurrence for n = 3, exponent for a = 3
    P = (1 << 61) - 1
    A = 95
    vm = [e_words(a, 3) % P for a in range(A)]

    def rank(M):
        M = [r[:] for r in M]
        rk = 0
        for c in range(len(M[0])):
            p = next((i for i in range(rk, len(M)) if M[i][c]), None)
            if p is None:
                continue
            M[rk], M[p] = M[p], M[rk]
            inv = pow(M[rk][c], P - 2, P)
            M[rk] = [x * inv % P for x in M[rk]]
            for i in range(rk + 1, len(M)):
                if M[i][c]:
                    f = M[i][c]
                    M[i] = [(x - f * y) % P for x, y in zip(M[i], M[rk])]
            rk += 1
        return rk

    def nullity(order, deg):
        eqs = [[pow(a, d, P) * vm[a - i] % P for i in range(order + 1) for d in range(deg + 1)]
               for a in range(order, A)]
        return (order + 1) * (deg + 1) - rank(eqs)
    check(nullity(4, 12) == 1, "n=3: recurrence of order 4, degree 12")
    check(nullity(4, 11) == 0 and nullity(3, 18) == 0 and nullity(2, 24) == 0 and nullity(1, 40) == 0,
          "n=3: no smaller recurrence in the tested range")
    Nn = 45
    f = {(0, 0, 0, 0): 1}
    for t in range(1, 4 * Nn + 1):
        for x3 in range(Nn + 1):
            for x2 in range(x3 + 1):
                for x1 in range(x2 + 1):
                    c = t - x1 - x2 - x3
                    if c < 0 or c > x1:
                        continue
                    x = (x1, x2, x3)
                    v = f.get((c - 1,) + x, 0) if c > 0 else 0
                    for i in range(3):
                        if x[i] > c:
                            y = list(x)
                            y[i] -= 1
                            v += f.get((c,) + tuple(sorted(y)), 0)
                    f[(c,) + x] = v
    es = [f[(n, n, n, n)] for n in range(1, Nn + 1)]
    check(es[:5] == [e_words(3, n) for n in range(1, 6)], "St_3 DP")
    loc = {n: -log(es[n] / es[n - 1] / 256) / log(1 + 1 / n) for n in range(2, Nn)}
    m = Nn - 1
    alpha = (m * loc[m] - (m - 6) * loc[m - 6]) / 6
    check(3.2 < alpha < 3.45, "exponent a=3")

    print("K_n:", [round(Kc(n), 6) for n in range(1, 6)], " gamma_n:", [round(gc(n, n - 1), 4) for n in range(2, 6)])
    print("a^H I/K: n=2 a=60 %.4f, n=3 a=60 %.4f (a=1e10 %.4f), n=4 a=25 %.4f"
          % (last[2], last[3], qv[10 ** 10], last[4]))
    print("e(St_3,L_n) ~ C 256^n n^-alpha, alpha ~ %.3f (n <= %d)" % (alpha, Nn))
    if FAIL:
        print(len(FAIL), "checks FAILED")
        sys.exit(1)
    print("all chains3 checks passed")


if __name__ == "__main__":
    main()
