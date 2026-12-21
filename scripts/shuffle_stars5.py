"""(St_2, St_b) is Sperner for every b: the cascade for D^b = (B_2 + top)^b
(wip/round16/st2/st2.tex; companion of scripts/shuffle_stars4.py and scripts/shuffle_stars3.py).

Stdlib only.  Notation of the paper (sec:estrellasestrellas): D = B_2 + top = {0, 1, 2, 12, T}
with ranks 0,1,1,2,3; delta_i = |D^b_i| = [q^i](1 + 2q + q^2 + q^3)^b; beta_i = C(2b, i);
p_b = first largest level of D^b; P_b = B_2^b x {0} u D^b x {1}; Delta(b,e) = order-matching of
P_b from level e to e+1; H2(b,e) = injection D^b_{e-1} -> D^b_e along covers whose images all
contain T.  Types: (n0, n1, n2, n3) = numbers of coordinates equal to 0, a singleton, 12, T
(orbits of the hyperoctahedral group Z_2 wr S_b, orbit size multinomial * 2^n1).
The cascade condition at (b,e) is
   (*)  e >= b+4  and  (delta_e - delta_{e-1}) mu0 mu1 >= 2 delta_e,  mu0 = e-1-b, mu1 = e-b-3.

Default run (about 10 s, exit code 1 on any failure; prints "all star5 checks passed"):
  1. the bases of corol:Dab(iii): D^b log-concave exactly for b >= 3 (b <= 60), and the
     normalized matching property of D^b for b <= 6 (exact weighted max-flow on types);
  2. lema:estratosD by brute force on D^b, b <= 5;
  3. the construction of teo:cascadaD on types (invariant normalized flow from an exact max-flow,
     then the strata corrections, exact rationals) at every top value for the b listed: all
     outputs 1, all loads <= 1; and at (b,e) = (40,56), where (*) fails, the stratum-2 bound
     r + 2/(mu0 mu1) exceeds 1;
  4. exact rank numbers for b <= B1 (B1 = 2000): p_b = floor((7b+1)/5) for 3 <= b <= B1, and
     (*) at the top values p_{b-1} < e <= p_b: it fails for some top value exactly for the b
     printed (last b = 87) and holds at all of them for 88 <= b <= B1;
  5. lema:analiticaD: the decimal constants as rational upper bounds in exact arithmetic
     (Fractions; sqrt, pi, cos(1/2), exp bounded rigorously); then, in floating point, the moments, the trigonometric identity for |f(e^{it})|^2, the constants
     c0, M, K4, the explicit error E(b) and the bound slack >= 0.117/b for b >= 1000 (the
     terms are checked to be decreasing), the integral formula by quadrature (b = 30, 200), and
     the bound |N(s) - (s + 47/130)| <= E(b) against the exact values for 1000 <= b <= B1;
  6. the computed base: Delta(8,e) for 8 <= e <= 11 and Delta at the top values for
     9 <= b <= 87 (hyperoctahedral flows of scripts/shuffle_stars4.py); H2 at the top values for
     88 <= b <= 92 by direct max-flow (agrees with the cascade).
Flags: --big  (B1 = 4000; section 3 for more b; section 6 H2 for 88 <= b <= 110; about 45 s).
"""
import math
import os
import sys
import time
from fractions import Fraction as Fr
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_stars2 import Dinic, deficiency  # noqa: E402
from shuffle_stars4 import DD, Da_types, Da_up, nm_levels, log_concave, ppow  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


def multi(ns):
    r = factorial(sum(ns))
    for n in ns:
        r //= factorial(n)
    return r


def first_max(p):
    return max(range(len(p)), key=lambda k: (p[k], -k))


# ------------------------------------------------------------- types of D^b ---

def level_types(b, d):
    """Types (n0, n1, n2, n3) of D^b with n1 + 2 n2 + 3 n3 = d, with orbit sizes."""
    out = {}
    for n3 in range(min(b, d // 3) + 1):
        for n2 in range(min(b - n3, (d - 3 * n3) // 2) + 1):
            n1 = d - 3 * n3 - 2 * n2
            if n1 + n2 + n3 <= b:
                t = (b - n1 - n2 - n3, n1, n2, n3)
                out[t] = multi(t) * 2 ** n1
    return out


def ups(t):
    out = []
    for i in range(3):
        if t[i]:
            u = list(t); u[i] -= 1; u[i + 1] += 1
            out.append(tuple(u))
    return out


def type_flow(src, tgt):
    """Exact max-flow of the transportation problem src -> tgt along ups; returns
    (value, {(s, t): flow})."""
    pos = {}
    for k in src:
        pos[("s", k)] = len(pos)
    for k in tgt:
        pos[("t", k)] = len(pos)
    s, t = len(pos), len(pos) + 1
    D = Dinic(len(pos) + 2)
    big = sum(src.values()) + 1
    arcs = []
    for k, w in src.items():
        D.add(s, pos[("s", k)], w)
        for k2 in ups(k):
            if k2 in tgt:
                u = pos[("s", k)]
                D.add(u, pos[("t", k2)], big)
                arcs.append((k, k2, u, len(D.g[u]) - 1))
    for k, w in tgt.items():
        D.add(pos[("t", k)], t, w)
    val = D.maxflow(s, t)
    F = {}
    for k, k2, u, i in arcs:
        v, c, rev = D.g[u][i]
        F[(k, k2)] = D.g[v][rev][1]          # flow = capacity of the reverse arc
    return val, F


# -------------------------------------------------- 3. the cascade on types ---

def cascade_types(b, e):
    """The construction of teo:cascadaD with an invariant normalized flow; returns
    (ok, max load, (*) holds)."""
    A = level_types(b, e - 1)
    B = level_types(b, e)
    dA, dB = sum(A.values()), sum(B.values())
    val, F = type_flow({t: w * dB for t, w in A.items()}, {t: w * dA for t, w in B.items()})
    ok = val == dA * dB                      # saturating: a normalized flow exists
    r = Fr(dA, dB)
    mu0, mu1 = e - 1 - b, e - b - 3
    star = e >= b + 4 and (dB - dA) * mu0 * mu1 >= 2 * dB
    # element-level quantities of the invariant flow: from y in O to the orbit O' in total
    # F/(dB |O|); load at x in O' from the orbit O: F/(dB |O'|)
    load_g = {t: Fr(0) for t in B}
    J = {t: Fr(0) for t in B}
    for (s, t), f in F.items():
        load_g[t] += Fr(f, dB * B[t])
        if s[3] == 1 and t[3] == 1:
            J[t] += Fr(f, dB * B[t])
    ok &= all(v == r for v in load_g.values())
    lam = {}
    for t in B:
        if t[3] == 1:
            m = t[2] + 1                      # n_12 of the owner
            lam[t] = max(Fr(0), 1 - (1 - Fr(1, m)) / J[t]) if J[t] else Fr(0)
            ok &= lam[t] <= Fr(1, m) <= Fr(1, mu0)
    rho = {s: Fr(0) for s in A if s[3] == 1}
    for (s, t), f in F.items():
        if s[3] == 1 and t[3] == 1:
            rho[s] += lam[t] * Fr(f, dB * A[s])
    ok &= all(v <= Fr(1, mu0) for v in rho.values())
    ok &= all(s[2] >= 1 for s in A if s[3] <= 1)          # n_12 >= mu0, mu1 >= 1
    worst = Fr(0)
    for t in B:
        k = t[3]
        if k == 0:
            continue                          # not a target
        if k == 1:
            own = (t[0], t[1], t[2] + 1, 0)
            ok &= own in A
            load = Fr(1, t[2] + 1) + (1 - lam[t]) * J[t]
        elif k == 2:
            y = (t[0], t[1], t[2] + 1, 1)     # its two stratum-1 lower covers
            load = r + (2 * rho[y] / (t[2] + 1) if y in rho else 0)
        else:
            load = r
        worst = max(worst, load)
    ok &= worst <= 1
    return ok, worst, star, r + Fr(2, mu0 * mu1)


# ------------------------------------------------ 5. the analytic lemma ---

TAU = Fr(47, 130)
EXP = dict(m2=Fr(26, 25), m3=Fr(36, 125), m4=Fr(6610, 3125), aY3=Fr(898, 625),
           aY5=Fr(49882, 15625))


def moments():
    vals = [Fr(-7, 5), Fr(-2, 5), Fr(3, 5), Fr(8, 5)]
    pr = [Fr(1, 5), Fr(2, 5), Fr(1, 5), Fr(1, 5)]
    E = lambda g: sum(p * g(y) for y, p in zip(vals, pr))
    return dict(m1=E(lambda y: y), m2=E(lambda y: y ** 2), m3=E(lambda y: y ** 3),
                m4=E(lambda y: y ** 4), aY3=E(lambda y: abs(y) ** 3), aY5=E(lambda y: abs(y) ** 5))


TH = 0.5                       # the cutoff theta_0
C0 = 893 / 1920                # c(1/2) = (47/48)(19/40)
MM = 0.8755                    # sup |chi| on [1/2, pi]
K4 = 0.1433


def P(u):
    return 1 - 2.08 * u + 1.44 * u * u - 0.32 * u ** 3


def error_terms(b):
    """The explicit error terms of lema:analiticaD (normalized by V^{3/2}/sqrt(2 pi))."""
    m2, k3 = 26 / 25, 36 / 125
    sig = math.sqrt(m2)
    V = m2 * b
    nrm = V ** 1.5 / math.sqrt(2 * math.pi)
    epsM = (0.8192 + 0.4976) / V
    tail = nrm * (2 / V * math.exp(-V * TH ** 2 / 2)
                  + b * k3 / 6 * math.exp(-V * TH ** 2 / 4) * math.gamma(2.5) / (V / 4) ** 2.5)
    Rw = 16 * K4 / (math.sqrt(2 * math.pi) * sig ** 3 * math.sqrt(b))
    Rz = sig ** 3 / (2 * math.sqrt(2 * math.pi)) * (
        6 * (k3 / 6) ** 2 / (C0 ** 4 * math.sqrt(b))
        + 2 * math.gamma(4.5) * (k3 / 6) * K4 / (C0 ** 4.5 * b)
        + 24 * K4 ** 2 / (C0 ** 5 * b ** 1.5))
    outer = nrm * 4 * (math.pi - TH) * MM ** b
    kD = math.sqrt(m2 / (2 * C0)) + 2 * (math.pi - TH) * MM ** b * math.sqrt(V / (2 * math.pi))
    return dict(epsM=epsM, tail=tail, Rw=Rw, Rz=Rz, outer=outer, E=epsM + tail + Rw + Rz + outer,
                kD=kD)


def chi(th):
    z = complex(math.cos(th), math.sin(th))
    return (1 + 2 * z + z * z + z ** 3) / 5 * complex(math.cos(-1.4 * th), math.sin(-1.4 * th))


def quad(fun, n=20000):
    h = 2 * math.pi / n
    return sum(fun(-math.pi + (i + 0.5) * h) for i in range(n)) * h


# ---------------------------------------------- exact (rational) constants of lema:analiticaD ---
# Rigorous rational bounds: sqrt by integer square root, pi by 14 digits, cos(1/2) by an alternating
# Taylor series with its remainder, exp(-x) from partial sums (so 1/sum is an upper bound).

SQN = 10 ** 40


def sqrt_lo(x):
    x = Fr(x)
    return Fr(math.isqrt(x.numerator * SQN * SQN // x.denominator), SQN)


def sqrt_hi(x):
    return sqrt_lo(x) + Fr(1, SQN)


PI_LO, PI_HI = Fr(314159265358979, 10 ** 14), Fr(314159265358980, 10 ** 14)


def exp_neg_hi(x):
    """upper bound for e^{-x}, x >= 0: (e^{-x/m})^m, e^{-y} <= 1/(sum_{k<30} y^k/k!)."""
    x = Fr(x)
    m = int(x) + 1
    y = x / m
    s, t = Fr(0), Fr(1)
    for k in range(30):
        s += t
        t = t * y / (k + 1)
    r = 1 / s
    r = Fr(int(r * 10 ** 40) + 1, 10 ** 40)
    return r ** m


def cos_bounds(x, n=20):
    x = Fr(x)
    s = sum((-1) ** k * x ** (2 * k) / math.factorial(2 * k) for k in range(n))
    err = x ** (2 * n) / math.factorial(2 * n)
    return s - err, s + err


def exact_constants():
    """All numerical constants of lema:analiticaD in exact rational arithmetic."""
    vals = [Fr(-7, 5), Fr(-2, 5), Fr(3, 5), Fr(8, 5)]
    pr = [Fr(1, 5), Fr(2, 5), Fr(1, 5), Fr(1, 5)]
    E = lambda g: sum(p * g(v) for v, p in zip(vals, pr))
    check(E(lambda y: y) == 0, "E Y = 0")
    s2, m3, m4 = E(lambda y: y ** 2), E(lambda y: y ** 3), E(lambda y: y ** 4)
    a3, a5 = E(lambda y: abs(y) ** 3), E(lambda y: abs(y) ** 5)
    check((s2, m3, m4, a3, a5) == (Fr(26, 25), Fr(36, 125), Fr(1322, 625), Fr(898, 625),
                                   Fr(49882, 15625)), "moments (exact)")
    check(Fr(1, 2) - m3 / (2 * s2) == Fr(47, 130), "tau = 47/130 (exact)")
    P = lambda u: 1 - Fr(52, 25) * u + Fr(36, 25) * u ** 2 - Fr(8, 25) * u ** 3
    for c in [Fr(0), Fr(1), Fr(-1), Fr(1, 3), Fr(2, 7)]:
        check(25 * P(1 - c) == 1 + 4 * c + 12 * c ** 2 + 8 * c ** 3
              == 7 + 10 * c + 6 * (2 * c * c - 1) + 2 * (4 * c ** 3 - 3 * c),
              "|f|^2 identity (exact)")
    c0 = Fr(893, 1920)
    check((1 - Fr(1, 48)) * (Fr(52, 100) - Fr(18, 100) / 4) == c0 and c0 <= s2 / 2, "c0 (exact)")
    clo, chi_ = cos_bounds(Fr(1, 2))
    Pu0 = P(1 - chi_)   # P decreasing on [0, u-] and u0 >= 1 - cos_hi
    check(sqrt_hi(Pu0) < Fr(8755, 10000), "M: sqrt P(u0) < 0.8755")
    up_lo = Fr(3, 2) + sqrt_lo(12) / 12
    up_hi = Fr(3, 2) + sqrt_hi(12) / 12
    check(P(up_lo) + 10 * (up_hi - up_lo) < Pu0, "M: P(u+) < P(u0)")
    k4 = m4 - 3 * s2 ** 2
    check(k4 == Fr(-706, 625), "kappa4 (exact)")
    K5 = a5 / 120 + s2 * a3 / 12 + Fr(1, 2) * (a3 ** 2 / 72 + s2 ** 3 / (24 * (1 - s2 / 8)))
    K4 = Fr(1433, 10000)
    check(abs(k4) / 24 + K5 / 2 < K4 and s2 / 8 <= Fr(13, 100), "K4 < 0.1433 (exact)")
    A = max(Fr(36, 25) / 2, (Fr(8, 5)) ** 2 / 2)
    cub = max(abs(s) ** 3 + abs(s + 1) ** 3 for s in [Fr(-6, 5), Fr(3, 5)])
    p1, p2 = A ** 2 / 2, 5 * m3 / (12 * s2) * cub
    check(A == Fr(128, 100) and cub == Fr(4312, 1000) and p1 <= Fr(8192, 10000)
          and p2 <= Fr(4976, 10000) and (p1 + p2) / s2 <= Fr(1267, 1000), "main term constants")
    sig3_hi, sig3_lo = s2 * sqrt_hi(s2), s2 * sqrt_lo(s2)
    s2pi_lo = sqrt_lo(2 * PI_LO)
    spi_hi = sqrt_hi(PI_HI)
    G92 = Fr(105, 16) * spi_hi
    a = m3 / 6
    pref = sig3_hi / (2 * s2pi_lo)
    c4 = c0 ** 4
    R = [16 * K4 / (s2pi_lo * sig3_lo), pref * 6 * a * a / c4,
         pref * 2 * G92 * a * K4 / (c4 * sqrt_lo(c0)), pref * 24 * K4 ** 2 / (c0 ** 5)]
    Rb = [Fr(8625, 10000), Fr(625, 10000), Fr(1061, 1000), Fr(4791, 1000)]
    check(all(r <= q for r, q in zip(R, Rb)), "remainder constants R1..R4 (exact)")
    b = 1000
    V = s2 * b
    sb_lo = sqrt_lo(b)
    eP = Fr(1267, 1000) / b
    eR = Rb[0] / sb_lo + Rb[1] / sb_lo + Rb[2] / b + Rb[3] / (b * sb_lo)
    Lam = V * sqrt_hi(V) / s2pi_lo
    G52 = Fr(3, 4) * spi_hi
    eC = Lam * (2 / V * exp_neg_hi(V / 8)
                + b * m3 / 6 * exp_neg_hi(V / 16) * G52 / ((V / 4) ** 2 * sqrt_lo(V / 4)))
    eE = Lam * 4 * (PI_HI - Fr(1, 2)) * Fr(8755, 10000) ** b
    check(eC < Fr(1, 10 ** 28) and eE < Fr(1, 10 ** 52), "tail and outer terms at b = 1000 (exact)")
    Etot = eP + eR + eC + eE
    check(Etot <= Fr(318, 10000) < Fr(1, 26), "E(1000) <= 0.0318 < 1/26 (exact)")
    check(Fr(8755, 10000) ** 2 * Fr(1001, 1000) ** 3 < 1, "b^{3/2} M^b decreasing for b >= 1000")
    den = (sqrt_hi(s2 / (2 * c0))
           + 2 * (PI_HI - Fr(1, 2)) * Fr(8755, 10000) ** b * sqrt_hi(V / (2 * PI_LO)))
    check(den <= Fr(10575, 10000), "kD <= 1.0575 (exact)")
    slack = (Fr(21, 130) - Fr(318, 10000)) / (Fr(10575, 10000) * s2)
    check(slack >= Fr(117, 1000), "slack constant >= 0.117 (exact)")
    check(Fr(117, 1000) * (2 * b - 10) * (2 * b - 20) / (25 * b) >= 18,
          "(*) from the bound at b = 1000")
    print("   exact rational check: E(1000) <= %.6f < 1/26, kD <= %.5f, slack*b >= %.4f"
          % (float(Etot), float(den), float(slack)))


# --------------------------------------------------------------------- main ---

def main():
    t0 = time.time()
    big = "--big" in sys.argv
    print("1. D^b: log-concavity and the normalized matching property (bases of corol:Dab(iii))")
    for b in range(1, 61):
        check(log_concave(ppow([1, 2, 1, 1], b)) == (b >= 3), "LC D^%d" % b)
    for b in range(1, 7):
        L = Da_types(2, b)
        check(not nm_levels(L, Da_up), "NM D^%d" % b)
        check([sum(l.values()) for l in L] == ppow([1, 2, 1, 1], b), "types D^%d" % b)
    print("   D^b LC iff b >= 3 (b <= 60); NM for b <= 6 (bases b = 3, 4, 5)  [%.0fs]"
          % (time.time() - t0))

    print("2. lema:estratosD (strata of D^b by the number of tops), brute force b <= 5")
    import itertools
    rk = [0, 1, 1, 2, 3]
    upv = {0: [1, 2], 1: [3], 2: [3], 3: [4], 4: []}
    dnv = {0: [], 1: [0], 2: [0], 3: [1, 2], 4: [3]}
    for b in range(1, 6):
        stars = {}
        for x in itertools.product(range(5), repeat=b):
            d, k, n12 = sum(rk[v] for v in x), x.count(4), x.count(3)
            check(n12 >= d - b - 2 * k, "(i) %s" % (x,))
            low = [x[:j] + (w,) + x[j + 1:] for j in range(b) for w in dnv[x[j]]]
            check(sum(1 for y in low if y.count(4) == k - 1) == k
                  and all(y.count(4) in (k, k - 1) for y in low), "(ii) %s" % (x,))
            if k == 1:
                own = [y for y in low if y.count(4) == 0]
                check(own == [tuple(3 if v == 4 else v for v in x)], "owner %s" % (x,))
            up = [x[:j] + (w,) + x[j + 1:] for j in range(b) for w in upv[x[j]]]
            if k >= 1:
                check(all(4 in y for y in up), "(iii) %s" % (x,))
            if k == 0:
                st = [y for y in up if 4 in y]
                check(len(st) == n12 and all(y.count(4) == 1 for y in st), "(iv) %s" % (x,))
                for y in st:
                    check(y not in stars, "stars disjoint")
                    stars[y] = x
    print("   (i)-(iv) and the owners: ok  [%.0fs]" % (time.time() - t0))

    print("3. the construction of teo:cascadaD on types (exact)")
    blist = [88, 90, 100, 120] + ([95, 110, 150] if big else [])
    for b in blist:
        pb, pb1 = (7 * b + 1) // 5, (7 * b - 6) // 5
        for e in range(pb1 + 1, pb + 1):
            ok, worst, star, bound = cascade_types(b, e)
            check(ok and star, "cascade on types b=%d e=%d" % (b, e))
            print("   b=%d e=%d: (*) %s, max load %.6f, r + 2/(mu0 mu1) = %.6f"
                  % (b, e, star, float(worst), float(bound)))
    ok, worst, star, bound = cascade_types(40, 56)
    check(ok and not star and bound > 1, "(40,56): (*) fails, bound > 1")
    print("   b=40 e=56: (*) %s, max load %.6f, r + 2/(mu0 mu1) = %.6f > 1  [%.0fs]"
          % (star, float(worst), float(bound), time.time() - t0))

    print("4. exact rank numbers: p_b and (*) at the top values")
    B1 = 4000 if big else 2000
    d = [1]
    fails = []
    slack_min = None
    exact = {}
    for b in range(1, B1 + 1):
        n = len(d)
        q = [0] * (n + 3)
        for i, c in enumerate(d):
            q[i] += c; q[i + 1] += 2 * c; q[i + 2] += c; q[i + 3] += c
        d = q
        if b < 3:
            continue
        pb = (7 * b + 1) // 5
        check(d[pb - 1] < d[pb] > d[pb + 1] and first_max(d) == pb, "p_b b=%d" % b)
        if b >= 9:
            for e in range((7 * b - 6) // 5 + 1, pb + 1):
                mu0, mu1 = e - 1 - b, e - b - 3
                if not (e >= b + 4 and (d[e] - d[e - 1]) * mu0 * mu1 >= 2 * d[e]):
                    fails.append((b, e))
        if b >= 1000:
            s_n = Fr(7 * b, 5) - pb
            for e, s in ((pb, s_n), (pb + 1, s_n - 1)):
                exact[(b, e)] = (s, (d[e] - d[e - 1]) / d[e], d[e] - d[e - 1])
            sl = float(Fr((d[pb] - d[pb - 1]) * b, d[pb]))
            slack_min = sl if slack_min is None else min(slack_min, sl)
    fb = sorted({b for b, e in fails})
    print("   p_b = floor((7b+1)/5), strict mode, for 3 <= b <= %d" % B1)
    print("   (*) fails at some top value exactly for b in", fb)
    check(fb and fb[-1] == 87, "last failure of (*) at b = 87")
    print("   (*) holds at all top values for 88 <= b <= %d  [%.0fs]" % (B1, time.time() - t0))

    print("5. lema:analiticaD: constants and the explicit bound")
    exact_constants()
    mo = moments()
    check(mo['m1'] == 0 and all(mo[k] == v for k, v in EXP.items()), "moments")
    k4 = mo['m4'] - 3 * mo['m2'] ** 2
    check(k4 == Fr(-706, 625), "kappa4")
    check(Fr(1, 2) - mo['m3'] / (2 * mo['m2']) == TAU, "tau = 47/130")
    # |f(e^{it})|^2 = 7 + 10 cos t + 6 cos 2t + 2 cos 3t = 1 + 4c + 12c^2 + 8c^3 = 25 P(1 - c)
    f = [1, 2, 1, 1]
    auto = [sum(f[i] * f[i + j] for i in range(4 - j)) for j in range(4)]
    check(auto == [7, 5, 3, 1], "autocorrelation")
    for th in [0.1 * i for i in range(32)]:
        z = complex(math.cos(th), math.sin(th))
        c = math.cos(th)
        v = abs(1 + 2 * z + z * z + z ** 3) ** 2
        check(abs(v - (1 + 4 * c + 12 * c * c + 8 * c ** 3)) < 1e-9
              and abs(v - 25 * P(1 - c)) < 1e-9, "|f|^2 identity")
    # c0 = c(1/2), M, K4
    check(abs(C0 - (1 - TH ** 2 / 12) * (0.52 - 0.18 * TH ** 2)) < 1e-15, "c0")
    disc = math.sqrt(2.88 ** 2 - 4 * 0.96 * 2.08)
    u1, u2 = (2.88 - disc) / 1.92, (2.88 + disc) / 1.92
    u0 = 1 - math.cos(TH)
    check(u0 < u1 and P(u2) < 0.06 and math.sqrt(P(u0)) < MM and P(2) < P(u0), "M")
    grid = max(abs(chi(TH + (math.pi - TH) * i / 20000)) for i in range(20001))
    check(grid < MM, "M on a grid")
    m2, aY3, aY5 = float(mo['m2']), float(mo['aY3']), float(mo['aY5'])
    K5 = aY5 / 120 + m2 * aY3 / 12 + TH * (aY3 ** 2 / 72 + m2 ** 3 / (24 * (1 - m2 * TH ** 2 / 2)))
    check(abs(float(k4)) / 24 + TH * K5 < K4, "K4 = %.5f" % (abs(float(k4)) / 24 + TH * K5))
    # psi remainder against the true log chi on a grid (sanity)
    worst = 0
    for i in range(1, 2001):
        th = TH * i / 2000
        psi = complex(math.log(abs(chi(th))), math.atan2(chi(th).imag, chi(th).real))
        rem = psi - complex(-m2 * th ** 2 / 2, -float(mo['m3']) * th ** 3 / 6)
        worst = max(worst, abs(rem) / th ** 4)
        lo = math.exp(-C0 * th ** 2)
        check(abs(chi(th)) <= lo + 1e-15, "|chi| <= exp(-c0 t^2)")
    check(worst < K4, "K4 on a grid (%.4f)" % worst)
    et = error_terms(1000)
    print("   moments, tau = 47/130, |f|^2 = 25 P(1-cos t), c0 = %.6f, M < %.4f, K4 = %.5f "
          "(grid %.4f)" % (C0, MM, abs(float(k4)) / 24 + TH * K5, worst))
    print("   b = 1000: " + ", ".join("%s %.5f" % (k, v) for k, v in et.items()))
    check(et['E'] < 0.0318 and et['kD'] < 1.0575, "E(1000) < 0.0318, kD < 1.0575")
    prev = et
    for b in list(range(1001, 3001, 7)) + [10 ** 4, 10 ** 5, 10 ** 6]:
        cur = error_terms(b)
        check(all(cur[k] <= prev[k] + 1e-18 for k in cur), "decreasing at b=%d" % b)
        prev = cur
    sl = (21 / 130 - 0.0318) / (1.04 * 1.0575)
    check(sl > 0.117, "slack constant %.4f" % sl)
    check(0.117 * (2 * 1000 - 10) * (2 * 1000 - 20) >= 50 * 1000, "(*) from the bound")
    check(abs(et['E']) < 5 / 130, "E < 1/26")
    print("   slack(p_b) >= (21/130 - 0.0318)/(1.04 * 1.0575 b) = %.4f/b >= 0.117/b, "
          "(*) for b >= 1000" % sl)
    # integral formula by quadrature
    for b in (30, 200):
        dd = ppow([1, 2, 1, 1], b)
        for e in ((7 * b + 1) // 5, (7 * b + 1) // 5 + 1):
            s = 7 * b / 5 - e
            I0 = quad(lambda t: (chi(t) ** b * complex(math.cos(s * t), math.sin(s * t))).real)
            check(abs(I0 * 5 ** b / (2 * math.pi) / dd[e] - 1) < 1e-8, "quadrature b=%d" % b)
    # the bound against the exact values
    worstN = 0
    for (b, e), (s, slk, num) in exact.items():
        V = 1.04 * b
        Nt = V ** 1.5 / math.sqrt(2 * math.pi) * 2 * math.pi * float(Fr(num, 5 ** b))
        dev = abs(Nt - float(s + TAU))
        check(dev <= error_terms(b)['E'], "N bound b=%d" % b)
        worstN = max(worstN, dev * b)
        if e == (7 * b + 1) // 5:
            check(slk * b >= 0.117, "slack b=%d" % b)
    print("   |N(s) - (s+tau)| <= E(b) at e = p_b, p_b + 1 for 1000 <= b <= %d (exact; "
          "max b*|dev| = %.3f); min b*slack(p_b) = %.4f  [%.0fs]"
          % (B1, worstN, slack_min, time.time() - t0))

    print("6. computed base: Delta(8,e), Delta at the top values for 9 <= b <= 87; H2 check")
    for e in range(8, 12):
        check(DD(8, e), "Delta(8,%d)" % e)
    for b in range(9, 88):
        for e in range((7 * b - 6) // 5 + 1, (7 * b + 1) // 5 + 1):
            check(DD(b, e), "Delta(%d,%d)" % (b, e))
    for b in range(88, 111 if big else 93):
        for e in range((7 * b - 6) // 5 + 1, (7 * b + 1) // 5 + 1):
            A, B = level_types(b, e - 1), level_types(b, e)
            check(deficiency(A, {t: w for t, w in B.items() if t[3]}, ups) == 0,
                  "H2(%d,%d)" % (b, e))
    print("   Delta(8,e), 8 <= e <= 11; Delta at the top values, 9 <= b <= 87; H2 at the top "
          "values, 88 <= b <= %d  [%.0fs]" % (110 if big else 92, time.time() - t0))

    if FAIL:
        print("FAILED:", len(FAIL))
        sys.exit(1)
    print("all star5 checks passed  [%.0fs]" % (time.time() - t0))


if __name__ == "__main__":
    main()
