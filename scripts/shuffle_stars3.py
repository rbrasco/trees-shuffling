"""(L_3, St_a) is Sperner for every a: the cascade proof of H(a,e) at the top values
(wip/round15/cubos2/cubos2.tex; companion of scripts/shuffle_stars2.py, whose notation it uses).

R = [0,3]^a, Q = [0,2]^a, X_d = level d (coordinate sum d); c_d = |R_d| = [q^d](1+q+q^2+q^3)^a.
H(a,e): an injection R_{e-1} -> R_e along covers whose images all contain a 3 (H => D, lema:copia).
Strata: R^(k) = vectors with exactly k coordinates equal to 3.

Cascade theorem (teo:cascada of cubos2.tex).  Let e >= a+4, mu0 = e-1-a, mu1 = e-a-3 and
    (*)   (c_e - c_{e-1}) * mu0 * mu1 >= 2 c_e .
Then H(a,e).  Proof: start from a normalized flow g of R between levels e-1 and e (every source
sends 1, every target receives r = c_{e-1}/c_e; it exists because products of chains have the
normalized matching property, Harper / Hsieh-Kleitman); (1) every 3-free source y sends 1/n2(y)
to each y + e_j with y_j = 2 instead (its "star"; a vector with one 3 has a unique 3-free lower
cover, so stars are disjoint); (2) an overloaded x in R^(1)_e cuts the flow from its 3-containing
lower covers by the factor lambda(x) <= 1/n2(owner) <= 1/mu0; the stratum-1 sources reroute what
they lose (<= 1/mu0) evenly over their >= mu1 raises of a 2, which land in R^(2)_e, where every
target has exactly two stratum-1 lower covers.  Loads: R^(1) <= 1, R^(2) <= r + 2/(mu0 mu1) <= 1
by (*), others <= r, Q_e = 0.  Fractional Hall gives H(a,e).

Default run (< 2 min, exit code 1 on any failure):
  1. structural facts used by the cascade, by brute force for a <= 6 (all levels);
  2. the cascade run on vectors with an exact normalized flow (a = 8, e = 12): load bounds;
  3. the cascade run on types (S_a-invariant normalized flow by exact max-flow, then steps 1-2
     with exact fractions) at every top value for 29 <= a <= AC (AC = 60): all loads <= 1;
  4. (*) exactly at the top values: fails at some top value exactly for 6 <= a <= 20 and
     a = 22, 24, 26, 28; holds at all top values for a = 21, 23, 25, 27 and 29 <= a <= AS (3000);
     for 32 <= a <= 400 it holds exactly for a+5 <= e <= floor(3a/2) (so H there, by the cascade);
  5. the analytic lemma (lema:analitica): the Fourier formulas for c_e, c_e - c_{e-1} (checked by
     quadrature), the elementary constants, the explicit lower bound of (c_e-c_{e-1})/c_e,
     >= 0.33/a for a >= 100 (proof), compared with the exact value for 100 <= a <= AS;
  6. D(a,e) at the top values for 6 <= a <= 28 and D(5,e), 5 <= e <= 7 (symmetrized max-flow of
     shuffle_stars2.py); with 3-5 and cor:reduccion: D for every a >= 5, so (L_3, St_a) is Sperner
     for every a.
Flags: --big (AC = 120, AS = 6000; about three minutes).
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_stars2 import Dinic, multi, types, D_sym, H_sym  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


def tops(a):
    s = a // 2
    return [3 * s - 1, 3 * s] if a % 2 == 0 else [3 * s + 1]


def crow(a):
    """c_d = |[0,3]^a_d| for all d, via (1+q)^a (1+q^2)^a."""
    B = [comb(a, k) for k in range(a + 1)]
    c = [0] * (3 * a + 1)
    for j in range(a + 1):
        bj = B[j]
        for k in range(a + 1):
            c[2 * j + k] += bj * B[k]
    return c


def rows(A):
    """Yield (a, [c_0, ..., c_{3a}]) for a = 1..A, multiplying by 1+q+q^2+q^3 each time."""
    c = [1]
    for a in range(1, A + 1):
        n = [0] * (len(c) + 3)
        for i, v in enumerate(c):
            n[i] += v; n[i + 1] += v; n[i + 2] += v; n[i + 3] += v
        c = n
        yield a, c


def cval(a, e):
    B = [comb(a, k) for k in range(a + 1)]
    return sum(B[j] * B[e - 2 * j] for j in range(a + 1) if 0 <= e - 2 * j <= a)


def star_ok(a, e, c_e=None, c_e1=None):
    mu0, mu1 = e - 1 - a, e - a - 3
    if mu1 < 1:
        return False
    if c_e is None:
        c_e, c_e1 = cval(a, e), cval(a, e - 1)
    return (c_e - c_e1) * mu0 * mu1 >= 2 * c_e


# ------------------------------------------------------------ 1. brute force ---

def level(a, d):
    return [x for x in itertools.product(range(4), repeat=a) if sum(x) == d]


def lower(x):
    return [x[:i] + (x[i] - 1,) + x[i + 1:] for i in range(len(x)) if x[i] > 0]


def upper(x):
    return [x[:i] + (x[i] + 1,) + x[i + 1:] for i in range(len(x)) if x[i] < 3]


def part1():
    n = 0
    for a in range(1, 7):
        for d in range(0, 3 * a + 1):
            for x in level(a, d):
                k = x.count(3)
                low = lower(x)
                # a vector with k threes has exactly k lower covers with k-1 threes
                check(sum(1 for y in low if y.count(3) == k - 1) == k, "k-1 covers %s" % (x,))
                # all other lower covers keep k threes
                check(all(y.count(3) in (k - 1, k) for y in low), "strata %s" % (x,))
                # twos: d <= a + n2 + 2 n3
                check(x.count(2) >= d - a - 2 * k, "n2 bound %s" % (x,))
                # covers of a vector with a 3 contain a 3; 3-free covers of a 3-free vector raise 0/1
                if k:
                    check(all(3 in z for z in upper(x)), "up-set %s" % (x,))
                n += 1
    print("   %d vectors (a <= 6): k-threes vector has exactly k lower covers with k-1 threes, "
          "n2 >= |x| - a - 2 n3, vectors with a 3 form an up-set" % n)


# ------------------------------------------------- normalized flows (exact) ---

def normalized_flow(src, tgt, arcs, cs, ct):
    """src: key -> size, tgt: key -> size, arcs: list of (s, t).  Supplies ct*size (source),
    capacities cs*size (target) [cs = c_{e-1}, ct = c_e].  Returns dict (s,t) -> flow and the
    deficiency."""
    sk, tk = list(src), list(tgt)
    ps = {k: i for i, k in enumerate(sk)}
    pt = {k: len(sk) + i for i, k in enumerate(tk)}
    S, T = len(sk) + len(tk), len(sk) + len(tk) + 1
    D = Dinic(T + 1)
    big = sum(src.values()) * ct + 1
    for k in sk:
        D.add(S, ps[k], ct * src[k])
    refs = {}
    for (s, t) in arcs:
        refs[(s, t)] = (ps[s], len(D.g[ps[s]]))
        D.add(ps[s], pt[t], big)
    for k in tk:
        D.add(pt[k], T, cs * tgt[k])
    val = D.maxflow(S, T)
    flow = {}
    for key, (u, i) in refs.items():
        f = big - D.g[u][i][1]
        if f:
            flow[key] = f
    return flow, sum(src.values()) * ct - val


def cascade_loads(src, tgt, arcs_flow, ct, n3, n2, owner, raise_down, nstar, orbit_src, orbit_tgt):
    """Generic cascade on a symmetric quotient.  Everything per vector, exact fractions.
    src/tgt: key -> orbit size (1 for vectors).  arcs_flow: (s,t) -> integer flow (scaled by ct).
    n3(k), n2(k): numbers of 3s and 2s.  owner(t): key of the 3-free lower cover of a target in
    R^(1).  raise_down(t): key of the stratum-1 lower covers of a target in R^(2) (all of one
    key on types; on vectors a list).  Returns dict target -> load and max reroute."""
    J = {t: Fraction(0) for t in tgt}        # per-vector inflow from 3-containing sources
    Jall = {t: Fraction(0) for t in tgt}
    for (s, t), f in arcs_flow.items():
        q = Fraction(f, ct * orbit_tgt(t))
        Jall[t] += q
        if n3(s) >= 1:
            J[t] += q
    load = {}
    lam = {}
    for t in tgt:
        if n3(t) == 1:
            L1 = J[t] + Fraction(1, n2(owner(t)))
            if L1 > 1:
                lam[t] = (L1 - 1) / J[t]
                load[t] = Fraction(1)
            else:
                load[t] = L1
        elif n3(t) == 0:
            load[t] = Fraction(0)
        else:
            load[t] = Jall[t]
    rho = {s: Fraction(0) for s in src if n3(s) == 1}
    for (s, t), f in arcs_flow.items():
        if t in lam and n3(s) == 1:
            rho[s] += lam[t] * Fraction(f, ct * orbit_src(s))
    for t in tgt:
        if n3(t) == 2:
            for s in raise_down(t):
                load[t] += rho[s] / n2(s)
    return load, lam, rho


def part2(a=8, e=12):
    R1 = level(a, e - 1)
    R2 = level(a, e)
    cs, ct = len(R1), len(R2)
    arcs = [(y, x) for y in R1 if 3 in y for x in upper(y)]
    flow, dfc = normalized_flow({y: 1 for y in R1 if 3 in y} | {y: 1 for y in R1 if 3 not in y},
                                {x: 1 for x in R2}, [(y, x) for y in R1 for x in upper(y)], cs, ct)
    check(dfc == 0, "normalized flow vectors a=%d" % a)
    del arcs
    # keep only flow out of 3-containing sources (3-free sources use stars)
    fl3 = {k: v for k, v in flow.items() if 3 in k[0]}
    owner = lambda x: tuple(2 if v == 3 else v for v in x)

    def rdown(x):
        return [x[:i] + (2,) + x[i + 1:] for i in range(a) if x[i] == 3]
    load, lam, rho = cascade_loads({y: 1 for y in R1}, {x: 1 for x in R2}, fl3, ct,
                                   lambda v: v.count(3), lambda v: v.count(2), owner, rdown,
                                   None, lambda s: 1, lambda t: 1)
    mu0, mu1 = e - 1 - a, e - a - 3
    r = Fraction(cs, ct)
    ok = all(load[x] <= 1 for x in R2 if x.count(3) == 1)
    ok &= all(load[x] <= r + Fraction(2, mu0 * mu1) for x in R2 if x.count(3) == 2)
    ok &= all(load[x] <= r for x in R2 if x.count(3) >= 3)
    ok &= all(l <= Fraction(1, mu0) for l in lam.values()) and all(p <= Fraction(1, mu0) for p in rho.values())
    check(ok, "cascade bounds on vectors a=%d e=%d" % (a, e))
    # owner of x in R^(1) is its only 3-free lower cover; star images are disjoint
    stars = [y[:j] + (3,) + y[j + 1:] for y in R1 if 3 not in y for j in range(a) if y[j] == 2]
    check(len(stars) == len(set(stars)), "stars disjoint")
    mx2 = max(load[x] for x in R2 if x.count(3) == 2)
    print("   a=%d e=%d: |R_{e-1}|=%d |R_e|=%d, r=%.4f; max lambda=%.4f, max reroute=%.4f <= 1/mu0=%.4f;"
          % (a, e, cs, ct, float(r), float(max(lam.values())), float(max(rho.values())), 1 / mu0))
    print("   max load R^(1) = %.4f, max load R^(2) = %.4f <= r + 2/(mu0 mu1) = %.4f  "
          "((*) fails here: the bound exceeds 1)" % (float(max(load[x] for x in R2 if x.count(3) == 1)),
                                                     float(mx2), float(r + Fraction(2, mu0 * mu1))))


def type_cascade(a, e):
    """The cascade on S_a-types with an exact invariant normalized flow; returns max load."""
    St = types(a, e - 1, 3)
    Tt = types(a, e, 3)
    src = {t: multi(t) for t in St}
    tgt = {t: multi(t) for t in Tt}
    arcs = []
    for t in St:
        for v in range(3):
            if t[v]:
                u = list(t); u[v] -= 1; u[v + 1] += 1
                arcs.append((t, tuple(u)))
    cs, ct = sum(src.values()), sum(tgt.values())
    flow, dfc = normalized_flow(src, tgt, arcs, cs, ct)
    check(dfc == 0, "normalized type flow a=%d e=%d" % (a, e))
    fl3 = {k: v for k, v in flow.items() if k[0][3] >= 1}
    owner = lambda m: (m[0], m[1], m[2] + 1, m[3] - 1)
    rdown = lambda m: [(m[0], m[1], m[2] + 1, m[3] - 1)]   # two vectors of this one type

    def rdown2(m):
        return rdown(m) * 2
    load, lam, rho = cascade_loads(src, tgt, fl3, ct, lambda m: m[3], lambda m: m[2], owner,
                                   rdown2, None, lambda s: src[s], lambda t: tgt[t])
    mu0, mu1 = e - 1 - a, e - a - 3
    r = Fraction(cs, ct)
    check(all(load[m] <= r + Fraction(2, mu0 * mu1) for m in Tt if m[3] == 2), "R2 bound a=%d" % a)
    check(all(v <= Fraction(1, mu0) for v in lam.values()) and
          all(v <= Fraction(1, mu0) for v in rho.values()), "lambda, rho bounds a=%d" % a)
    stats = (len(St), len(Tt), len(lam), float(max(load[m] for m in Tt if m[3] == 2)), float(r))
    return max(load.values()), stats


def part3(AC):
    t0 = time.time()
    worst = 0
    for a in range(29, AC + 1):
        for e in tops(a):
            m, st = type_cascade(a, e)
            check(m <= 1, "type cascade a=%d e=%d max load %s" % (a, e, float(m)))
            if a <= 40:
                check(H_sym(a, e) == 0, "H_sym a=%d e=%d" % (a, e))
            worst = max(worst, st[3])
            if a == AC:
                print("   a=%d e=%d: %d source types, %d target types, %d overloaded types in "
                      "R^(1); max load on R^(2) %.6f (r = %.6f)" % ((a, e) + st))
    print("   top values, 29 <= a <= %d: every target load <= 1 (and H by max-flow for a <= 40); max load on R^(2) %.6f   [%.0f s]"
          % (AC, worst, time.time() - t0))


# ------------------------------------------------------------- 4. (*) exact ---

def part4(AS):
    t0 = time.time()
    fails = []
    for a, c in rows(AS):
        if a < 6:
            continue
        for e in tops(a):
            if not star_ok(a, e, c[e], c[e - 1]):
                fails.append((a, e))
    bad = sorted(set(a for a, _ in fails))
    # the whole band: for 32 <= a <= 400, (*) holds exactly for a+5 <= e <= floor(3a/2)
    band = True
    for a, c in rows(400):
        if a >= 32:
            ok = [e for e in range(a + 4, 3 * a // 2 + 1) if star_ok(a, e, c[e], c[e - 1])]
            band &= ok == list(range(a + 5, 3 * a // 2 + 1))
    check(band, "(*) band a+5 <= e <= floor(3a/2), 32 <= a <= 400")
    check(bad == list(range(6, 21)) + [22, 24, 26, 28], "(*) failures %s" % bad)
    print("   (*) fails at some top value exactly for 6 <= a <= 20 and a = 22, 24, 26, 28 "
          "(last: e = 3a/2); holds at all top values for a = 21, 23, 25, 27 and 29 <= a <= %d;\n"
          "   for 32 <= a <= 400, (*) holds exactly for a+5 <= e <= floor(3a/2)   [%.0f s]"
          % (AS, time.time() - t0))


# ---------------------------------------------------------- 5. analytic part ---

def phi(t):
    return math.cos(t) * math.cos(t / 2)


def simpson(f, lo, hi, n=4000):
    h = (hi - lo) / n
    s = f(lo) + f(hi)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(lo + i * h)
    return s * h / 3


M_T = 0.8503015          # upper bound for cos(1/2) cos(1/4) = 0.850301...
KAPPA = 0.652            # phi(t) >= exp(-KAPPA t^2) on |t| <= 1/2
C_TRIG = 0.448           # 2 sin((d+1)t/2) sin(t/2) >= C_TRIG t^2 on |t| <= 1/2, d in {0,1,2}


def analytic_bound(a):
    """Lower bound for (c_e - c_{e-1})/c_e at the top values (lema:analitica), as a float."""
    b = KAPPA * a
    tail = math.exp(-b / 4) * (1 / (4 * b) + 1 / (2 * b * b))
    J1 = C_TRIG * (math.sqrt(math.pi) / (2 * b ** 1.5) - 2 * tail) - 2 * (2 * math.pi - 1) * M_T ** a
    J0 = math.sqrt(8 * math.pi / (5 * a)) + (2 * math.pi - 1) * M_T ** a
    return J1 / J0


def part5(AS):
    t0 = time.time()
    # Fourier formulas, by quadrature, a <= 30
    for a in range(2, 31):
        c = crow(a)
        for e in tops(a):
            dl = 3 * a - 2 * e
            I0 = simpson(lambda t: phi(t) ** a * math.cos(dl * t / 2), -math.pi, math.pi)
            I1 = simpson(lambda t: phi(t) ** a * 2 * math.sin((dl + 1) * t / 2) * math.sin(t / 2),
                         -math.pi, math.pi)
            v0 = 4 ** a * I0 / (2 * math.pi)
            v1 = 4 ** a * I1 / (2 * math.pi)
            check(abs(v0 - c[e]) < 1e-7 * c[e] and abs(v1 - (c[e] - c[e - 1])) < 1e-6 * c[e],
                  "Fourier a=%d e=%d" % (a, e))
    # elementary constants
    check(math.cos(0.5) * math.cos(0.25) < M_T, "M_T")
    check(math.cos(math.pi / 4) < M_T, "|phi| <= cos(pi/4) on [pi/2, pi]")
    grid = [i / 20000 for i in range(1, 10001)]                    # (0, 1/2]
    check(all(math.tan(t) <= 1.0954451 * t for t in grid), "tan t <= sqrt(1.2) t")
    check(math.tan(0.5) / 0.5 < 1.0954451, "tan(1/2) < sqrt(1.2)/2")
    check(5 / 8 + 0.10625 / 4 <= KAPPA, "kappa")
    check((1 - 9 / 96) * (1 - 1 / 96) / 2 >= C_TRIG, "trig constant")
    check(all(phi(t) >= math.exp(-KAPPA * t * t) for t in grid), "phi lower bound (numeric)")
    check(all(phi(t) <= math.exp(-5 * t * t / 8) for t in [i / 1000 * math.pi / 2 for i in range(1001)]),
          "phi upper bound (numeric)")
    check(all(2 * math.sin((d + 1) * t / 2) * math.sin(t / 2) >= C_TRIG * t * t for d in (0, 1, 2)
              for t in grid), "trig lower bound (numeric)")
    # the bound: >= 0.33/a for a >= 100, increasing a*bound
    vals = [analytic_bound(a) * a for a in range(100, 20001)]
    check(min(vals) >= 0.33, "analytic bound >= 0.33/a on [100, 20000]")
    check(all(vals[i] <= vals[i + 1] + 1e-15 for i in range(len(vals) - 1)), "a*bound increasing")
    # 0.33/a >= 2/(mu0 mu1) at every top value for a >= 40 (worst case mu0 mu1 = (a-4)(a-8)/4)
    check(all(0.33 * (a - 4) * (a - 8) >= 8 * a for a in range(40, 20001)), "0.33/a vs 8/((a-4)(a-8))")
    check(all(0.33 * (a - 4) * (a - 8) >= 8 * a for a in [10 ** k for k in range(5, 12)]), "large a")
    # exact ratio dominates the bound
    worst = 10.0
    for a, c in rows(AS):
        if a < 100:
            continue
        for e in tops(a):
            ce, ce1 = c[e], c[e - 1]
            ratio = Fraction(ce - ce1, ce)
            check(float(ratio) >= analytic_bound(a), "exact >= bound a=%d" % a)
            worst = min(worst, float(ratio) * a)
    print("   Fourier formulas (a <= 30), constants M_T=%.7f kappa=%.3f c=%.3f; a*bound in "
          "[%.4f, %.4f] on [100, 20000]; exact a*(c_e-c_{e-1})/c_e >= %.4f on [100, %d]   [%.0f s]"
          % (M_T, KAPPA, C_TRIG, min(vals), max(vals), worst, AS, time.time() - t0))


# ------------------------------------------------------- 6. small a: D (sym) ---

def part6():
    t0 = time.time()
    check(all(D_sym(5, e) == 0 for e in range(5, 8)), "D(5,e)")
    for a in range(6, 29):
        check(all(D_sym(a, e) == 0 for e in tops(a)), "D top a=%d" % a)
    print("   D(5,e) for 5 <= e <= 7 and D at the top values for 6 <= a <= 28   [%.0f s]"
          % (time.time() - t0))


def main():
    t0 = time.time()
    big = "--big" in sys.argv
    AC, AS = (120, 6000) if big else (60, 3000)
    print("1. structural facts (brute force)")
    part1()
    print("2. the cascade on vectors (exact normalized flow)")
    part2()
    print("3. the cascade on types (exact invariant normalized flow)")
    part3(AC)
    print("4. the inequality (*) at the top values, exact")
    part4(AS)
    print("5. the analytic lemma")
    part5(AS)
    print("6. small a: D by symmetrized max-flow")
    part6()
    print("   => H at the top values for every a >= 29 (cascade + (*): exact for a <= 99, analytic "
          "for a >= 100); D for every a >= 5 (cor:reduccion); (L_3, St_a) Sperner for all a")
    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all star3 checks passed")


if __name__ == "__main__":
    main()
