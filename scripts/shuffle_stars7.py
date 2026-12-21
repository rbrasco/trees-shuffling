"""(L_5, St_a) for every a: the long cascade with a star profile, the displacement with all raises,
the slack of [0,5]^a, and the computed cases (wip/round18/m5/m5.tex; companion of
shuffle_stars6.py, whose notation and max-flow code it uses).  Stdlib only.

Notation (as in shuffle_stars6.py): R = [0,m]^a, Q = [0,m-1]^a, t = m-1, u = m-2, v = m-3,
c_d = |R_d|, s = (c_e - c_{e-1})/c_e, D = e - (m-3)a; the band of m is
floor((m-1)a/2) <= e <= floor(ma/2); D_m(a,e) is the two-top-layer statement.

Results checked here (default run < 2 min; exit code 1 on any failure):
  1. the long cascade (teo:cascadalarga) on S_a-types: an exact normalized flow, the monotone
     iteration of the proof (floating point), every bound L_k, P_k of the proof and every load
     <= 1, at (m,a,e) = (5,54,135) (profile variant, 4 strata) and (5,40,92) (hard threshold);
  2. the criterion (corol:criterio5: hard threshold + scalar recursion, or the greedy profile +
     the recursion of lema:familia), exact (dyadic outward rounding), on the whole band of m = 5
     for 13 <= a <= AE (300): it fails exactly at the pairs listed in obs:calculos5 (all with
     a <= 52);
  3. the slack of [0,5]^a (lema:analitica5): a s >= 0.155 at e = floor(5a/2) for a >= 250, every
     constant in exact rational arithmetic; the exact value for 250 <= a <= AS (1000); the
     covering 15N <= a <= F(N) (N >= 18) of corol:criterio5todo;
  4. D_5(a,e) by symmetrized max-flow at every pair (a >= 13) where the criterion fails;
  5. rank numbers of M_{5,a}: N_K the unique largest level for 13 <= a <= 150, and its width;
     conj:Dm: for m = 5 and 2 <= a <= 12, D_5 on the band iff N_K largest (so with 1-4 it is
     settled for m = 5); it fails for m = 7: D_7(a, 3a+1) fails (deficiency 1) for a = 17, 21,
     where N_K is a largest level of M_{7,a} (the Hall obstruction on vectors for a = 3), while the
     three-top-layer statement holds on the band for a = 17 (and 21 with --big) and fails, at the
     top, for a = 10 (6 with --big), where N_K is not largest;
  6. (--big) the criterion for m = 6 (informative); D_6 on the band iff N_K largest, 15 <= a <= 24.
Flags: --big (AE = 450, AS = 2000; D_5 on the whole band for 13 <= a <= 40; m = 7 up to a = 24;
m = 6 informative; about 5 minutes).
"""
import math
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_stars2 import multi, types, moves, deficiency  # noqa: E402
from shuffle_stars3 import normalized_flow  # noqa: E402
from shuffle_stars6 import crow, rows, band, D_sym, D_direct, Kof, compress, cube, ups  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


# ------------------------------------------------------------ dyadic rounding ---

SH = 64


def up(x):
    """dyadic upper bound (denominator 2^SH) of a nonnegative rational."""
    if x <= 0:
        return Fr(0)
    return Fr(-((-x.numerator << SH) // x.denominator), 1 << SH)


def down(x):
    if x <= 0:
        return Fr(0)
    return Fr((x.numerator << SH) // x.denominator, 1 << SH)


def slack(c, e):
    """a dyadic lower bound for s = (c_e - c_{e-1}) / c_e."""
    return down(Fr(c[e] - c[e - 1], c[e]))


# ------------------------------------------------- the cascade (lema:familia) ---

def cascade_scalar(N, s, Kmax=60):
    """Hard threshold N (corol:criterio5 (i)): b_1 = 1/N, b_{k+1} = (k+1) b_k/((1-b_k)(N-2k)),
    b_{k+1} <= b_k; closes at K >= 2 if K b_{K-1} <= s (N-2K+2).  Returns K or None."""
    if N < 3:
        return None
    b = Fr(1, N)
    for K in range(2, Kmax):
        if N - 2 * K + 2 < 1:
            return None
        if K * b <= s * (N - 2 * K + 2):
            return K
        k = K - 1
        nb = up((k + 1) * b / ((1 - b) * (N - 2 * k)))
        if nb > b:
            return None
        b = nb
    return None


def family(sig, s, nmax, Kmax=60):
    """The explicit admissible family of lema:familia.  sig[n] >= phi(n)/n (star share of an owner
    with n_t = n), n = 0..nmax+1.  L_1(n) = sig(n+1); A_k(n) = max(L_k(n), L_k(n+1));
    P_k = A_k if that gives L_{k+1} = 0, else A_k/(1-A_k) with L_{k+1}(n-1) <= A_k(n);
    L_{k+1}(n) = ((k+1) P_k(n+1)/(n+1) - s)^+.  Returns (K, [L_1, ..., L_K], [P_1, ...]) with
    L_K = 0, or None."""
    Z = Fr(0)
    L = [sig[n + 1] if n + 1 < len(sig) else Z for n in range(nmax + 1)] + [Z, Z]
    Ls, Ps = [L], []
    for k in range(1, Kmax):
        if L[0] > 0 or L[1] > 0:
            return None
        A = [max(L[n], L[n + 1]) for n in range(nmax + 1)] + [Z, Z]
        if max(A) == 0:
            return k, Ls, Ps

        def nxt(P):
            out = [Z] * (nmax + 3)
            for n in range(nmax + 1):
                E = up((k + 1) * P[n + 1] / (n + 1))
                out[n] = E - s if E > s else Z
            return out
        if max(A) >= 1:
            return None
        Ln = nxt(A)
        if max(Ln) == 0:
            Ps.append(A)
            Ls.append(Ln)
            return k + 1, Ls, Ps
        P = [up(x / (1 - x)) for x in A]
        Ln = nxt(P)
        if any(Ln[n - 1] > A[n] for n in range(1, nmax + 1)):
            return None
        Ps.append(P)
        Ls.append(Ln)
        L = Ln
    return None


# ---------------------------------------------- the displacement (teo:cascadalarga) ---

def disp_data(m, a, e, nu):
    D = e - (m - 3) * a
    l2 = lambda n: max(nu, D - 1 - 2 * n)                  # n_u of R2 sources with n_t = n
    r3 = lambda n: nu >= D - 2 * n                         # R3 sources with n_t = n may exist
    l3 = lambda n: e - 1 - (m - 4) * a - 2 * (nu - 1) - 3 * n   # n_v of R3 sources
    return D, l2, r3, l3


def omegas(m, a, e, nu, delta, nmax):
    """omega(q) (bound for w on displaced x with n_t(x) = q), the n_t = 0 load term, or None if a
    displaced source lacks the coordinate it raises."""
    D, l2, r3, l3 = disp_data(m, a, e, nu)
    dl = lambda n: delta[n] if 0 <= n < len(delta) else Fr(0)
    for n in range(nmax + 1):
        if dl(n) > 0 and (l2(n) < 1 or (r3(n) and l3(n) < 1)):
            return None
    om = [Fr(nu, l3(0)) * dl(0) if r3(0) else Fr(0)]
    for q in range(1, nmax + 2):
        o = (Fr(q, l2(q - 1)) * dl(q - 1) if dl(q - 1) > 0 else 0)
        o += (Fr(nu, l3(q)) * dl(q) if (dl(q) > 0 and r3(q)) else 0)
        om.append(Fr(o))
    first = Fr(dl(0), l3(0)) if r3(0) and dl(0) > 0 else Fr(0)
    return om, first


def disp_ok(a, om, first):
    """(D) of teo:cascadalarga: omega(0) <= 1, first + omega(1) <= 1, and
    q omega(q-1)/(a-q+1) + omega(q) <= 1 for q >= 2."""
    if om[0] > 1 or first + om[1] > 1:
        return False
    return all(q * om[q - 1] / (a - q + 1) + om[q] <= 1 for q in range(2, len(om)) if q <= a)


def disp_hard_float(m, a, e, N, nu, tol=1e-9):
    """floating-point pre-screen of disp_hard (never used as a proof)."""
    D = e - (m - 3) * a
    l2 = lambda n: max(nu, D - 1 - 2 * n)
    r3 = lambda n: nu >= D - 2 * n
    l3 = lambda n: e - 1 - (m - 4) * a - 2 * (nu - 1) - 3 * n
    for n in range(N):
        if l2(n) < 1 or (r3(n) and l3(n) < 1):
            return False
    om = [nu / l3(0) if r3(0) else 0.0]
    for q in range(1, N + 2):
        o = q / l2(q - 1) if q - 1 < N else 0.0
        if q < N and r3(q):
            o += nu / l3(q)
        om.append(o)
    first = 1 / l3(0) if r3(0) else 0.0
    if om[0] > 1 + tol or first + om[1] > 1 + tol:
        return False
    return all(q * om[q - 1] / (a - q + 1) + om[q] <= 1 + tol for q in range(2, len(om)) if q <= a)


def disp_hard(m, a, e, N, nu):
    if not disp_hard_float(m, a, e, N, nu):
        return False
    nmax = N + 1
    r = omegas(m, a, e, nu, [Fr(1)] * N, nmax)
    return r is not None and disp_ok(a, *r)


def greedy_profile(m, a, e, nu, nmax):
    """delta(n) maximal in order n = 0, 1, ... subject to (D) (with delta(n+1) = 0 still
    possible); delta(0..2) = 1 is required.  Returns delta or None."""
    D, l2, r3, l3 = disp_data(m, a, e, nu)
    al = lambda q: Fr(q, l2(q - 1)) if l2(q - 1) >= 1 else None
    be = lambda q: (Fr(nu, l3(q)) if l3(q) >= 1 else None) if r3(q) else Fr(0)
    delta = [Fr(0)] * (nmax + 1)
    b0 = be(0)
    if b0 is None or b0 > 1 or l2(0) < 1:
        return None
    om = [b0]
    first = Fr(1, l3(0)) if r3(0) else Fr(0)
    delta[0] = Fr(1)
    for n in range(1, nmax + 1):
        base = Fr(0)
        if delta[n - 1] > 0:
            if al(n) is None:
                return None
            base = al(n) * delta[n - 1]
        prev = first if n == 1 else n * om[n - 1] / (a - n + 1)
        cap = 1 - prev - base
        if cap < 0:
            return None
        hi = Fr(1)
        b, a1 = be(n), al(n + 1)
        if b is None or a1 is None or n >= a:
            hi = Fr(0)
        else:
            if b > 0:
                hi = min(hi, cap / b)
            rest = 1 - (n + 1) * base / (a - n)
            if rest < 0:
                return None
            coef = a1 + (n + 1) * b / (a - n)
            if coef > 0:
                hi = min(hi, rest / coef)
        d = Fr(1) if hi >= 1 else down(hi)
        if n <= 2 and d < 1:
            return None
        delta[n] = d
        om.append(base + (b or 0) * d)
        if d == 0 and delta[n - 1] == 0:
            break
    return delta


def sig_of(delta, nmax):
    """sig[n] = phi(n)/n, phi = 1 - delta (phi(0) = 0)."""
    out = [Fr(0)]
    for n in range(1, nmax + 2):
        d = delta[n] if n < len(delta) else Fr(0)
        out.append((1 - d) / n)
    return out


def criterion(m, a, e, c, Ntop=None):
    """corol:criterio5.  Returns ('H', N, nu, K) or ('P', nu, K) or None."""
    s = slack(c, e)
    if Ntop is not None:                       # one N for the whole band (s(e) >= s(top))
        N = Ntop
        K = cascade_scalar(N, s)
        if K:
            for nu in [2 * N, 0] + list(range(1, 4 * N + 3)):
                if disp_hard(m, a, e, N, nu):
                    return ('H', N, nu, K)
    N = 3
    while N < a and cascade_scalar(N, s) is None:
        N += 1
    for NN in range(N, min(N + 3, a)):
        K = cascade_scalar(NN, s)
        if K:
            for nu in [2 * NN, 0] + list(range(1, 4 * NN + 3)):
                if disp_hard(m, a, e, NN, nu):
                    return ('H', NN, nu, K)
    if a > 160:
        return None
    for nu in range(0, a):
        delta = greedy_profile(m, a, e, nu, a)
        if delta is None:
            continue
        fam = family(sig_of(delta, a), s, a)
        if fam:
            om, first = omegas(m, a, e, nu, delta, a)
            check(disp_ok(a, om, first), "greedy profile violates (D) a=%d e=%d" % (a, e))
            return ('P', nu, fam[0])
    return None


# ------------------------------------------- 1. the long cascade on S_a-types ---

def long_cascade_types(m, a, e, nu, delta, fam, displace=True):
    """The flow of teo:cascadalarga on S_a-types (per-vector quantities), with an exact normalized
    flow and the monotone iteration (floats).  Returns (max load, max |outflow - 1|, #strata with
    lambda > 0, max violation of the bounds)."""
    K, Ls, Ps = fam
    dl = lambda n: float(delta[n]) if 0 <= n < len(delta) else 0.0
    phi = lambda n: 1.0 - dl(n) if n >= 1 else 0.0
    St, Tt = types(a, e - 1, m), types(a, e, m)
    src = {t: multi(t) for t in St}
    tgt = {t: multi(t) for t in Tt}
    arcs = [(t, u) for t in St for u in moves(t)]
    cs, ct = sum(src.values()), sum(tgt.values())
    flow, dfc = normalized_flow(src, tgt, arcs, cs, ct)
    check(dfc == 0, "normalized type flow m=%d a=%d e=%d" % (m, a, e))
    F = {k: v / ct for k, v in flow.items()}             # orbit-to-orbit flow, vector units
    s_ = 1 - cs / ct
    G = {t: 0.0 for t in Tt}
    J = {t: 0.0 for t in Tt}
    out_arcs = {}
    for (y, x), f in F.items():
        G[x] += f / tgt[x]
        if y[m] == 1 and x[m] == 1:
            J[x] += f / tgt[x]
        out_arcs.setdefault(y, []).append((x, f / src[y]))
    lower = lambda t, i: tuple(t[j] - (j == i) + (j == i - 1) for j in range(len(t)))
    upper = lambda t, i: tuple(t[j] - (j == i) + (j == i + 1) for j in range(len(t)))
    viol = 0.0
    lam = {}
    for x in Tt:                                          # stratum 1
        if x[m] == 1:
            o = lower(x, m)                               # the owner: its m lowered to m-1
            n = o[m - 1]
            sig = phi(n) / n if n else 0.0
            lam[x] = max(0.0, 1 - (1 - sig) / J[x]) if J[x] > 0 else 0.0
            viol = max(viol, lam[x] - float(Ls[0][x[m - 1]]))
    pi = {y: 0.0 for y in St if y[m] >= 1}
    for it in range(200):
        E = {}
        for x in Tt:
            if x[m] >= 2:
                y = lower(x, m)
                E[x] = x[m] * pi[y] / y[m - 1] if y[m - 1] else 0.0
                lam[x] = max(0.0, 1 - 1 / (G[x] + E[x]))
        new = {}
        for y in pi:
            l = sum(lam.get(x, 0.0) * g for x, g in out_arcs.get(y, []))
            if y[m - 1] == 0:
                check(l == 0, "source without up-edges loses flow %s" % (y,))
                new[y] = 0.0
                continue
            mu = 1 - lam.get(upper(y, m - 1), 0.0)
            new[y] = l / mu
        diff = max(abs(new[y] - pi[y]) for y in pi)
        pi = new
        if diff < 1e-15:
            break
    # bounds of lema:familia
    for y, v in pi.items():
        k, n = y[m], y[m - 1]
        P = Ps[k - 1][n] if k - 1 < len(Ps) else Fr(0)
        viol = max(viol, v - float(P))
    for x, v in lam.items():
        k = x[m]
        L = Ls[k - 1][x[m - 1]] if k - 1 < len(Ls) else Fr(0)
        viol = max(viol, v - float(L))
    nstr = len({x[m] for x, v in lam.items() if v > 0})
    # loads in R \ Q
    load = {}
    for x in Tt:
        if x[m] == 1:
            o = lower(x, m)
            n = o[m - 1]
            sig = phi(n) / n if n else 0.0
            load[("R", x)] = sig + (1 - lam[x]) * J[x]
        elif x[m] >= 2:
            load[("R", x)] = (1 - lam[x]) * (G[x] + E[x])
    # outflows of the stratum >= 1 sources
    outdev = 0.0
    for y, v in pi.items():
        o = sum((1 - lam.get(x, 0.0)) * g for x, g in out_arcs.get(y, []))
        if y[m - 1]:
            o += v * (1 - lam.get(upper(y, m - 1), 0.0))
        outdev = max(outdev, abs(o - 1))
    maxR = max(load.values())
    if not displace:
        return maxR, outdev, nstr, viol
    # displacement: w on Q_e (per vector), then the layer m-1
    t_, u_, v_ = m - 1, m - 2, m - 3
    w = {}
    for y in St:
        if y[m] != 0:
            continue
        n = y[t_]
        d = dl(n)
        if d == 0:
            continue
        if y[u_] >= nu and y[u_] >= 1:            # R2
            x = upper(y, u_)
            w[x] = w.get(x, 0.0) + x[t_] * d / y[u_]
        else:                                     # R3
            check(y[v_] >= 1, "R3 source without v %s" % (y,))
            x = upper(y, v_)
            w[x] = w.get(x, 0.0) + x[u_] * d / y[v_]
    for x, v in w.items():
        load[("Qm", x)] = 1.0                     # w(x) + copy 1 - w(x)
        check(v <= 1 + 1e-12, "w <= 1")
    for x1 in types(a, e + 1, m):
        if x1[m] or not x1[t_]:
            continue
        tot = 0.0
        for i in range(m - 1):                    # x = x1 with one (i+1) lowered to i
            if x1[i + 1] == 0:
                continue
            x = lower(x1, i + 1)
            if x not in w:
                continue
            if x[t_] >= 1:
                tot += x1[i + 1] * w[x] / (a - x[t_])
            elif i == u_:
                tot += x1[t_] * w[x] / x[u_]
        if tot:
            load[("Q", x1)] = tot
    return max(load.values()), outdev, nstr, viol


def part1():
    t0 = time.time()
    for (m, a, e) in [(5, 40, 98), (5, 44, 105)]:
        c = crow(m, a)
        s = slack(c, e)
        got = None
        for nu in range(0, a):
            delta = greedy_profile(m, a, e, nu, a)
            if delta is None:
                continue
            fam = family(sig_of(delta, a), s, a)
            if fam:
                got = (nu, delta, fam)
                break
        check(got is not None, "profile criterion at (%d,%d,%d)" % (m, a, e))
        nu, delta, fam = got
        mx, od, nstr, viol = long_cascade_types(m, a, e, nu, delta, fam)
        check(mx <= 1 + 1e-9 and od <= 1e-9 and viol <= 1e-12,
              "long cascade on types (%d,%d,%d): load %.12f out %.1e viol %.1e" % (m, a, e, mx, od, viol))
        nd = sum(1 for d in delta if 0 < d < 1)
        print("   types m=%d a=%d e=%d (profile, nu=%d, %d partial values of delta, K=%d): every "
              "load <= 1 (max %.6f), outflows 1, lambda > 0 on %d strata, bounds L_k, P_k hold"
              % (m, a, e, nu, nd, fam[0], mx, nstr))
    # the strata mechanism with several strata: hard threshold, (A) fails, the family closes at
    # K = 3 and lambda > 0 on two strata (the displacement is not needed for this check)
    m, a, e = 5, 30, 75
    c = crow(m, a)
    s = slack(c, e)
    N = 3
    while cascade_scalar(N, s) is None:
        N += 1
    fam = family(sig_of([Fr(1)] * N, a), s, a)
    check(fam is not None and (c[e] - c[e - 1]) * N * (N - 2) < 2 * c[e], "family at (5,30,75)")
    mx, od, nstr, viol = long_cascade_types(m, a, e, 0, [Fr(1)] * N, fam, displace=False)
    check(mx <= 1 + 1e-9 and od <= 1e-9 and viol <= 1e-12 and nstr >= 2, "strata at (5,30,75)")
    print("   types m=%d a=%d e=%d (hard threshold N=%d, (A) fails, scalar K=%d, family K=%d): "
          "lambda > 0 on %d strata; every load in R \\ Q <= 1 (max %.6f), outflows 1, bounds hold"
          % (m, a, e, N, cascade_scalar(N, s), fam[0], nstr, mx))
    print("   [%.0f s]" % (time.time() - t0))


# ------------------------------------------------------------ 2. the criterion ---

def part2(AE):
    t0 = time.time()
    unc, stats = {}, {'H': 0, 'P': 0}
    for a, c in rows(5, AE):
        if a < 13:
            continue
        et = 5 * a // 2
        N = 3
        st = slack(c, et)
        while cascade_scalar(N, st) is None:
            N += 1
        for e in band(5, a):
            r = criterion(5, a, e, c, Ntop=N)
            if r is None:
                unc.setdefault(a, []).append(e)
            else:
                stats[r[0]] += 1
    nunc = sum(len(v) for v in unc.values())
    check(max(unc) == 52 and all(a <= 52 for a in unc), "failures only for a <= 52")
    check(nunc == 262 or AE < 52, "262 failures")
    print("   m=5, 13 <= a <= %d: the criterion holds on the band except at %d pairs, all with "
          "a <= %d (%d pairs by the hard threshold, %d by a profile)   [%.0f s]"
          % (AE, nunc, max(unc), stats['H'], stats['P'], time.time() - t0))
    msg = "; ".join("%d:%s" % (a, compress([e - 5 * a // 2 for e in unc[a]])) for a in sorted(unc))
    print("   failures (a: offsets e - floor(5a/2)): " + msg)
    return unc


# ------------------------------------------------------ 3. the slack of [0,5]^a ---

def cos_up(x):
    return 1 - x * x / 2 + x ** 4 / 24


def cos_lo(x):
    return 1 - x * x / 2


def exp_neg_up(x, K=80):
    """upper bound for e^{-x}, x >= 0 rational."""
    s, t = Fr(0), Fr(1)
    for k in range(K + 1):
        s += t
        t = t * x / (k + 1)
    return 1 / s


def part3(AS):
    t0 = time.time()
    th2 = Fr(1, 16)                                   # theta_0 = 1/4
    # (1) phi <= 1 - (35/24) th^2 + (707/1152) th^4 <= 1 - beta th^2
    check(Fr(1, 3) * sum(Fr(k * k, 8) for k in (1, 3, 5)) == Fr(35, 24), "35/24")
    check(Fr(1, 3) * sum(Fr(k ** 4, 16 * 24) for k in (1, 3, 5)) == Fr(707, 1152), "707/1152")
    beta = Fr(35, 24) - Fr(707, 1152) * th2
    check(beta == Fr(26173, 18432), "beta")
    # (2) phi >= 1 - v, v = (35/24) th^2 <= 35/384; -log(1-v) <= v (1 + vmax/(2(1-vmax)))
    vmax = Fr(35, 24) * th2
    b = Fr(35, 24) * (1 + vmax / (2 * (1 - vmax)))
    check(vmax == Fr(35, 384) and b == Fr(25655, 16752), "b")
    # (3) 1 - cos th >= th^2 (1/2 - th^2/24) and 2 sin th sin(th/2) >= th^2 (1-th^2/6)(1-th^2/24)
    cc = Fr(1, 2) - th2 / 24
    check(cc == Fr(191, 384) and (1 - th2 / 6) * (1 - th2 / 24) >= cc, "c")
    # (4) M = phi(1/4) <= (cos_up(1/8) + cos_up(3/8) + cos_up(5/8))/3; phi decreasing on
    # [0, 2pi/5] with phi(2pi/5) = -1/6; |phi| <= 1/(6 sin(pi/5)) on [2pi/5, pi]
    M = (cos_up(Fr(1, 8)) + cos_up(Fr(3, 8)) + cos_up(Fr(5, 8))) / 3
    Mr = Fr(9113, 10000)
    check(M <= Mr, "M <= 0.9113")
    pi_lo, pi_hi = Fr(31415926, 10 ** 7), Fr(31415927, 10 ** 7)
    x = pi_lo / 5
    sin_lo = x - x ** 3 / 6
    check(1 / (6 * sin_lo) <= Fr(29, 100) and (cos_lo(Fr(1, 8)) + cos_lo(Fr(3, 8)) +
          cos_lo(Fr(5, 8))) / 3 >= Fr(29, 100), "outside bound")
    # (5) constants: (A1/A0)^2 = c^2 beta/(4 b^3)
    ratio2 = cc ** 2 * beta / (4 * b ** 3)
    sp_lo, sp_hi = Fr(17724538, 10 ** 7), Fr(17724539, 10 ** 7)
    check(sp_lo ** 2 <= pi_lo and sp_hi ** 2 >= pi_hi, "sqrt(pi)")
    A1 = Fr(2325, 10000)                              # A1 = c sqrt(pi)/(2 b^{3/2}) >= 0.2325
    check((2 * A1) ** 2 * b ** 3 <= (cc * sp_lo) ** 2, "A1 >= 0.2325")
    A0 = Fr(14875, 10000)                             # A0 = sqrt(pi/beta) <= 1.4875
    check(A0 ** 2 * beta >= sp_hi ** 2, "A0 <= 1.4875")
    # error terms at a = 200: a^{3/2} <= 2829
    a0 = 200
    B = b * a0
    Ma = Mr ** a0
    T = exp_neg_up(B / 16) * (1 / (8 * B) + 1 / (B * B))
    L = 2 * pi_hi - Fr(1, 2)
    e1 = 2829 * (2 * cc * T + 2 * L * Ma)
    e0 = 15 * L * Ma
    check(e1 <= Fr(4, 10 ** 4) and e0 <= Fr(1, 10 ** 6), "error terms at a=200")
    check(Fr(201, 200) ** 3 * Mr ** 2 < 1 and Fr(201, 200) ** 3 * exp_neg_up(b / 16) ** 2 < 1,
          "monotone error terms")
    kap = (A1 - Fr(4, 10 ** 4)) / (A0 + Fr(1, 10 ** 6))
    check(kap >= Fr(155, 1000), "kappa >= 0.155")
    # covering: N = floor(a/12) >= 17: 57600 (N+1) <= 31 N (N-3)(N-4)(N-6), i.e. F(N) >= 12(N+1)
    check(31 * 2002 * 17 >= 57600 * 18 and 31 * 2002 - 57600 > 0 and 14 * 13 * 11 == 2002,
          "covering polynomial")
    for N in range(17, 400):
        F = Fr(31 * N * (N - 3) * (N - 4) * (N - 6), 4800)
        b2 = Fr(2, (N - 1) * (N - 2))
        b3 = 3 * b2 / ((1 - b2) * (N - 4))
        ok = F >= 12 * (N + 1) and b2 <= Fr(1, N) and b3 <= b2 and \
            4 * b3 * F <= Fr(155, 1000) * (N - 6) * 1
        check(ok, "covering N=%d" % N)
        # the scalar recursion with s = 0.155/a at a = 12N .. F(N) closes by K = 4
    for a in (204, 215, 227, 250, 300, 1000):
        N = a // 12
        s = Fr(155, 1000 * a)
        check(cascade_scalar(N, s) is not None and all(disp_hard(5, a, e, N, 2 * N)
              for e in band(5, a)), "corol:criterio5todo at a=%d" % a)
    # exact values
    worst = 10.0
    for a, c in rows(5, AS):
        if a < 200:
            continue
        et = 5 * a // 2
        v = Fr((c[et] - c[et - 1]) * a, c[et])
        check(v >= Fr(155, 1000), "exact a s >= 0.155 at a=%d" % a)
        worst = min(worst, float(v))
    print("   constants exact (theta_0 = 1/4): beta = 26173/18432, b = 25655/16752, c = 191/384, "
          "M <= 0.9113, (A1/A0)^2 = %.6f, a s >= %.4f for a >= 200 (proof); exact min of a s on "
          "[200, %d]: %.4f (-> 6/35 = 0.1714 for a even); covering 12N <= a <= F(N), N = floor(a/12)"
          " >= 17   [%.0f s]" % (float(ratio2), float(kap), AS, worst, time.time() - t0))


# ---------------------------------------------------------------- 4. max-flow ---

def part4(unc, big):
    t0 = time.time()
    n = 0
    pairs = [(a, e) for a in sorted(unc) for e in unc[a]]
    if big:
        extra = [(a, e) for a in range(13, 41) for e in band(5, a) if e not in unc.get(a, [])]
        pairs += extra
    for (a, e) in pairs:
        check(D_sym(5, a, e) == 0, "D_5(%d,%d)" % (a, e))
        n += 1
    print("   D_5(a,e) by symmetrized max-flow at %d pairs (%s)   [%.0f s]"
          % (n, "the failures of the criterion" + (" and the whole band for 13 <= a <= 40" if big
                                                    else ""), time.time() - t0))


# ------------------------------------------------------------- 5. m = 7 ---

def largest_K(m, a):
    sizes = [0] * (m * a + m + 1)
    for r in range(m + 1):
        for dd, v in enumerate(crow(r, a)):
            sizes[r + dd] += v
    return sizes[Kof(m, a)] == max(sizes), sizes


def Dj_sym(m, a, k, j):
    """the j-top-layer statement at rank k (obs:capasj): sources the layers m-j+1..m of rank k,
    targets those of rank k+1, the images in the layer m-j+1 with a coordinate m-j+1; deficiency
    on S_a-types (0 iff it holds).  j = 2 is D_m(a, k-m+1)."""
    src, tgt = {}, {}
    low = m - j + 1
    for r in range(low, m + 1):
        for t in types(a, k - r, r):
            src[(r, t)] = multi(t)
        for t in types(a, k + 1 - r, r):
            if r == low and t[r] == 0:
                continue
            tgt[(r, t)] = multi(t)

    def nb(key):
        r, t = key
        out = [(r, u) for u in moves(t)]
        if r < m:
            out.append((r + 1, t + (0,)))
        return out
    return deficiency(src, tgt, nb)


def part5(big):
    t0 = time.time()
    # m = 5, a <= 12: D_5 on the band iff N_K largest (conj:Dm for m = 5 is now settled)
    agree = []
    for a in range(2, 13):
        lg, _ = largest_K(5, a)
        Db = all(D_sym(5, a, e) == 0 for e in band(5, a))
        check(lg == Db, "conj:Dm m=5 a=%d" % a)
        if lg:
            agree.append(a)
    print("   m=5, 2 <= a <= 12: D_5 holds on the band exactly for a = %s, where N_K is a largest "
          "level (with teo:L5todo: conj:Dm holds for m = 5)" % agree)
    # rank numbers of M_{5,a}: N_K the unique largest level for 13 <= a <= 150; widths
    wid = []
    from shuffle_stars6 import mulrow
    cs = [[1] for _ in range(6)]
    for a in range(1, 151):
        sz = [0] * (5 * a + 6)
        for r in range(6):
            if r:
                cs[r] = mulrow(cs[r], r)
            for dd, v in enumerate(cs[r]):
                sz[r + dd] += v
        if a < 13:
            continue
        K = Kof(5, a)
        check([k for k, v in enumerate(sz) if v == max(sz)] == [K], "N_K unique a=%d" % a)
        h = 5 * a // 2
        check(sz[K] == cs[3][h + 2] + cs[4][h + 1] + cs[5][h], "width a=%d" % a)
        if a <= 16:
            wid.append(str(sz[K]))
    print("   rank numbers of M_{5,a}, 13 <= a <= 150: N_K the unique largest level; |N_K| = %s for "
          "a = 13..16" % ", ".join(wid))
    # vectors, a = 3: the Hall obstruction {(7,y)} + {(6, y+e_j)}, y = (3,3,3)
    m, a = 7, 3
    y = (3,) * a
    S = [(7, y)] + [(6, z) for z in ups(y, 7)]
    tgt = set((7, z) for z in cube(7, a, 3 * a + 1)) | \
        set((6, z) for z in cube(6, a, 3 * a + 2) if 6 in z)
    nbr = set()
    for (r, x) in S:
        cand = [(r, z) for z in ups(x, r)] + ([(r + 1, x)] if r < m else [])
        nbr |= set(q for q in cand if q in tgt)
    check(len(S) == a + 1 and nbr == set((7, z) for z in ups(y, 7)) and len(nbr) == a,
          "Hall obstruction m=7")
    ok, _ = D_direct(7, a, 3 * a + 1)
    check(not ok, "D_7(3,10) fails (direct)")
    res = []
    for a in ([17, 21, 24] if big else [17, 21]):
        d = D_sym(7, a, 3 * a + 1)
        lg, _ = largest_K(7, a)
        check(d == 1 and lg, "m=7 a=%d: deficiency 1, N_K largest" % a)
        res.append("%d" % a)
    print("   m=7: {(7,y)} + {(6,y+e_j)}, y = (3,...,3), has a+1 elements and a neighbours (a = 3, "
          "vectors); D_7(a,3a+1) has deficiency 1 for a = %s, where N_K is a largest level: "
          "conj:Dm fails for m = 7" % ", ".join(res))
    # three top layers for m = 7
    msg = []
    for a in ([6, 10, 17, 21] if big else [10, 17]):
        lg, _ = largest_K(7, a)
        ks = range(Kof(6, a), Kof(7, a))
        bad2 = [k - 6 for k in ks if Dj_sym(7, a, k, 2) > 0]
        bad3 = [k - 6 for k in ks if Dj_sym(7, a, k, 3) > 0]
        check(lg == (not bad3), "three layers m=7 a=%d" % a)
        msg.append("a=%d (N_K %s): two layers fail at e = %s, three layers at %s"
                   % (a, "largest" if lg else "not largest", compress(bad2) or "-",
                      compress(bad3) or "-"))
    print("   m=7, the band: " + "; ".join(msg) + "   [%.0f s]" % (time.time() - t0))


# --------------------------------------------------------- 6. m = 6 (informative) ---

def part6():
    t0 = time.time()
    msg = []
    for a in (40, 60, 100, 150):
        c = crow(6, a)
        unc = [e for e in band(6, a) if criterion(6, a, e, c) is None]
        msg.append("a=%d: %s" % (a, compress([e - 3 * a for e in unc]) if unc else "none"))
    print("   m=6, uncovered offsets e - 3a of the band: %s" % "; ".join(msg))
    rng = []
    for a in range(15, 25):
        lg, _ = largest_K(6, a)
        Db = all(D_sym(6, a, e) == 0 for e in band(6, a))
        check(lg == Db, "conj:Dm m=6 a=%d" % a)
        if lg:
            rng.append(a)
    print("   m=6, 15 <= a <= 24: D_6 on the band iff N_K largest (a = %s)   [%.0f s]"
          % (compress(rng), time.time() - t0))


def main():
    t0 = time.time()
    big = "--big" in sys.argv
    AE, AS = (450, 2000) if big else (210, 400)
    print("1. the long cascade on S_a-types")
    part1()
    print("2. the criterion for m = 5")
    unc = part2(AE)
    print("3. the slack of [0,5]^a")
    part3(AS)
    print("4. computations")
    part4(unc, big)
    print("5. conj:Dm: m = 5, m = 7")
    part5(big)
    if big:
        print("6. m = 6 (informative)")
        part6()
    print("   => D_5(a,e) on the band for every a >= 13 (criterion: exact 13 <= a <= %d, analytic "
          "a >= 204; max-flow at the %d failures); with teo:L4todo, lema:capas and teo:induccion: "
          "(L_5, St_a) Sperner for every a >= 13 (a <= 12: obs:mgeneral(i))"
          % (AE, sum(len(v) for v in unc.values())))
    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all star7 checks passed")


if __name__ == "__main__":
    main()
