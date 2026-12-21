"""(St_3, St_b) is Sperner for every b (wip/round19/st3/st3.tex; companion of
scripts/shuffle_stars4.py, shuffle_stars5.py and shuffle_stars7.py, whose code it imports).

Stdlib only.  Notation (sec:estrellasestrellas): D_3 = B_3 + top, subsets of [3] as bitmasks
0..7 and top = 8 (as in shuffle_stars.py); delta_i = |D_3^b|_i = [q^i] f^b, f = 1+3q+3q^2+q^3+q^4;
p_b = first largest level of D_3^b; T(b) = floor((3b^2-7b)/(2b-3)).  Q_b = B_3^b x {0} u D_3^b x {1}
(rank |X| + t, covers in each layer and the copies (X,0) < (X,1)) is the part of Lambda_{3,b}
with R in {[3], top}, ranks shifted by 3.  X in B_3^b is *full* if its coordinates contain the
three letters.  Delta3(b,e): an injection of level e of Q_b into level e+1 along covers whose
layer-0 images are full; Delta3+(b,e): ... whose layer-0 images have a coordinate [3];
Delta3v(b,e): an injection of level e+1 into level e along covers.  Types: orbits of the
hyperoctahedral-type group S_3 wr S_b, (n0,n1,n2,n3) on B_3^b and (n0,n1,n2,n3,nT) on D_3^b.

Default run (about 40 s; exit code 1 on any failure; prints "all star9 checks passed"):
  1. rank numbers: N_k = [k=0] + 3C(b,k-1) + 3C(2b,k-2) + C(3b,k-3) + delta_{k-4} against the
     glued polynomial (b <= 30); p_b = floor((16b+2)/9) for 3 <= b <= B1 (400); D_3^b log-concave
     exactly for b >= 5 (b <= B1) and the normalized matching property of the bases
     D_3^5..D_3^9 (corol:Dab(ii)); Lambda_{3,b} unimodal, its unique largest level is N_{p_b+4},
     except N_{p_b+3} exactly for b in SPECIAL = {11..14, 17, 18, 19, 23, 28, 37} (11 <= b <= B1);
  2. on vectors (small b): lema:st3grados (degree bounds, injections avoiding one-letter vectors),
     lema:st3estratos (strata of D_3^b), the maps of lema:st3inferior built for b <= 5, the flow
     of lema:st3trivial (exact loads) for b = 4, 5, 6, lema:st3cortes (Delta3(5,e) assembled from
     matchings of Delta3(4, .)), and the type computation of Delta3+ against direct matching
     (b = 3, 4);
  3. the criterion of teo:st3cascada (hard threshold + lema:familias(ii), else the greedy
     profile + lema:familias(i); dyadic outward rounding) at p_{b-1} <= e <= p_b, 12 <= b <= B1,
     and the displacement bounds on types at a few pairs;
  4. Delta3+ by exact max-flow on types: base b = 11 (T(11) < e <= p_11 - 1) and the 73 needed
     values q_{b-1} < e <= p_b where the criterion fails (all with b <= 82, the last (82,146));
     Delta3+(b,p_b) fails exactly for b in SPECIAL, and there Delta3v(b,p_b) holds;
  5. (St_3, St_b) for b <= 10 directly (order-matchings toward the first largest level of
     Lambda_{3,b}, S_3 x S_b orbits, shuffle_stars4.ss_sperner);
  6. lema:analiticast3: every constant as a rational upper bound in exact arithmetic, E(400) and
     the denominator, monotonicity, the slack constant, corol:st3superiores; in floating point,
     the integral formula by quadrature (b = 30) and the bound against the exact values for
     400 <= b <= B2 (500).
Flags: --big (B1 = 600, B2 = 800; section 5 up to b = 12; about 1.5 minutes).
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction as Fr
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_stars import model_SS, scd_product  # noqa: E402
from shuffle_stars2 import deficiency  # noqa: E402
from shuffle_stars4 import (kuhn, glued_poly, ss_sperner, avoid_map, Da_types, Da_up,  # noqa: E402
                            nm_levels, log_concave, unimodal, first_max)
from shuffle_stars5 import sqrt_lo, sqrt_hi, PI_LO, PI_HI, exp_neg_hi, cos_bounds  # noqa: E402
from shuffle_stars7 import family, cascade_scalar, down, sig_of  # noqa: E402

BIG = "--big" in sys.argv
B1 = 600 if BIG else 400
B2 = 800 if BIG else 500
FAIL = []
TOP = 8
RK = [bin(v).count("1") for v in range(8)] + [4]


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


def multi(ns):
    r = factorial(sum(ns))
    for n in ns:
        r //= factorial(n)
    return r


def T(b):
    return (3 * b * b - 7 * b) // (2 * b - 3)


# --------------------------------------------------------------- 1. rank numbers ---

def dpolys(B):
    """D[b] = coefficients of f^b, f = 1 + 3q + 3q^2 + q^3 + q^4, for b <= B."""
    D, p = {0: [1]}, [1]
    for b in range(1, B + 1):
        q = [0] * (len(p) + 4)
        for i, c in enumerate(p):
            if c:
                q[i] += c; q[i + 1] += 3 * c; q[i + 2] += 3 * c; q[i + 3] += c; q[i + 4] += c
        D[b] = p = q
    return D


def lam_levels(b, d):
    def C(n, k):
        return comb(n, k) if 0 <= k <= n else 0
    return [int(k == 0) + 3 * C(b, k - 1) + 3 * C(2 * b, k - 2) + C(3 * b, k - 3)
            + (d[k - 4] if 4 <= k <= 4 * b + 4 else 0) for k in range(4 * b + 5)]


def part1(D):
    t0 = time.time()
    for b in range(1, 31):
        check(tuple(lam_levels(b, D[b])) == glued_poly(3, b), "N_k formula b=%d" % b)
    pb = {b: first_max(D[b]) for b in range(1, B1 + 1)}
    check(all(pb[b] == (16 * b + 2) // 9 for b in range(3, B1 + 1)), "p_b formula")
    check(all(log_concave(D[b]) == (b >= 5) for b in range(1, B1 + 1)), "LC exactly for b>=5")
    check(all(not nm_levels(Da_types(3, b), Da_up) for b in range(5, 10)), "PEN bases D_3^5..9")
    spec = []
    for b in range(11, B1 + 1):
        N = lam_levels(b, D[b])
        check(unimodal(N), "Lambda_{3,%d} unimodal" % b)
        j = first_max(N)
        check(j in (pb[b] + 3, pb[b] + 4) and N[j - 1] < N[j] > N[j + 1],
              "unique largest level b=%d" % b)
        if j == pb[b] + 3:
            spec.append(b)
    print("   N_k = glued polynomial (b <= 30); p_b = floor((16b+2)/9) (3 <= b <= %d); D_3^b LC "
          "exactly for b >= 5; PEN of D_3^5..D_3^9" % B1)
    print("   Lambda_{3,b} unimodal; its unique largest level is N_{p_b+3} exactly for b in %s, else "
          "N_{p_b+4} (11 <= b <= %d)   [%.0f s]" % (spec, B1, time.time() - t0))
    return pb, spec


# ------------------------------------------------------------------ types ---

def L3types(b, d):
    out = {}
    for n3 in range(min(b, d // 3) + 1):
        for n2 in range(min(b - n3, (d - 3 * n3) // 2) + 1):
            n1 = d - 3 * n3 - 2 * n2
            if 0 <= n1 and n1 + n2 + n3 <= b:
                t = (b - n1 - n2 - n3, n1, n2, n3)
                out[t] = multi(t) * 3 ** (n1 + n2)
    return out


def L4types(b, d):
    out = {}
    for nt in range(min(b, d // 4) + 1):
        for t in L3types(b - nt, d - 4 * nt):
            u = t + (nt,)
            out[u] = multi(u) * 3 ** (t[1] + t[2])
    return out


def t_up(t):
    out = []
    for i in range(len(t) - 1):
        if t[i]:
            u = list(t); u[i] -= 1; u[i + 1] += 1
            out.append(tuple(u))
    return out


def t_dn(t):
    out = []
    for i in range(1, len(t)):
        if t[i]:
            u = list(t); u[i] -= 1; u[i - 1] += 1
            out.append(tuple(u))
    return out


def delta_plus(b, e):
    """deficiency of Delta3+(b,e) by exact max-flow on types (0 iff it holds)."""
    src = {(0, t): w for t, w in L3types(b, e).items()}
    src.update({(1, t): w for t, w in L4types(b, e - 1).items()})
    tgt = {(0, t): w for t, w in L3types(b, e + 1).items() if t[3] >= 1}
    tgt.update({(1, t): w for t, w in L4types(b, e).items()})

    def nb(k):
        out = [(k[0], u) for u in t_up(k[1])]
        if k[0] == 0:
            out.append((1, k[1] + (0,)))
        return out
    return deficiency(src, tgt, nb)


def delta_down(b, e):
    """deficiency of Delta3v(b,e): level e+1 of Q_b into level e."""
    src = {(0, t): w for t, w in L3types(b, e + 1).items()}
    src.update({(1, t): w for t, w in L4types(b, e).items()})
    tgt = {(0, t): w for t, w in L3types(b, e).items()}
    tgt.update({(1, t): w for t, w in L4types(b, e - 1).items()})

    def nb(k):
        out = [(k[0], u) for u in t_dn(k[1])]
        if k[0] == 1 and k[1][4] == 0:
            out.append((0, k[1][:4]))
        return out
    return deficiency(src, tgt, nb)


# ---------------------------------------------------------------- vectors ---

def vrank(X):
    return sum(RK[v] for v in X)


def vup(v):
    if v == TOP:
        return []
    if v == 7:
        return [TOP]
    return [v | 1 << i for i in range(3) if not v >> i & 1]


def vdn(v):
    if v == TOP:
        return [7]
    return [v & ~(1 << i) for i in range(3) if v >> i & 1]


def ups_vec(X):
    return [X[:j] + (w,) + X[j + 1:] for j in range(len(X)) for w in vup(X[j])]


def letters(X):
    m = 0
    for v in X:
        if v != TOP:
            m |= v
    return m


def full(X):
    return letters(X) == 7


def one_letter(X):
    return TOP not in X and letters(X) in (1, 2, 4)


def level(vals, b, d):
    return [X for X in itertools.product(vals, repeat=b) if vrank(X) == d]


def match(src, tgt, nbrs):
    pos = {x: i for i, x in enumerate(tgt)}
    adj = [[pos[y] for y in nbrs(x) if y in pos] for x in src]
    ok, mL = kuhn(len(src), adj, len(tgt))
    return ({x: tgt[mL[i]] for i, x in enumerate(src)} if ok else None)


def U_sources(b, e):
    return [(0, X) for X in level(range(8), b, e)] + [(1, X) for X in level(range(9), b, e - 1)]


def U_up(p):
    t, X = p
    out = [(t, Y) for Y in ups_vec(X) if t == 1 or TOP not in Y]
    if t == 0:
        out.append((1, X))
    return out


def delta_vec(b, e, cond=full):
    """a matching of Delta3(b,e) (cond = full) or Delta3+ (cond = has a 7) on vectors, or None."""
    src = U_sources(b, e)
    tgt = [(0, X) for X in level(range(8), b, e + 1) if cond(X)]
    tgt += [(1, X) for X in level(range(9), b, e)]
    return match(src, tgt, U_up)


def is_cover(p, q):
    return q in U_up(p)


def part2():
    t0 = time.time()
    # lema:st3grados and lema:st3estratos
    for b in (3, 4):
        Db = list(itertools.product(range(9), repeat=b))
        lows = lambda X: [X[:j] + (w,) + X[j + 1:] for j in range(b) for w in vdn(X[j])]
        check(all(len(lows(X)) <= vrank(X) for X in Db), "lower covers <= rank")
        check(all(len(ups_vec(X)) >= 3 * b - vrank(X) for X in Db), "upper covers >= 3b - rank")
        check(all(sum(not one_letter(Y) for Y in ups_vec(X)) == 2 * b
                  for X in Db if one_letter(X)), "one-letter: 2b covers off the one-letter set")
        check(all(not one_letter(Y) for X in Db if not one_letter(X) and any(X)
                  for Y in ups_vec(X)), "one-letter vectors and 0 form a down-set")
        for X in Db:
            k, n3 = X.count(TOP), X.count(7)
            low = lows(X)
            drop = [Y for Y in low if Y.count(TOP) == k - 1]
            check(len(drop) == k and all(Y.count(7) == n3 + 1 for Y in drop)
                  and all(Y.count(TOP) == k for Y in low if Y not in drop), "strata (i)")
            if k:
                check(all(Y.count(TOP) in (k, k + 1) for Y in ups_vec(X)), "strata (ii)")
                check(all((Y.count(TOP) == k + 1) == (Y.count(7) == n3 - 1)
                          for Y in ups_vec(X)), "strata (ii) raises")
            if not k:
                n2 = sum(RK[v] == 2 for v in X)
                check(vrank(X) <= b + n2 + 2 * n3, "|y| <= b + n2 + 2 n3")
        for e in range(1, (3 * b + 1) // 2 + 1):
            check(match(level(range(9), b, e - 1), level(range(9), b, e), ups_vec) is not None,
                  "D-injection b=%d e=%d" % (b, e))
            if 2 <= e <= b:
                tg = [X for X in level(range(9), b, e) if not one_letter(X)]
                check(match(level(range(9), b, e - 1), tg, ups_vec) is not None,
                      "D-injection avoiding one-letter b=%d e=%d" % (b, e))
    print("   lema:st3grados, lema:st3estratos on vectors (b <= 4)")
    # lema:st3inferior: the maps of the proof, b = 3..5
    nmaps = 0
    for b in (3, 4, 5):
        E, rank, upf = model_SS(3, b)
        lev = {}
        for x in E:
            lev.setdefault(rank(x), []).append(x)
        scd = {n: {} for n in (b, 2 * b, 3 * b)}
        for n in scd:
            ch = [[()]]
            for _ in range(n):
                ch = scd_product(ch, [[(0,), (1,)]])
            for c in ch:
                for x, y in zip(c, c[1:]):
                    scd[n][x] = y
        def bits(R, X):
            ls = [i for i in range(3) if R >> i & 1]
            return tuple(X[j] >> i & 1 for i in ls for j in range(b))
        def unbits(R, v):
            ls = [i for i in range(3) if R >> i & 1]
            return tuple(sum(v[k * b + j] << ls[k] for k in range(len(ls))) for j in range(b))
        for k in range(0, b + 2):
            i = k - 1
            Dsrc = [x[1:] for x in lev.get(k, []) if x[0] == TOP]
            Dmap = match(Dsrc, [x[1:] for x in lev.get(k + 1, []) if x[0] == TOP], ups_vec) \
                if Dsrc else {}
            psi = {}
            if 2 * i >= b and i >= 2:
                ok, am = avoid_map(b, i)
                psi = am
            mu = {}
            for x in lev[k]:
                R, X = x[0], x[1:]
                if R == 0:
                    mu[x] = (1,) + X
                elif R == TOP:
                    mu[x] = (TOP,) + Dmap[X]
                elif R == 7 or 2 * i < b:
                    mu[x] = (R,) + unbits(R, scd[b * RK[R]][bits(R, X)])
                elif RK[R] == 1:
                    mu[x] = ({1: 3, 2: 6, 4: 5}[R],) + X
                else:
                    ls = [l for l in range(3) if R >> l & 1]
                    code = tuple((X[j] >> ls[0] & 1) | (X[j] >> ls[1] & 1) << 1 for j in range(b))
                    im = psi[code]
                    mu[x] = (R,) + tuple((im[j] & 1) << ls[0] | (im[j] >> 1 & 1) << ls[1]
                                         for j in range(b))
            check(len(set(mu.values())) == len(mu) and all(mu[x] in upf(x) for x in mu),
                  "lower part b=%d k=%d" % (b, k))
            nmaps += 1
    print("   lema:st3inferior: %d maps N_k -> N_{k+1} (k <= b+1, b = 3,4,5) built as in the proof"
          % nmaps)
    # lema:st3trivial: the flow on the layer B_3^b (exact loads), b = 4, 5
    nf = 0
    for b in (4, 5, 6):
        for e in range(b - 1, T(b) + 1):
            load = {}
            for X in level(range(8), b, e):
                L = letters(X)
                if L == 7:
                    cov = ups_vec(X)
                    cov = [Y for Y in cov if TOP not in Y]
                    check(len(cov) == 3 * b - e and all(full(Y) for Y in cov), "full covers")
                    for Y in cov:
                        load[Y] = load.get(Y, 0) + Fr(1, 3 * b - e)
                elif L in (3, 5, 6):
                    m = 7 & ~L
                    for j in range(b):
                        Y = X[:j] + (X[j] | m,) + X[j + 1:]
                        load[Y] = load.get(Y, 0) + Fr(1, b)
                else:
                    check(e <= b, "one-letter only for e <= b")
            check(max(load.values()) <= 1, "trivial loads b=%d e=%d" % (b, e))
            nf += 1
    print("   lema:st3trivial: the flow on B_3^b has loads <= 1 (%d pairs, b = 4, 5, 6)" % nf)
    # lema:st3cortes: Delta3(6,e) assembled from matchings of Delta3(5,.)
    b = 4
    M5 = {e: delta_vec(b, e) for e in range(2, 7)}
    D5 = {d: match(level(range(9), b, d), level(range(9), b, d + 1), ups_vec) for d in (0, 1)}
    good = [e for e in (5, 6) if all(M5.get(e - j) for j in range(4)) and D5.get(e - 5)]
    built = 0
    for e in good:
        mu = {}
        for (t, X) in U_sources(b + 1, e):
            c, Xp = X[-1], X[:-1]
            if c == TOP:
                img = (1, D5[e - 5][Xp] + (TOP,))
            else:
                tt, Y = M5[e - RK[c]][(t, Xp)]
                img = (tt, Y + (c,))
            mu[(t, X)] = img
        ok = len(set(mu.values())) == len(mu) and all(is_cover(p, q) for p, q in mu.items())
        ok &= all(full(q[1]) for q in mu.values() if q[0] == 0)
        check(ok, "cuts: Delta3(5,%d)" % e)
        built += 1
    check(built == 2, "cuts: enough pairs")
    print("   lema:st3cortes: Delta3(5,e) built from matchings of Delta3(4,.) for e in %s"
          % good)
    # symmetrization: Delta3+ on types against vectors
    for b in (3, 4):
        for e in range(1, 3 * b + 2):
            v = delta_vec(b, e, cond=lambda X: 7 in X) is not None
            check(v == (delta_plus(b, e) == 0), "types vs vectors b=%d e=%d" % (b, e))
    print("   Delta3+ on types = direct matching on vectors (b = 3, 4, all e)   [%.0f s]"
          % (time.time() - t0))


# ----------------------------------------------------------- 3. the criterion ---

def hard(b, e, s):
    """hard threshold N: (G1)-(G2) for d = [n < N] and lema:familias(ii).  Returns (N, K)."""
    for N in range(3, b):
        L = e + 1 - b - 2 * N                   # ell(N-1)
        if L < 3 * N:
            return None
        if 9 * N * (N + 1) > L * (L - 1):
            continue
        K = cascade_scalar(N, s)
        if K:
            return N, K
    return None


def profile(b, e):
    """the greedy profile: d(n) = min(1, ell(n) kappa(n+1) / (3(n+1))) rounded down, d = 0 if
    ell(n) < 1; kappa(q) = min(1, (ell(q)+1)/(3(q+1))).  None unless d(0..2) = 1."""
    ell = lambda n: e - 1 - b - 2 * n
    kap = lambda q: min(Fr(1), Fr(ell(q) + 1, 3 * (q + 1)))
    d = []
    for n in range(b + 2):
        if ell(n) < 1:
            d.append(Fr(0))
            continue
        x = Fr(ell(n), 3 * (n + 1)) * kap(n + 1)
        d.append(Fr(1) if x >= 1 else down(x))
    return d if all(x == 1 for x in d[:3]) else None


def disp_ok(b, e, d):
    """(G1), (G2) of teo:st3cascada, exact."""
    ell = lambda n: e - 1 - b - 2 * n
    for n in range(b + 1):
        if d[n] > 0 and ell(n) < 1:
            return False
    for q in range(1, b + 1):
        om = 3 * q * d[q - 1] / ell(q - 1) if d[q - 1] > 0 else Fr(0)
        if om > 0 and (om > 1 or om * 3 * (q + 1) > ell(q) + 1):
            return False
    return True


def criterion(b, e, d_):
    s = down(Fr(d_[e] - d_[e - 1], d_[e]))
    if s <= 0:
        return None
    h = hard(b, e, s)
    if h:
        return ('H',) + h
    d = profile(b, e)
    if d is None or not disp_ok(b, e, d):
        return None
    f = family(sig_of(d, b), s, b)
    return ('P', f[0]) if f else None


def disp_types(b, e, d):
    """the displacement on types, per element, exactly: w(x) for x in Q_e (layer 1) and the
    forwarded load at x' in Q^+_{e+1} (layer 0); returns (max w, max load)."""
    W = {}
    for t in L3types(b, e):
        n0, n1, n2, n3 = t
        W[t] = Fr(3 * n3) * d[n3 - 1] / (n2 + 1) if n3 >= 1 and d[n3 - 1] > 0 else Fr(0)
        if n3 >= 1 and d[n3 - 1] > 0:
            src = (n0, n1, n2 + 1, n3 - 1)        # its senders, each with n_2 >= ell(n3 - 1)
            check(src[2] >= e - 1 - b - 2 * src[3] >= 1, "displacement route exists")
    mw, ml = max(W.values()), Fr(0)
    for t in L3types(b, e + 1):
        n0, n1, n2, n3 = t
        if n3 >= 1:
            x = (n0, n1, n2 + 1, n3 - 1)
            if x in W and W[x] > 0:
                ml = max(ml, 3 * n3 * W[x] / x[2])
    return mw, ml


def part3(D, pb):
    """the criterion at p_{b-1} <= e <= p_b (the upper values and the value p_{b-1}, needed after
    a special b), 12 <= b <= B1."""
    t0 = time.time()
    crit, kinds = {}, {'H': 0, 'P': 0, None: 0}
    for b in range(12, B1 + 1):
        for e in range(pb[b - 1], pb[b] + 1):
            c = criterion(b, e, D[b])
            crit[(b, e)] = c
            kinds[c[0] if c else None] += 1
    print("   criterion at p_{b-1} <= e <= p_b (12 <= b <= %d): %d by the hard threshold, %d by "
          "the profile, %d fail   [%.0f s]" % (B1, kinds['H'], kinds['P'], kinds[None],
                                             time.time() - t0))
    for (b, e) in [(60, 107), (82, 146), (100, 178), (300, pb[300])]:
        d = profile(b, e)
        mw, ml = disp_types(b, e, d)
        check(mw <= 1 and ml <= 1, "displacement on types (%d,%d)" % (b, e))
    print("   displacement on types at (60,107), (82,146), (100,178), (300,%d): w <= 1, forwarded "
          "loads <= 1" % pb[300])
    return crit


# ------------------------------------------------------ 4. max-flow on types ---

def part4(D, pb, crit, spec_rank):
    t0 = time.time()
    b0 = 11
    q = {b0: pb[b0] - 1}
    check(all(delta_plus(b0, e) == 0 for e in range(T(b0) + 1, q[b0] + 1)), "base b=11")
    check(delta_plus(b0, pb[b0]) > 0 and delta_down(b0, pb[b0]) == 0, "b=11 special")
    special, comp = [b0], []
    for b in range(b0 + 1, B1 + 1):
        q[b] = pb[b]
        for e in range(q[b - 1] + 1, pb[b] + 1):
            if crit[(b, e)]:
                continue
            comp.append((b, e))
            if delta_plus(b, e) > 0:
                check(e == pb[b], "Delta3+ fails below p_b: (%d,%d)" % (b, e))
                q[b] = pb[b] - 1
                special.append(b)
                check(delta_down(b, pb[b]) == 0, "Delta3v(%d,p_b)" % b)
    check(special == spec_rank, "special b = those with first largest level p_b + 3")
    check(all(e > T(b) for b, e in comp), "computed pairs above T(b)")
    print("   needed values where the criterion fails: %d pairs, the last %s" % (len(comp), comp[-5:]))
    print("   Delta3+ by max-flow: base b = 11, e = %d..%d, and those %d pairs; Delta3+(b,p_b) fails "
          "exactly for b in %s, and Delta3v(b,p_b) holds there   [%.0f s]"
          % (T(b0) + 1, q[b0], len(comp), special, time.time() - t0))
    return q, special


# ------------------------------------------------------- 5. small b directly ---

def part5():
    t0 = time.time()
    out = []
    for b in range(1, (13 if BIG else 11)):
        ok, j, sizes, bad = ss_sperner(3, b)
        check(ok, "(St_3,St_%d) order-matchings" % b)
        out.append((b, j, sizes[j]))
    print("   (St_3,St_b) order-matchings toward the first largest level, b <= %d: %s   [%.0f s]"
          % (out[-1][0], out[3:], time.time() - t0))


# ----------------------------------------------------------- 6. analytic lemma ---

def analytic(D, pb):
    t0 = time.time()
    w = [Fr(1, 9), Fr(3, 9), Fr(3, 9), Fr(1, 9), Fr(1, 9)]
    mu = sum(r * w[r] for r in range(5))
    E = lambda g: sum(w[r] * g(r - mu) for r in range(5))
    s2, m3, m4 = E(lambda y: y ** 2), E(lambda y: y ** 3), E(lambda y: y ** 4)
    a3, a5 = E(lambda y: abs(y) ** 3), E(lambda y: abs(y) ** 5)
    k4 = m4 - 3 * s2 ** 2
    tau = Fr(1, 2) - m3 / (2 * s2)
    check((mu, s2, m3, m4, k4, tau) == (Fr(16, 9), Fr(104, 81), Fr(470, 729), Fr(9164, 2187),
                                         Fr(-1652, 2187), Fr(233, 936)), "moments, tau")
    check((a3, a5) == (Fr(14480, 6561), Fr(4460144, 531441)), "absolute moments")
    P = lambda u: 1 - Fr(208, 81) * u + Fr(212, 81) * u ** 2 - Fr(96, 81) * u ** 3 + Fr(16, 81) * u ** 4
    for c in [Fr(0), Fr(1), Fr(-1), Fr(1, 3), Fr(-2, 7), Fr(5, 11)]:
        c2, c3, c4 = 2 * c * c - 1, 4 * c ** 3 - 3 * c, 8 * c ** 4 - 8 * c * c + 1
        check(81 * P(1 - c) == 5 + 8 * c + 20 * c ** 2 + 32 * c ** 3 + 16 * c ** 4
              == 21 + 32 * c + 18 * c2 + 8 * c3 + 2 * c4, "|f|^2 identity")
    # P'(u) = (8/81)(u-2)(8u^2-20u+13), the quadratic has negative discriminant: P decreasing
    for u in [Fr(0), Fr(1, 2), Fr(3, 2), Fr(7, 3)]:
        check(Fr(-208, 81) + Fr(424, 81) * u - Fr(288, 81) * u ** 2 + Fr(64, 81) * u ** 3
              == Fr(8, 81) * (u - 2) * (8 * u * u - 20 * u + 13), "P' factorization")
    check(20 ** 2 < 4 * 8 * 13, "discriminant")
    th = Fr(2, 5)
    c0 = s2 / 2 * (1 - th ** 2 * (Fr(1, 12) + Fr(53, 104)))
    check(c0 == Fr(18356, 31590) and c0 >= Fr(581, 1000) and Fr(212, 416) == Fr(53, 104)
          and th ** 2 / 2 <= Fr(208, 424), "c0")
    clo, chi_ = cos_bounds(th)
    M = Fr(9018, 10000)
    check(P(1 - chi_) <= M ** 2, "M: |chi| <= 0.9018 on [2/5, pi]")
    K5 = a5 / 120 + s2 * m3 / 12 + th * (s2 * m4 / 48 + a3 ** 2 / 72
                                         + s2 ** 3 / (24 * (1 - s2 * th ** 2 / 2)))
    K5d = Fr(2502, 10000)
    check(K5 <= K5d and s2 * th ** 2 / 2 < 1, "K5 <= 0.2502")
    k3 = m3 / 6 + th * abs(k4) / 24 + th ** 2 * K5d
    k4b = abs(k4) / 24 + th * K5d
    S, Sh, MAB = Fr(7, 3), Fr(133, 27), Fr(25, 18)
    grid = [Fr(k, 9) for k in range(-11, 7)]
    check(max(abs(2 * s + 1) for s in grid) == S and max(abs(s) ** 3 + abs(s + 1) ** 3
          for s in grid) == Sh and max(max(s * s, (s + 1) ** 2) / 2 for s in grid) == MAB,
          "s-range constants")
    s2pi_lo, s2pi_hi = sqrt_lo(2 * PI_LO), sqrt_hi(2 * PI_HI)
    sig_lo, sig_hi = sqrt_lo(s2), sqrt_hi(s2)
    G112 = Fr(945, 32) * sqrt_hi(PI_HI)
    c0d = Fr(581, 1000)
    c0_55 = c0d ** 5 * sqrt_lo(c0d)
    A1 = [15 * abs(k4) * S / (48 * s2 ** 2), 15 * K5d / s2 ** 2, 105 * m3 ** 2 * S / (144 * s2 ** 3),
          105 * m3 * abs(k4) / (144 * s2 ** 3),
          s2 * sig_hi * k3 ** 3 * G112 / (6 * s2pi_lo * c0_55),
          (MAB ** 2 / 2 + 5 * m3 * Sh / (12 * s2)) / s2]
    A15 = (128 * m3 * K5d + 384 * k4b ** 2) / (s2pi_lo * s2 ** 3 * sig_lo)
    a1, a15 = Fr(51, 10), Fr(46, 10)
    check(sum(A1) <= a1 and A15 <= a15, "E: 1/b and b^{-3/2} coefficients")
    b = 400
    V = s2 * b
    Lam = V * sqrt_hi(V) / s2pi_lo
    eC = Lam * (2 / V * exp_neg_hi(V * th ** 2 / 2)
                + b * m3 / 6 * exp_neg_hi(V * th ** 2 / 4) * Fr(3, 4) * sqrt_hi(PI_HI)
                / ((V / 4) ** 2 * sqrt_lo(V / 4)))
    eE = Lam * 4 * (PI_HI - th) * M ** b
    Eb = a1 / b + a15 / (b * sqrt_lo(b)) + eC + eE
    check(Eb <= Fr(134, 10000) and Fr(134, 10000) < Fr(25, 936), "E(400) <= 0.0134 < 25/936")
    check(M ** 2 * Fr(401, 400) ** 3 < 1 and V * th ** 2 > 1, "tail terms decreasing")
    den = sqrt_hi(s2 / (2 * c0d)) + 2 * (PI_HI - th) * M ** b * sqrt_hi(V / (2 * PI_LO))
    check(den <= Fr(1052, 1000), "denominator <= 1.052")
    c1 = (Fr(25, 936) - Fr(134, 10000)) / (Fr(1052, 1000) * s2)
    check(c1 >= Fr(98, 10000), "slack constant >= 0.0098")
    # corol:st3superiores: 25 b <= 0.0098 (0.13 b)^4 for b >= 401, and N - 6 >= 0.13 b
    check(Fr(98, 10000) * Fr(13, 100) ** 4 * 401 ** 3 >= 25 and Fr(115, 100) * 401 >= 346,
          "corol:st3superiores inequality")
    print("   exact: E(400) <= %.5f < 25/936 = %.5f, denominator <= %.4f, slack*b >= %.4f; "
          "c0 = %.4f, M = 0.9018, K5 <= 0.2502" % (float(Eb), 25 / 936, float(den), float(c1),
                                                  float(c0)))
    # floating point: quadrature and the bound against exact values
    chi = lambda t: complex(sum(c * math.cos(k * t) for k, c in enumerate([1, 3, 3, 1, 1])),
                            sum(c * math.sin(k * t) for k, c in enumerate([1, 3, 3, 1, 1]))) / 9 \
        * complex(math.cos(16 * t / 9), -math.sin(16 * t / 9))
    bq = 30
    n = 20000
    h = 2 * math.pi / n
    for e in (pb[bq], pb[bq] + 1):
        sq = 16 * bq / 9 - e
        I0 = sum((chi(-math.pi + (i + .5) * h) ** bq * complex(math.cos(sq * (-math.pi + (i + .5) * h)),
                  math.sin(sq * (-math.pi + (i + .5) * h)))).real for i in range(n)) * h
        check(abs(I0 - 2 * math.pi * D[bq][e] / 9 ** bq) < 1e-9 * I0, "integral formula b=30")
    worst = 0.0
    for b in range(400, B2 + 1):
        p = (16 * b + 2) // 9
        dd = D[b] if b in D else None
        if dd is None:
            continue
        for e in (p, p + 1):
            s = 16 * b / 9 - e
            V = float(s2) * b
            LI = V ** 1.5 * float(Fr(dd[e] - dd[e - 1], 9 ** b)) * math.sqrt(2 * math.pi)
            Eb = float(a1) / b + float(a15) / b ** 1.5
            worst = max(worst, abs(LI - (s + float(tau))) * b)
            check(abs(LI - (s + float(tau))) <= Eb, "analytic bound vs exact b=%d" % b)
    print("   integral formula by quadrature (b = 30); |Lambda I_1 - (s+tau)| <= %.2f/b against the "
          "exact values (400 <= b <= %d) vs the bound %.1f/b   [%.0f s]"
          % (worst, B2, float(a1), time.time() - t0))


# ------------------------------------------------------------------- main ---

def main():
    t0 = time.time()
    D = dpolys(max(B1, B2))
    print("1. rank numbers")
    pb, spec = part1(D)
    print("2. vectors")
    part2()
    print("3. the criterion of teo:st3cascada")
    crit = part3(D, pb)
    print("4. max-flow on types")
    q, special = part4(D, pb, crit, spec)
    print("5. small b")
    part5()
    print("6. lema:analiticast3")
    analytic(D, pb)
    print("   => Delta3(b,e) for 11 <= b and b-1 <= e <= q_b (corol:st3reduccion: base b = 11, "
          "computed pairs, criterion b <= %d, analytic b >= 401); with teo:st3reduccion and b <= 10: "
          "(St_3, St_b) and (St_b, St_3) Sperner for every b" % B1)
    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("%d FAILURES" % len(FAIL))
        sys.exit(1)
    print("all star9 checks passed")


if __name__ == "__main__":
    main()
