"""(L_3, St_a) and the two-cube statement of sec:estrellas, by symmetrization
(wip/round14/cubos/cubos.tex; companion of scripts/shuffle_stars.py).

Stdlib only.  Notation of the paper: Q = [0,2]^a, R = [0,3]^a, X_d = vectors of X with sum d;
P_a = Q x {0} u R x {1} (layers 2 and 3 of M_{3,a}, rank |x| + t).  The two-cube statement
D(a,e): the bipartite graph with sources Q_e + R_{e-1}, targets Q_{e+1} + R_e (covers inside
each cube and the copy x -> x of Q_e into R_e) has a matching saturating the sources.
H(a,e) ("quaternary trinomial lemma"): an injection R_{e-1} -> R_e along covers whose images
all have a coordinate 3; H(a,e) implies D(a,e) (copy all of Q_e).

Method (lema:simetrizacion of cubos.tex): every graph below is invariant under the symmetric
group S_a permuting coordinates; a source-saturating matching exists iff the quotient
transportation problem on S_a-orbits ("types" = multiplicity vectors (n_0,...,n_r)), with
supplies/capacities the orbit sizes (multinomials) and an arc whenever some edge joins the two
orbits, has a flow saturating the supplies.  Checked by exact integer max-flow (Dinic).

Default run (< 2 min, exit code 1 on any failure):
  1. the symmetrized test agrees with direct bipartite matching (D for a <= 6, H for a <= 6,
     order-matchings of M_{m,a} for small (m,a));
  2. D(a,e) holds for a <= e <= floor(3a/2) when 5 <= a <= AD (AD = 40), and fails at
     e = floor(3a/2)+1; for a = 3,4 it fails at e = floor(3a/2); for a = 1,2 it holds; D(a,e)
     holds at the top values floor(3(a-1)/2) < e <= floor(3a/2) for AD < a <= AT (AT = 150), so
     by the reduction (cor:reduccion, Lean Cubos.reduction_upto) D holds on the whole range for
     5 <= a <= AT, and (L_3, St_a) is Sperner for a <= AT;
  3. H(a,e) holds exactly for a+2 <= e <= floor(3a/2) when 7 <= a <= AH (AH = 40);
  4. P_a has the normalized matching property between all consecutive levels, a <= AN (= 25);
  5. the slicing lemma (lema:cortes), run: for a <= 7 the matchings of D(a,e),
     e <= floor(3(a-1)/2), are built from those of D(a-1, e-c), c = 0,1,2, and the SCD of
     [0,3]^(a-1), and checked;
  6. the counting inequality (prop:conteo): |Q_e|-|Q_{e+1}| <= |R_e|-|R_{e-1}| for
     a <= e <= floor(3a/2) and 5 <= a <= 600 (exact), fails at the top for a = 3, 4; the
     bracket facts used in its proof (bracket bottoms, the (A,B) family) for a <= 6; the
     family bound >= 3^a for 36 <= a <= 300 and the entropy bound for 140 <= a <= 5000
     (the proof needs a >= 140 only); hence the rank numbers of M_{3,a} increase up to N_K
     and decrease after it, for every a >= 5;
  7. (L_m, St_a) by symmetrized order-matchings toward the first largest level (whole lattice;
     levels >= K by lema:mitadsuperior): m = 3, a <= 50; m = 4, a <= 25; m = 5, a <= 18;
     m = 6, a <= 14; m = 7, a <= 11; m = 8, a <= 10; and the largest levels of (L_3, St_a).
Flags: --big  (AD = 100, AT = 400, AH = 100, AN = 40; m = 3..10 with
       a <= 100, 50, 30, 20, 16, 13, 11, 10; about 40 min);  --top N  (AT = N).
"""
import itertools
import os
import sys
import time
from collections import deque
from math import comb, factorial, log2

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(100000)
from shuffle_stars import two_cube, kuhn, scd_product  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


# ------------------------------------------------------------------ max-flow ---

class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]

    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])

    def maxflow(self, s, t):
        flow = 0
        while True:
            lv = [-1] * self.n
            lv[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v, c, _ in self.g[u]:
                    if c > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1
                        q.append(v)
            if lv[t] < 0:
                return flow
            it = [0] * self.n
            while True:            # iterative blocking-flow search
                stack, path = [s], []
                found = False
                while stack:
                    u = stack[-1]
                    if u == t:
                        found = True
                        break
                    adv = False
                    while it[u] < len(self.g[u]):
                        e = self.g[u][it[u]]
                        if e[1] > 0 and lv[e[0]] == lv[u] + 1:
                            stack.append(e[0]); path.append((u, it[u])); adv = True
                            break
                        it[u] += 1
                    if not adv:
                        stack.pop()
                        if path:
                            pu, _ = path.pop()
                            it[pu] += 1
                        lv[u] = -1
                if not found:
                    break
                f = min(self.g[u][i][1] for u, i in path)
                for u, i in path:
                    e = self.g[u][i]
                    e[1] -= f
                    self.g[e[0]][e[2]][1] += f
                flow += f


def multi(ns):
    r = factorial(sum(ns))
    for n in ns:
        r //= factorial(n)
    return r


def deficiency(src, tgt, nbrs):
    """src, tgt: dict key -> weight; nbrs(key) -> target keys.  Returns
    sum(src) - maxflow of the transportation problem (0 iff saturating)."""
    keys = list(src) + list(tgt)
    pos = {}
    for k in src:
        pos[("s", k)] = len(pos)
    for k in tgt:
        pos[("t", k)] = len(pos)
    s, t = len(pos), len(pos) + 1
    D = Dinic(len(pos) + 2)
    big = sum(src.values()) + 1
    for k, w in src.items():
        D.add(s, pos[("s", k)], w)
        for k2 in nbrs(k):
            if k2 in tgt:
                D.add(pos[("s", k)], pos[("t", k2)], big)
    for k, w in tgt.items():
        D.add(pos[("t", k)], t, w)
    return sum(src.values()) - D.maxflow(s, t)


# --------------------------------------------------------------------- types ---

_TY = {}


def types(a, d, r):
    """Multiplicity vectors (n_0..n_r) of vectors of [0,r]^a with sum d."""
    key = (a, d, r)
    if key in _TY:
        return _TY[key]
    out = []

    def rec(i, left, tot, cur):
        if i == 0:
            if tot == d:
                out.append(tuple([left] + cur[::-1]))
            return
        for k in range(left + 1):
            if tot + i * k > d:
                break
            rec(i - 1, left - k, tot + i * k, cur + [k])
    if 0 <= d <= r * a:
        rec(r, a, 0, [])
    _TY[key] = out
    return out


def moves(t):
    """Types reachable by raising one coordinate (value i -> i+1)."""
    for i in range(len(t) - 1):
        if t[i]:
            u = list(t)
            u[i] -= 1
            u[i + 1] += 1
            yield tuple(u)


def D_sym(a, e):
    src = {("Q", t): multi(t) for t in types(a, e, 2)}
    src.update({("R", t): multi(t) for t in types(a, e - 1, 3)})
    tgt = {("Q", t): multi(t) for t in types(a, e + 1, 2)}
    tgt.update({("R", t): multi(t) for t in types(a, e, 3)})

    def nb(k):
        c, t = k
        out = [(c, u) for u in moves(t)]
        if c == "Q":
            out.append(("R", t + (0,)))
        return out
    return deficiency(src, tgt, nb)


def H_sym(a, e):
    src = {t: multi(t) for t in types(a, e - 1, 3)}
    tgt = {t: multi(t) for t in types(a, e, 3) if t[3] > 0}
    return deficiency(src, tgt, lambda t: list(moves(t)))


def P_nmp(a, k):
    """NMP between levels k and k+1 of P_a: a flow with supply N_{k+1} at each source and
    capacity N_k at each target saturating the supplies."""
    src = {("Q", t): multi(t) for t in types(a, k, 2)}
    src.update({("R", t): multi(t) for t in types(a, k - 1, 3)})
    tgt = {("Q", t): multi(t) for t in types(a, k + 1, 2)}
    tgt.update({("R", t): multi(t) for t in types(a, k, 3)})
    nS, nT = sum(src.values()), sum(tgt.values())
    if nS == 0 or nT == 0:
        return True
    src = {k2: w * nT for k2, w in src.items()}
    tgt = {k2: w * nS for k2, w in tgt.items()}

    def nb(kk):
        c, t = kk
        out = [(c, u) for u in moves(t)]
        if c == "Q":
            out.append(("R", t + (0,)))
        return out
    return deficiency(src, tgt, nb) == 0


# ----------------------------------------------------------- direct versions ---

def lev(r, a, d):
    return [x for x in itertools.product(range(r + 1), repeat=a) if sum(x) == d]


def up_vec(x, r):
    return [x[:j] + (x[j] + 1,) + x[j + 1:] for j in range(len(x)) if x[j] < r]


def match(src, tgt, nb):
    pos = {v: i for i, v in enumerate(tgt)}
    adj = [[pos[v] for v in nb(u) if v in pos] for u in src]
    ok, mL = kuhn(len(src), adj, len(tgt))
    return ok, {u: tgt[v] for u, v in zip(src, mL) if v >= 0}


def H_direct(a, e):
    ok, _ = match(lev(3, a, e - 1), [x for x in lev(3, a, e) if 3 in x], lambda y: up_vec(y, 3))
    return ok


def D_direct_match(a, e):
    src = [("Q", x) for x in lev(2, a, e)] + [("R", y) for y in lev(3, a, e - 1)]
    tgt = [("Q", x) for x in lev(2, a, e + 1)] + [("R", y) for y in lev(3, a, e)]

    def nb(u):
        c, x = u
        out = [(c, z) for z in up_vec(x, 2 if c == "Q" else 3)]
        if c == "Q":
            out.append(("R", x))
        return out
    return match(src, tgt, nb)


# -------------------------------------------------- whole lattice M_{m,a} ---

def M_levels_sym(m, a):
    """Types of M_{m,a} by level: key (r, n), weight multinomial."""
    L = {}
    for r in range(m + 1):
        for d in range(r * a + 1):
            for t in types(a, d, r):
                L.setdefault(r + d, {})[(r, t)] = multi(t)
    return [L[k] for k in range(len(L))]


def M_up(m):
    def nb(key):
        r, t = key
        out = [(r, u) for u in moves(t)]
        if r < m:
            out.append((r + 1, t + (0,)))
        return out
    return nb


def M_down(m):
    def nb(key):
        r, t = key
        out = []
        for i in range(1, len(t)):
            if t[i]:
                u = list(t)
                u[i] -= 1
                u[i - 1] += 1
                out.append((r, tuple(u)))
        if r > 0 and t[-1] == 0:
            out.append((r - 1, t[:-1]))
        return out
    return nb


def M_sperner_sym(m, a, skip_upper=True):
    """Order-matchings toward the first largest level j of M_{m,a} (symmetrized).
    Levels k >= K are covered by lema:mitadsuperior (proved) and skipped if skip_upper.
    Returns (ok, j, sizes)."""
    L = M_levels_sym(m, a)
    sizes = [sum(l.values()) for l in L]
    j = max(range(len(sizes)), key=lambda k: (sizes[k], -k))
    K = -(-(m * (a + 2) - 1) // 2)
    up, dn = M_up(m), M_down(m)
    ok = True
    for k in range(len(L) - 1):
        if k < j:
            ok &= deficiency(L[k], L[k + 1], up) == 0
        elif not (skip_upper and k >= K):
            ok &= deficiency(L[k + 1], L[k], dn) == 0
        if not ok:
            break
    return ok, j, sizes


def M_sperner_direct(m, a):
    E = [(r,) + x for r in range(m + 1) for x in itertools.product(range(r + 1), repeat=a)]
    lv = {}
    for e in E:
        lv.setdefault(sum(e), []).append(e)
    sizes = [len(lv[k]) for k in range(len(lv))]
    j = max(range(len(sizes)), key=lambda k: (sizes[k], -k))

    def up(e):
        r, out = e[0], []
        if r < m:
            out.append((r + 1,) + e[1:])
        for i in range(1, a + 1):
            if e[i] < r:
                out.append(e[:i] + (e[i] + 1,) + e[i + 1:])
        return out
    down = {}
    for e in E:
        for f in up(e):
            down.setdefault(f, []).append(e)
    ok = True
    for k in range(len(sizes) - 1):
        if k < j:
            ok &= match(lv[k], lv[k + 1], up)[0]
        else:
            ok &= match(lv[k + 1], lv[k], lambda f: down.get(f, []))[0]
    return ok, j, sizes


# --------------------------------------------------------- slicing lemma ---

def scd_chain(a, k):
    ch = [[()]]
    for _ in range(a):
        ch = scd_product(ch, [[(i,) for i in range(k + 1)]])
    return ch


_SUCC = {}


def succ(a, k):
    if (a, k) not in _SUCC:
        nxt = {}
        for c in scd_chain(a, k):
            for x, y in zip(c, c[1:]):
                nxt[x] = y
        _SUCC[(a, k)] = nxt
    return _SUCC[(a, k)]


_DM = {}


def D_build(a, e):
    """Matching of D(a,e) as a dict, built as in lema:cortes when possible."""
    if (a, e) in _DM:
        return _DM[(a, e)]
    if e < a:                                  # both cubes below their middles
        sq, sr = succ(a, 2), succ(a, 3)
        mu = {("Q", x): ("Q", sq[x]) for x in lev(2, a, e)}
        mu.update({("R", y): ("R", sr[y]) for y in lev(3, a, e - 1)})
    elif a <= 5 or e > 3 * (a - 1) // 2:       # base / top: direct matching
        ok, mu = D_direct_match(a, e)
        assert ok
    else:                                      # slicing by the last coordinate
        sr = succ(a - 1, 3)
        mu = {}
        for c in range(3):
            for (t, x), (t2, y) in D_build(a - 1, e - c).items():
                mu[(t, x + (c,))] = (t2, y + (c,))
        for y in lev(3, a - 1, e - 4):
            mu[("R", y + (3,))] = ("R", sr[y] + (3,))
    _DM[(a, e)] = mu
    return mu


def D_valid(a, e, mu):
    src = [("Q", x) for x in lev(2, a, e)] + [("R", y) for y in lev(3, a, e - 1)]
    if sorted(mu) != sorted(src) or len(set(mu.values())) != len(mu):
        return False
    for (t, x), (t2, y) in mu.items():
        if t == "Q" and t2 == "R":
            if x != y:
                return False
        elif t != t2 or y not in up_vec(x, 2 if t == "Q" else 3):
            return False
    return True


# ------------------------------------------------------ counting inequality ---

def poly(r, a):
    p = [1]
    for _ in range(a):
        q = [0] * (len(p) + r)
        for i, c in enumerate(p):
            for j in range(r + 1):
                q[i + j] += c
        p = q
    return p


def CI_ok(a):
    Q, R = poly(2, a), poly(3, a)
    g = lambda L, i: L[i] if 0 <= i < len(L) else 0
    return all(g(Q, e) - g(Q, e + 1) <= g(R, e) - g(R, e - 1) for e in range(a, 3 * a // 2 + 1))


def unmatched(x, k):
    """W1 bracket word: block i = ')'*x_i + '('*(k-x_i).  Unmatched ')' and '(' (by block)."""
    st, ur = [], []
    for i, v in enumerate(x):
        for _ in range(v):
            if st:
                st.pop()
            else:
                ur.append(i)
        st += [i] * (k - v)
    return ur, st


def bracket_succ(y, k):
    ul = unmatched(y, k)[1]
    i = ul[0]
    return y[:i] + (y[i] + 1,) + y[i + 1:]


def ballot(a, h):
    """Simple +-1 walks of length a, never below 0, ending at h."""
    if h < 0 or h > a or (a - h) % 2:
        return 0
    return comb(a, (a - h) // 2) - (comb(a, (a - h) // 2 - 1) if (a - h) // 2 >= 1 else 0)


def AB_bound(a, n):
    """max over admissible (hA, hB) of ballot(a,hA)*ballot(a,hB) with 2hA + hB = n,
    hA, hB = a (mod 2), and the specific choice of the proof (hB = n - 2a mod 4 closest to n/3)."""
    best = 0
    for hB in range(n + 1):
        if (n - hB) % 2 == 0:
            best = max(best, ballot(a, (n - hB) // 2) * ballot(a, hB))
    return best


def proof_choice(a, n):
    """The (hA, hB) of the proof of prop:conteo: hB = n - 2a (mod 4), |hB - n/3| minimal."""
    cands = [hB for hB in range(n + 1) if (hB - (n - 2 * a)) % 4 == 0]
    hB = min(cands, key=lambda h: (abs(3 * h - n), h))
    return (n - hB) // 2, hB


def Hbin(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


# ---------------------------------------------------------------------- main ---

def main():
    t0 = time.time()
    big = "--big" in sys.argv
    AD, AH, AN = (100, 100, 40) if big else (40, 40, 25)
    AT = 400 if big else 150
    if "--top" in sys.argv:
        AT = int(sys.argv[sys.argv.index("--top") + 1])
    MRANGE = ({3: 100, 4: 50, 5: 30, 6: 20, 7: 16, 8: 13, 9: 11, 10: 10} if big else
              {3: 50, 4: 25, 5: 18, 6: 14, 7: 11, 8: 10})

    print("1. symmetrized test = direct matching")
    n1 = 0
    for a in range(1, 7):
        for e in range(max(1, a - 1), 3 * a // 2 + 3):
            check((D_sym(a, e) == 0) == two_cube(a, e), "D sym/direct a=%d e=%d" % (a, e)); n1 += 1
            check((H_sym(a, e) == 0) == H_direct(a, e), "H sym/direct a=%d e=%d" % (a, e)); n1 += 1
    for m, a in [(2, 2), (2, 3), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2), (2, 5)]:
        s1, s2 = M_sperner_sym(m, a, skip_upper=False), M_sperner_direct(m, a)
        check(s1 == s2, "M sym/direct m=%d a=%d" % (m, a)); n1 += 1
    print("   %d comparisons agree" % n1)

    print("2. two-cube statement D(a,e), symmetrized")
    for a in (1, 2):
        check(all(D_sym(a, e) == 0 for e in range(a, 3 * a // 2 + 1)), "D a=%d" % a)
    for a in (3, 4):
        good = [e for e in range(a, 3 * a // 2 + 1) if D_sym(a, e) == 0]
        check(good == list(range(a, 3 * a // 2)), "D a=%d fails only at the top" % a)
    for a in range(5, AD + 1):
        top = 3 * a // 2
        check(all(D_sym(a, e) == 0 for e in range(a, top + 1)), "D a=%d" % a)
        check(D_sym(a, top + 1) > 0, "D sharp a=%d" % a)
    print("   holds for a <= e <= floor(3a/2), 5 <= a <= %d (and a = 1, 2), fails at "
          "floor(3a/2)+1; a = 3, 4: fails exactly at e = floor(3a/2)   [%.0f s]" % (AD, time.time() - t0))
    for a in range(AD + 1, AT + 1):
        check(all(D_sym(a, e) == 0 for e in range(3 * (a - 1) // 2 + 1, 3 * a // 2 + 1)),
              "D top a=%d" % a)
    print("   top values floor(3(a-1)/2) < e <= floor(3a/2) hold for %d < a <= %d; by cor:reduccion "
          "D holds on the whole range for 5 <= a <= %d   [%.0f s]" % (AD, AT, AT, time.time() - t0))

    print("3. quaternary trinomial lemma H(a,e)")
    for a in range(7, AH + 1):
        good = [e for e in range(1, 3 * a + 1) if H_sym(a, e) == 0]
        check(good == list(range(a + 2, 3 * a // 2 + 1)), "H a=%d %s" % (a, good))
    hs = {a: [e for e in range(1, 3 * a + 1) if H_sym(a, e) == 0] for a in range(1, 7)}
    check(hs == {1: [3], 2: [], 3: [], 4: [], 5: [], 6: [8]}, "H small a")
    print("   holds exactly for a+2 <= e <= floor(3a/2), 7 <= a <= %d; for a <= 6 only "
          "(1,3), (6,8)   [%.0f s]" % (AH, time.time() - t0))

    print("4. normalized matching property of P_a (layers 2 and 3 of M_{3,a})")
    for a in range(1, AN + 1):
        check(all(P_nmp(a, k) for k in range(0, 3 * a + 1)), "NMP P_%d" % a)
    print("   all consecutive levels, a <= %d   [%.0f s]" % (AN, time.time() - t0))

    print("5. slicing lemma (lema:cortes), run")
    n5 = 0
    for a in range(5, 8):
        for e in range(a, 3 * a // 2 + 1):
            check(D_valid(a, e, D_build(a, e)), "slicing build a=%d e=%d" % (a, e)); n5 += 1
    print("   %d matchings built recursively (a = 6, 7 from a-1) and checked   [%.0f s]"
          % (n5, time.time() - t0))

    print("6. counting inequality (prop:conteo) and the unimodality of M_{3,a}")
    Q, R = [1], [1]
    for a in range(1, 601):
        Q = [sum(Q[i - j] for j in range(3) if 0 <= i - j < len(Q)) for i in range(len(Q) + 2)]
        R = [sum(R[i - j] for j in range(4) if 0 <= i - j < len(R)) for i in range(len(R) + 3)]
        g = lambda L, i: L[i] if 0 <= i < len(L) else 0
        ci = all(g(Q, e) - g(Q, e + 1) <= g(R, e) - g(R, e - 1) for e in range(a, 3 * a // 2 + 1))
        check(ci == (a not in (3, 4)), "CI a=%d" % a)
    for a in range(1, 7):        # W1 bracket: injective successor, images not bottoms
        for e in range(1, 3 * a // 2 + 1):
            Y = lev(3, a, e - 1)
            img = [bracket_succ(y, 3) for y in Y]
            Rb = [x for x in lev(3, a, e) if not unmatched(x, 3)[0]]
            check(len(set(img)) == len(img) and all(unmatched(x, 3)[0] for x in img),
                  "bracket successor a=%d e=%d" % (a, e))
            check(len(Rb) == len(lev(3, a, e)) - len(Y), "W1 bottoms a=%d e=%d" % (a, e))
            fam = set()
            for al in itertools.product((1, -1), repeat=a):
                for be in itertools.product((1, -1), repeat=a):
                    if all(sum(al[:i]) >= 0 and sum(be[:i]) >= 0 for i in range(1, a + 1)):
                        x = tuple((1 - p) + (1 - q) // 2 for p, q in zip(al, be))
                        if sum(x) == e:
                            fam.add(x)
            check(fam <= set(Rb), "(A,B) family a=%d e=%d" % (a, e))
            n = 3 * a - 2 * e
            check(len(fam) == sum(ballot(a, hA) * ballot(a, n - 2 * hA) for hA in range(n // 2 + 1)),
                  "(A,B) count a=%d e=%d" % (a, e))
    worst = None
    for a in range(140, 5001):   # the explicit bound of the proof for a >= 140
        k = (2 * a) // 3 + 1
        val = 2 * a * Hbin(k / a) - 4 * log2(a + 1) - a * log2(3)
        worst = val if worst is None else min(worst, val)
        check(val > 0, "entropy bound a=%d" % a)
    lo = None
    for a in range(5, 301):      # the family bound of the proof, for every top-range level
        good = True
        for e in range(a, 3 * a // 2 + 1):
            n = 3 * a - 2 * e
            if n == 1:
                val = ballot(a - 1, 0) * ballot(a - 1, 2)
            else:
                hA, hB = proof_choice(a, n)
                check(2 * hA + hB == n and (hA - a) % 2 == 0 and (hB - a) % 2 == 0 and
                      (a < 9 or 3 * max(hA, hB) <= a + 6), "choice a=%d n=%d" % (a, n))
                val = ballot(a, hA) * ballot(a, hB)
            good &= val >= 3 ** a
        if not good:
            lo = a
    check(lo is not None and lo < 140, "family bound >= 3^a from a = %s on" % lo)
    print("   |Q_e|-|Q_{e+1}| <= |R_e|-|R_{e-1}| exactly for 5 <= a <= 600 (fails at the top "
          "for a = 3, 4); bracket lemmas for a <= 6; entropy bound positive on [140, 5000] "
          "(min %.2f); the family bound is >= 3^a for %d <= a <= 300   [%.0f s]"
          % (worst, lo + 1, time.time() - t0))

    print("7. (L_m, St_a): symmetrized order-matchings toward the first largest level")
    peaks3 = {}
    for m, amax in MRANGE.items():
        for a in range(1, amax + 1):
            ok, j, sizes = M_sperner_sym(m, a)
            check(ok, "M sym m=%d a=%d" % (m, a))
            check(all(sizes[k] <= sizes[k + 1] for k in range(j)) and
                  all(sizes[k] >= sizes[k + 1] for k in range(j, len(sizes) - 1)),
                  "unimodal m=%d a=%d" % (m, a))
            if m == 3:
                peaks3[a] = (j, [k for k in range(len(sizes)) if sizes[k] == sizes[j]])
        print("   m = %d: a <= %d   [%.0f s]" % (m, amax, time.time() - t0))
    for a, (j, ks) in peaks3.items():
        K = -(-(3 * (a + 2) - 1) // 2)
        if a in (3, 4):
            check(K not in ks, "peak below K a=%d" % a)
        elif a in (1, 2):
            check(K in ks, "N_K largest a=%d" % a)
        else:
            check(ks == [K], "unique largest level N_K a=%d (%s)" % (a, ks))
    print("   (L_3, St_a): N_K is the unique largest level for 5 <= a <= %d; a = 1: levels %s, "
          "a = 2: levels %s (K = 4, 6); a = 3: level %s, a = 4: level %s (K = 7, 9)"
          % (MRANGE[3], peaks3[1][1], peaks3[2][1], peaks3[3][1], peaks3[4][1]))
    # rank numbers of M_{m,a} for a <= 200: unimodality and the a for which N_K is a largest level
    expect = {2: lambda a: a >= 2, 3: lambda a: a not in (3, 4), 4: lambda a: a >= 9,
              5: lambda a: a in (9, 11) or a >= 13, 6: lambda a: a >= 17,
              7: lambda a: a in (17, 19) or a >= 21, 8: lambda a: a >= 26}
    for m in range(2, 9):
        pw = [[1] for _ in range(m + 1)]          # pw[r] = (1+q+...+q^r)^a
        for a in range(1, 201):
            for r in range(m + 1):
                p = pw[r]
                acc, q = 0, []
                for i in range(len(p) + r):       # multiply by 1+q+...+q^r (sliding window)
                    acc += p[i] if i < len(p) else 0
                    acc -= p[i - r - 1] if i - r - 1 >= 0 else 0
                    q.append(acc)
                pw[r] = q
            s = [0] * (m * (a + 1) + 1)
            for r in range(m + 1):
                for i, c in enumerate(pw[r]):
                    s[r + i] += c
            K = -(-(m * (a + 2) - 1) // 2)
            mx = max(s)
            j = s.index(mx)
            check(all(s[k] <= s[k + 1] for k in range(j)) and
                  all(s[k] >= s[k + 1] for k in range(j, len(s) - 1)), "unimodal m=%d a=%d" % (m, a))
            check((s[K] == mx) == expect[m](a), "N_K largest m=%d a=%d" % (m, a))
            if m == 3 and a >= 5:
                check(s.count(mx) == 1, "N_K unique a=%d" % a)
    print("   rank numbers, a <= 200, m <= 8: all unimodal; N_K largest exactly for m=2: a>=2; "
          "m=3: a!=3,4 (unique for a>=5); m=4: a>=9; m=5: a in {9,11} or >=13; m=6: a>=17; "
          "m=7: a in {17,19} or >=21; m=8: a>=26   [%.0f s]" % (time.time() - t0))
    w = {a: None for a in (3, 4, 5, 6, 7, 8)}
    for a in w:
        _, j, sizes = M_sperner_sym(3, a)
        w[a] = sizes[j]
    print("   widths of (L_3, St_a), a = 3..8:", [w[a] for a in sorted(w)])
    check(w[3] == 16 and w[4] == 50, "widths agree with ShuffleStars.lean")

    print("time %.1f s" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all star2 checks passed")


if __name__ == "__main__":
    main()
