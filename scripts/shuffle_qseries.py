"""q-shuffle series (goal N1): checks for wip/round21/n1/n1.tex.

G_P(q,x) = sum_{n>=0} x^n sum_{f: P -> {0..n} increasing} q^{|f|}, and for a tree S
(V(S) with the root minimal, p = n_S) G_{V(S)} = sum_n F_{S,L_n}(q) x^n.  Checked:
 (A) G_S = W_S/(x;q)_{p+1}, W_S = sum_sigma x^des q^comaj (natural labelling),
     and sum_n F_{L_n,S} x^n = sum_sigma x^des q^maj/(x;q)_{p+1};
 (B) the q-series-parallel calculus (point, Hadamard, q-ordinal sum) against
     brute force on random series-parallel posets, and its q = 1 case = ADS;
 (C) W_S(q,1) = [p]_q!/prod_v [h_v]_q (q-hook formula), W_S does not factor;
 (D) strict maps: sum_sigma x^{p-1-des} q^{C(p,2)-comaj}/(x;q)_{p+1}, and the
     reciprocity F_{S,L_{-m}}(1/q) = (-1)^p sum_{strict f: V -> [1,m-1]} q^{|f|};
 (E) W_S(1,x) palindromic <=> all leaves at the same depth <=> q-palindromic;
 (F) stars, chains, q-versions of cor:estrella and prop:dp, two growing stars;
 (G) F_{S,L_2} alone distinguishes all trees with <= 14 vertices (obs:n1invariante).
Trees: tuples of child trees (a vertex), None = eta.  Polys in q: int lists.
"""
import random, sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import permutations, product

# ---------------------------------------------------------------- polynomials in q
def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0: a.pop()
    return tuple(a)
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return trim(r)
def padd(*ps):
    r = [0] * max(len(a) for a in ps)
    for a in ps:
        for i, x in enumerate(a): r[i] += x
    return trim(r)
def pscale(a, c): return trim([c * x for x in a])
def mono(k, c=1): return tuple([0] * k + [c])
def qint(m): return tuple([1] * m) if m > 0 else (0,)
def ppow(a, k):
    r = (1,)
    for _ in range(k): r = pmul(r, a)
    return r
def pdiv(a, b):
    """Exact division of polynomials in q (asserts no remainder)."""
    a = list(a); out = [0] * max(1, len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        c, r = divmod(a[i + len(b) - 1], b[-1]); assert r == 0
        out[i] = c
        for j, y in enumerate(b): a[i + j] -= c * y
    assert not any(a), "inexact division"
    return trim(out)
def peval(a, q): return sum(c * q ** i for i, c in enumerate(a))

# bivariate truncated series: list (index = x-degree) of q-polys, length NX
def smul(A, B, NX):
    R = [(0,)] * NX
    for i, a in enumerate(A[:NX]):
        for j, b in enumerate(B[:NX - i]): R[i + j] = padd(R[i + j], pmul(a, b))
    return R
def xq_poch(m, NX):
    """(x;q)_m = prod_{i<m}(1 - x q^i) as a truncated series."""
    R = [(1,)] + [(0,)] * (NX - 1)
    for i in range(m): R = smul(R, [(1,), mono(i, -1)], NX)
    return R
def inv_one_minus(k, NX):
    """1/(1 - x q^k)."""
    return [mono(k * n) for n in range(NX)]
def strip(A):
    A = [trim(a) for a in A]
    while len(A) > 1 and A[-1] == (0,): A.pop()
    return A

# ---------------------------------------------------------------- trees and the q-recursion
def canon(t): return tuple(sorted(canon(c) for c in t))
def nv(t): return 0 if t is None else 1 + sum(nv(c) for c in t)
def chain(n): return None if n == 0 else (() if n == 1 else (chain(n - 1),))
def star(a): return tuple(() for _ in range(a))

@lru_cache(None)
def trees(n):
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

@lru_cache(None)
def F(S, T):
    """eq:qrec: F_{S,T} = prod_i F_{S_i,T} + q^{n_S} prod_j F_{S,T_j}; F = 1 if S or T is eta."""
    if S is None or T is None: return (1,)
    a = (1,)
    for c in S: a = pmul(a, F(c, T))
    b = mono(nv(S))
    for c in T: b = pmul(b, F(S, c))
    return padd(a, b)

# ---------------------------------------------------------------- posets
# A poset on 0..k-1 is given by `less`, a set of pairs (i,j), i < j, transitively closed;
# indices are a natural labelling (i <_P j implies i < j).
def tree_poset(S):
    """V(S), BFS order (root 0 minimal), as (k, less, depth, hooks)."""
    par, dep, order = [-1], [0], [S]
    i = 0
    while i < len(order):
        for c in order[i]:
            order.append(c); par.append(i); dep.append(dep[i] + 1)
        i += 1
    k = len(order); less = set()
    for v in range(k):
        u = par[v]
        while u >= 0: less.add((u, v)); u = par[u]
    hooks = [nv(t) for t in order]
    return k, frozenset(less), dep, hooks

def disjoint(P, Q):
    (a, lp), (b, lq) = P, Q
    return a + b, frozenset(lp | {(i + a, j + a) for i, j in lq})
def ordinal(P, Q):
    """P (+) Q, P below Q."""
    (a, lp), (b, lq) = P, Q
    return a + b, frozenset(lp | {(i + a, j + a) for i, j in lq} |
                            {(i, a + j) for i in range(a) for j in range(b)})

def linexts(P):
    k, less = P; out = []
    below = [{i for i, j in less if j == v} for v in range(k)]
    def rec(seq, used):
        if len(seq) == k: out.append(tuple(seq)); return
        for v in range(k):
            if v not in used and below[v] <= used: rec(seq + [v], used | {v})
    rec([], frozenset())
    return out

def stats(sig):
    p = len(sig); D = [j for j in range(1, p) if sig[j - 1] > sig[j]]
    return len(D), sum(D), sum(p - j for j in D)          # des, maj, comaj

def W(P, which="comaj"):
    """W_P(q,x) = sum_sigma x^des q^{comaj} (or q^{maj}) as a list over x-degree."""
    k = P[0]; R = [(0,)] * max(1, k)
    for s in linexts(P):
        d, mj, cm = stats(s)
        R[d] = padd(R[d], mono(cm if which == "comaj" else mj))
    return R

def brute_G(P, NX, strict=False):
    """sum_{n<NX} x^n sum_{f: P -> [0,n] (strictly) increasing} q^{|f|}, by enumeration."""
    k, less = P; R = []
    for n in range(NX):
        poly = (0,)
        for f in product(range(n + 1), repeat=k):
            if all(f[i] < f[j] if strict else f[i] <= f[j] for i, j in less):
                poly = padd(poly, mono(sum(f)))
        R.append(poly)
    return R

# ---------------------------------------------------------------- the q-series-parallel calculus
def G_point(NX): return [qint(n + 1) for n in range(NX)]       # 1/((1-x)(1-xq))
def hadamard(A, B): return [pmul(a, b) for a, b in zip(A, B)]
def subs_xqk(A, k): return [pmul(a, mono(k * n)) for n, a in enumerate(A)]   # A(x q^k)
def q_ordinal(A, B, sizeQ, NX):
    """G_{P (+) Q} = (1 - x q^{|Q|}) G_P(x q^{|Q|}) G_Q(x)."""
    return smul(smul([(1,), mono(sizeQ, -1)], subs_xqk(A, sizeQ), NX), B, NX)

def random_sp(k, rng):
    """A random series-parallel poset with k elements and its G by the q-calculus."""
    if k == 1: return (1, frozenset()), ("pt",)
    a = rng.randint(1, k - 1)
    P, tp = random_sp(a, rng); Q, tq = random_sp(k - a, rng)
    if rng.random() < 0.5: return disjoint(P, Q), ("par", tp, tq)
    return ordinal(P, Q), ("ser", tp, tq, k - a)
def G_from_term(t, NX):
    if t[0] == "pt": return G_point(NX)
    A, B = G_from_term(t[1], NX), G_from_term(t[2], NX)
    return hadamard(A, B) if t[0] == "par" else q_ordinal(A, B, t[3], NX)

# ADS at q = 1 (as in shuffle_series.py)
def ads_series(S, NX):
    if S is None: return [1] * NX
    forest = [1] * NX
    for c in S: forest = [a * b for a, b in zip(forest, ads_series(c, NX))]
    pt = [n + 1 for n in range(NX)]; omx = [1, -1] + [0] * (NX - 2)
    def cau(f, g): return [sum(f[i] * g[n - i] for i in range(n + 1)) for n in range(NX)]
    return cau(cau(pt, omx), forest)

# ---------------------------------------------------------------- checks
def check_A_C_E(maxp=8):
    cnt = 0
    for p in range(1, maxp + 1):
        for S in trees(p):
            k, less, dep, hooks = tree_poset(S); P = (k, less)
            NX = p + 2
            Ws, Wm = W(P), W(P, "maj")
            # (A) both series: coefficients of x^0..x^{p+1} of (x;q)_{p+1} * sum F x^n
            for ser, Wt in (([F(S, chain(n)) for n in range(NX)], Ws),
                            ([F(chain(n), S) for n in range(NX)], Wm)):
                num = strip(smul(xq_poch(p + 1, NX), ser, NX))
                assert num == strip(Wt + [(0,)] * (NX - len(Wt))), S
            # (A) at q = 1 equals the ADS shuffle series
            assert [peval(F(S, chain(n)), 1) for n in range(NX)] == ads_series(S, NX)
            # (C) q-hook: W_S(q,1) = [p]!/prod [h_v]
            num = (1,)
            for i in range(1, p + 1): num = pmul(num, qint(i))
            den = (1,)
            for h in hooks: den = pmul(den, qint(h))
            assert padd(*Ws) == pdiv(num, den)
            # (D) strict maps against brute force (small p)
            if p <= 5:
                Wbar = [(0,)] * p
                for s in linexts(P):
                    d, _, cm = stats(s)
                    Wbar[p - 1 - d] = padd(Wbar[p - 1 - d], mono(p * (p - 1) // 2 - cm))
                br = brute_G(P, 5, strict=True)
                assert strip(smul(xq_poch(p + 1, 5), br, 5)) == strip((Wbar + [(0,)] * 5)[:5])
            # (E) palindromicity
            W1 = [sum(c) for c in Ws]
            while len(W1) > 1 and W1[-1] == 0: W1.pop()
            leaves = [dep[v] for v in range(k) if not any(i == v for i, _ in less)]
            graded = len(set(leaves)) == 1
            assert (W1 == W1[::-1]) == graded, S
            if graded:
                r = leaves[0]; sdel = sum(dep); top = p * (p - 1) // 2 - sdel
                for d in range(p):
                    a = Ws[d] if d < len(Ws) else (0,)
                    e = p - 1 - r - d
                    b = Ws[e] if 0 <= e < len(Ws) else (0,)
                    # [x^d q^j] W = [x^{p-1-r-d} q^{top-j}] W
                    bb = tuple(b[top - j] if 0 <= top - j < len(b) else 0 for j in range(max(len(a), top + 1)))
                    assert trim(a) == trim(bb), S
            cnt += 1
    print(f"(A),(C),(E) ok on {cnt} trees with <= {maxp} vertices; (D) strict maps for p <= 5")

def check_B(rng, trials=120):
    for _ in range(trials):
        k = rng.randint(1, 5); NX = 5
        P, t = random_sp(k, rng)
        G = G_from_term(t, NX)
        assert strip(G) == strip(brute_G(P, NX)), t
        Wp = W(P)
        assert strip(smul(xq_poch(k + 1, NX), G, NX)) == strip((Wp + [(0,)] * NX)[:NX])
    print(f"(B) q-series-parallel calculus = brute force = W/(x;q)_(k+1) on {trials} random SP posets")

def gauss_num(N, p, q):
    """[N+p choose p]_q for an integer N (any sign) as an exact rational, q a Fraction."""
    r = Fr(1)
    for i in range(1, p + 1): r *= (1 - q ** (N + i)) / (1 - q ** i)
    return r

def check_reciprocity():
    for q in (Fr(2, 3), Fr(3)):
        for p in range(1, 6):
            for S in trees(p):
                k, less, _, _ = tree_poset(S); P = (k, less); ext = [stats(s) for s in linexts(P)]
                def Fn(n, qq): return sum(qq ** cm * gauss_num(n - d, p, qq) for d, _, cm in ext)
                for n in range(0, 4):                       # formula agrees with qrec
                    assert Fn(n, q) == peval(F(S, chain(n)), q)
                for m in range(1, 6):
                    rhs = sum(q ** sum(f) for f in product(range(1, m), repeat=k)
                              if all(f[i] < f[j] for i, j in less))
                    assert Fn(-m, 1 / q) == (-1) ** p * rhs, (S, m)
    # graded trees (all leaves at depth r = h_S - 1): F_{S,L_{-n-h_S-1}}(1/q) = (-1)^p q^{p+sum depth} F_{S,L_n}(q)
    q = Fr(2, 3)
    for p in range(1, 8):
        for S in trees(p):
            k, less, dep, _ = tree_poset(S); P = (k, less)
            leaves = {dep[v] for v in range(k) if not any(i == v for i, _ in less)}
            if len(leaves) > 1: continue
            r = leaves.pop(); ext = [stats(s) for s in linexts(P)]
            def Fn(n, qq): return sum(qq ** cm * gauss_num(n - d, p, qq) for d, _, cm in ext)
            for n in range(0, 4):
                assert Fn(-n - r - 2, 1 / q) == (-1) ** p * q ** (p + sum(dep)) * peval(F(S, chain(n)), q)
    print("(D) reciprocity F_{S,L_{-m}}(1/q) = (-1)^p (strict maps into [1,m-1]) for p <= 5, m <= 5")

def ideals(P):
    k, less = P; out = []
    for mask in range(1 << k):
        A = {i for i in range(k) if mask >> i & 1}
        if all(i in A for i, j in less if j in A): out.append(frozenset(A))
    return out

def check_F():
    NX = 8
    # chains: W_{L_m} = 1, F_{L_m,L_n} = [m+n choose m]
    for m in range(0, 6):
        for n in range(0, 6):
            num = (1,)
            for i in range(1, m + n + 1): num = pmul(num, qint(i))
            den = (1,)
            for i in range(1, m + 1): den = pmul(den, qint(i))
            for i in range(1, n + 1): den = pmul(den, qint(i))
            assert F(chain(m), chain(n)) == pdiv(num, den)
    # stars: W_{St_a} = Carlitz A_a(x,q) = sum_{pi in S_a} x^des q^maj; explicit F
    for a in range(0, 6):
        S = star(a); P = tree_poset(S)[:2]
        car = [(0,)] * max(1, a)
        for pi in permutations(range(a)):
            d, mj, _ = stats(pi); car[d] = padd(car[d], mono(mj))
        assert strip(W(P)) == strip(car)
        for n in range(0, 6):
            assert F(chain(n), S) == padd((0,), *[pmul(mono(i - 1), ppow(qint(i), a)) for i in range(1, n + 2)])
            assert F(S, chain(n)) == padd((0,), *[pmul(mono((n + 1 - i) * (a + 1)), ppow(qint(i), a))
                                                 for i in range(1, n + 2)])
    # q-versions of cor:estrella and prop:dp
    def g(T, A, Is, p):
        if T is None: return (1,)
        tot = (0,)
        for B in Is:
            if A <= B:
                t = mono(p - len(B))
                for c in T: t = pmul(t, g(c, B, Is, p))
                tot = padd(tot, t)
        return tot
    rng = random.Random(7)
    pool = [t for p in range(1, 6) for t in trees(p)]
    for _ in range(60):
        S, T = rng.choice(pool), rng.choice(pool)
        p = nv(S); Is = ideals(tree_poset(S)[:2])
        tot = (0,)
        for A in Is:
            t = mono(p - len(A))
            for c in T: t = pmul(t, g(c, A, Is, p))
            tot = padd(tot, t)
        assert tot == F(S, T), (S, T)
    for S in pool:
        p = nv(S); Is = ideals(tree_poset(S)[:2])
        for b in range(0, 5):
            tot = (0,)
            for A in Is:
                up = padd((0,), *[mono(p - len(B)) for B in Is if A <= B])
                tot = padd(tot, pmul(mono(p - len(A)), ppow(up, b)))
            assert tot == F(S, star(b))
    # two growing stars: closed form and the generating function in a
    for a in range(0, 6):
        for b in range(0, 6):
            lhs = padd(ppow(padd((1,), pmul((0, 1), ppow((1, 1), b))), a),
                       pmul(mono(a + 1), ppow(padd(ppow((1, 1), a), mono(a + 1)), b)))
            assert lhs == F(star(a), star(b))
    from math import comb
    for b in range(0, 5):
        # sum_a F x^a = 1/(1 - x u) + q sum_k C(b,k) q^k/(1 - x q^{k+1}(1+q)^{b-k}),  u = 1+q(1+q)^b
        u = padd((1,), pmul((0, 1), ppow((1, 1), b)))
        for a in range(0, 6):
            rhs = ppow(u, a)
            for kk in range(b + 1):
                rhs = padd(rhs, pscale(pmul(mono(1 + kk), ppow(pmul(mono(kk + 1), ppow((1, 1), b - kk)), a)), comb(b, kk)))
            assert rhs == F(star(a), star(b))
    print("(F) chains, stars (Carlitz), q-cor:estrella, q-prop:dp, two growing stars ok")

if __name__ == "__main__":
    rng = random.Random(2026)
    check_A_C_E()
    check_B(rng)
    check_reciprocity()
    check_F()
    # F_{S,L_2} alone distinguishes all trees with <= 14 vertices (F_{S,L_1} does not, p = 7)
    for p in range(1, 15):
        assert len({F(S, chain(2)) for S in trees(p)}) == len(trees(p))
    assert len({F(S, chain(1)) for S in trees(7)}) == 47 < len(trees(7))
    print("F_{S,L_2} determines S for n_S <= 14 (32973 trees with 14); F_{S,L_1} does not (n_S = 7)")
    # W_S does not factor in general: St_3 gives 1 + (2q+2q^2) x + q^3 x^2, and 1+4x+x^2 is irreducible
    assert strip(W(tree_poset(star(3))[:2])) == [(1,), (0, 2, 2), (0, 0, 0, 1)]
    print("all qseries checks passed")
