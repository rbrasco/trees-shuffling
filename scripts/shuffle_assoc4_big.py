"""Extended search for the class (S, C_n, C_p), n != p (see sec:tam in extensiones_V_asociatividad.tex).

Long run (~10 min), outside check_all.sh.  Over all trees S with
  <= 9 vertices and arity <= 3, <= 8 vertices and arity <= 4, <= 13 vertices and arity <= 2,
n in 1..6, p in 2..6, S != C_p: counts coincidences lambda_L = lambda_R and checks P_L != P_R.
The Laurent-polynomial helpers (first part) are self-contained; Laurent polys as (lo, coeffs).
"""
from functools import lru_cache
from itertools import product
import sys
sys.setrecursionlimit(100000)

def key(t): return repr(t)

def compositions(n, k):
    if k == 0:
        if n == 0: yield ()
        return
    for a in range(n + 1):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest

@lru_cache(None)
def gen(n, maxdeg):
    if n == 0: return frozenset([None])
    out = set()
    for k in range(1, maxdeg + 1):
        for parts in compositions(n - 1, k):
            for combo in product(*[gen(q, maxdeg) for q in parts]):
                out.add(tuple(sorted(combo, key=key)))
    return frozenset(out)

def trees(nv, maxdeg): return sorted(gen(nv, maxdeg), key=key)
def size(t): return 0 if t is None else 1 + sum(size(c) for c in t)
def C(m): return (None,) * m
def is_lin(t): return t is None or (len(t) == 1 and is_lin(t[0]))
def show(t):
    if t is None: return 'η'
    if all(c is None for c in t): return f'C{len(t)}'
    return f'C{len(t)}[' + ','.join(show(c) for c in t) + ']'

# ---- Laurent polynomials: (lo, coeffs) with coeffs[0], coeffs[-1] != 0, or (0, ()) for 0
Z = (0, ())
def norm(lo, c):
    c = list(c)
    i = 0
    while i < len(c) and c[i] == 0: i += 1
    j = len(c)
    while j > i and c[j - 1] == 0: j -= 1
    if i == j: return Z
    return (lo + i, tuple(c[i:j]))
def mono(e, c=1): return (e, (c,))
ONE = mono(0)
def add(*ps):
    ps = [p for p in ps if p[1]]
    if not ps: return Z
    lo = min(p[0] for p in ps); hi = max(p[0] + len(p[1]) for p in ps)
    r = [0] * (hi - lo)
    for l, c in ps:
        for i, v in enumerate(c): r[l - lo + i] += v
    return norm(lo, r)
def neg(p): return (p[0], tuple(-v for v in p[1]))
def sub(a, b): return add(a, neg(b))
def mul(a, b):
    if not a[1] or not b[1]: return Z
    r = [0] * (len(a[1]) + len(b[1]) - 1)
    for i, x in enumerate(a[1]):
        if x:
            for j, y in enumerate(b[1]): r[i + j] += x * y
    return (a[0] + b[0], tuple(r))
def pw(a, k):
    r = ONE
    for _ in range(k): r = mul(r, a)
    return r
def prod(ps):
    r = ONE
    for p in ps: r = mul(r, p)
    return r
def sh(a, s): return (a[0] + s, a[1]) if a[1] else Z
def subs(a, s):  # a(x^s), s>=1
    if not a[1]: return Z
    r = [0] * ((len(a[1]) - 1) * s + 1)
    for i, v in enumerate(a[1]): r[i * s] = v
    return (a[0] * s, tuple(r))
def ev(a, x):
    return sum(v * x ** (a[0] + i) for i, v in enumerate(a[1]))
def lo(a): return a[0]
def hi(a): return a[0] + len(a[1]) - 1

@lru_cache(None)
def I(A, k):
    if A is None: return ONE
    return add(ONE, sh(prod([I(c, k) for c in A]), len(A) - k))

@lru_cache(None)
def Phi(A, k, q):
    if A is None: return ONE
    a = len(A)
    return add(pw(I(A, q), k), sh(prod([Phi(c, k, q) for c in A]), (a - k) + k * (a - q)))

@lru_cache(None)
def Psi(A, n, p):
    if A is None: return add(mono(n - p), ONE)
    a = len(A)
    return add(sh(pw(I(A, p), n), n - p), subs(I(A, n), p),
               sh(prod([Psi(c, n, p) for c in A]), p * (a - n) + (a - p)))

def QL(S, n, p): return Psi(S, n, p)
def QR(S, n, p): return add(sh(Phi(S, n, p), n - p), Phi(S, p, n))

@lru_cache(None)
def J(A):
    if A is None: return 1
    r = 1
    for c in A: r *= J(c)
    return 1 + r
@lru_cache(None)
def PhiN(k, A):
    if A is None: return 1
    r = 1
    for c in A: r *= PhiN(k, c)
    return J(A) ** k + r
@lru_cache(None)
def PsiN(n, A):
    if A is None: return 2
    r = 1
    for c in A: r *= PsiN(n, c)
    return J(A) ** n + J(A) + r
def lamL(S, n, p): return PsiN(n, S)
def lamR(S, n, p): return PhiN(n, S) + PhiN(p, S)

def frontier_ideals(S):
    """All ideals D of V(S): (list of arities of D, list of subtrees above fr(D))."""
    def rec(A):
        if A is None:
            yield ([], [None]); return
        yield ([], [A])
        def prod_(cs):
            if not cs:
                yield ([], []); return
            for d1, f1 in rec(cs[0]):
                for d2, f2 in prod_(cs[1:]):
                    yield (d1 + d2, f1 + f2)
        for d, f in prod_(list(A)):
            yield ([len(A)] + d, f)
    return list(rec(S))

def parts(S, n, p):
    both, mixed, off = Z, Z, Z
    for d, f in frontier_ideals(S):
        w = sum(p * (a - n) + (a - p) for a in d)
        As = [sh(pw(I(e, p), n), n - p) for e in f]
        Bs = [subs(I(e, n), p) for e in f]
        Cs = [pw(I(e, n), p) for e in f]
        pa, pb, pc = prod(As), prod(Bs), prod(Cs)
        pab = prod([add(a, b) for a, b in zip(As, Bs)])
        both = add(both, sh(add(pa, pb), w))
        mixed = add(mixed, sh(sub(sub(pab, pa), pb), w))
        off = add(off, sh(sub(pc, pb), w))
    return both, mixed, off

@lru_cache(None)
def phis(A, n, p):
    """(Psi, Aphi, Bphi, Cphi) normalised; Mix = Psi-Aphi-Bphi, Off = Cphi-Bphi."""
    if A is None:
        return (add(mono(n - p), ONE), mono(n - p), ONE, ONE)
    a = len(A)
    c = p * (a - n) + (a - p)
    ch = [phis(x, n, p) for x in A]
    Ae = sh(pw(I(A, p), n), n - p); Be = subs(I(A, n), p); Ce = pw(I(A, n), p)
    return (add(Ae, Be, sh(prod([t[0] for t in ch]), c)),
            add(Ae, sh(prod([t[1] for t in ch]), c)),
            add(Be, sh(prod([t[2] for t in ch]), c)),
            add(Ce, sh(prod([t[3] for t in ch]), c)))

def mixoff(S, n, p):
    P, Aa, Bb, Cc = phis(S, n, p)
    return sub(sub(P, Aa), Bb), sub(Cc, Bb)

if __name__ == '__main__':
    import time
    from collections import Counter
    NS = range(1, 7); PS = range(2, 7)
    t = time.time()
    pool = []
    for nv in range(1, 10): pool += trees(nv, 3)
    for nv in range(1, 9): pool += trees(nv, 4)
    for nv in range(1, 14): pool += trees(nv, 2)
    pool = list(dict.fromkeys(pool))
    print(len(pool), 'trees', round(time.time() - t), flush=True)
    coinc = []
    for S in pool:
        for n in NS:
            for p in PS:
                if n == p or S == C(p): continue
                if lamL(S, n, p) == lamR(S, n, p):
                    coinc.append((S, n, p))
    print(len(coinc), 'coincidences', round(time.time() - t), flush=True)
    print('n<p', sum(1 for _, n, p in coinc if n < p), 'n>p', sum(1 for _, n, p in coinc if n > p), flush=True)
    import shuffle_assoc3 as a3
    isprime = lambda q: q > 1 and all(q % d for d in range(2, q))
    split = Counter(); extra = []
    for S, n, p in coinc:
        M, O = mixoff(S, n, p)
        if a3.criteria(S, n, p): split['teo:criterios'] += 1
        elif isprime(p) and any(c % p for c in M[1]): split['mod p'] += 1
        else:
            split['extreme degrees Mix/Off'] += 1
            assert lo(M) != lo(O) or hi(M) != hi(O)
            extra.append((n, p))
    print(dict(split), 'extreme-degree cases (n,p):', dict(Counter(extra)), flush=True)
    bad = [(S, n, p) for S, n, p in coinc if QL(S, n, p) == QR(S, n, p)]
    for S, n, p in bad: print('EQUAL', n, p, show(S))
    print('done', len(coinc), 'P_L==P_R:', len(bad), round(time.time() - t))
