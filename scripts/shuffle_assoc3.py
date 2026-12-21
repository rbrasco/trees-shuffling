"""Triple shuffles with a corolla: fixed points, congruences, and the class (S, C_n, C_p).

Companion of sec:assoc3 in latex/extensiones/extensiones_V_asociatividad.tex and lean/ShuffleAssoc3.lean.
Trees with leaves: None = unit tree eta, a tuple = a vertex whose entries are its
inputs (open trees: no empty tuples). L = triple shuffles consistent on (S,T),
R = consistent on (T,U); P_L, P_R = size polynomials (sum of x^{#vertices}).

Checked here (exit status 1 on any failure):
 1. by enumeration of all triple shuffles (small S, T; U = C_p): L(S,T,C_p) is the
    set of triple shuffles fixed by the rotation of the inputs of C_p; for p prime
    the size distributions satisfy #Sh_k = #L_k and #R_k = #(L∩R)_k (mod p), and the
    same for the statistic inv; L and R are closed under joins in the exchange
    order (also for U not a corolla, on a sample);
 2. the class (S, C_n, C_p): the closed formulas P_L = x^c Psi, P_R = x^c' Phi1 + x^c Phi2
    against the general recursion (lamx, as in scripts/shuffle_assoc2.py); the
    numerical recursions J, Phi, Psi, Theta of lean/ShuffleAssoc3.lean; the
    decomposition L∩R / L\\R / R\\L against enumeration;
 3. the separation criteria (a)-(e) of the extreme-size theorem: the edge
    inequalities used in the proof, and the conclusion whenever a criterion holds,
    for all S with <= 4 vertices (<= 3 inputs) or <= 6 vertices (<= 2 inputs),
    1 <= n <= 4, 2 <= p <= 4; for T = L_1, the explicit form (a'), (b');
 4. search in the class: S with <= 7 vertices and <= 3 inputs, or <= 10 vertices
    and <= 2 inputs, 1 <= n <= 5, 2 <= p <= 5: every coincidence lambda_L = lambda_R
    (S not C_p) has P_L != P_R; counts of which criterion separates.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
import sys, time

sys.setrecursionlimit(100000)

# ------------------------------------------------------------ trees ---

def key(t):
    return repr(t)

def canon(t):
    if t is None:
        return None
    return tuple(sorted((canon(c) for c in t), key=key))

def compositions(n, k):
    if k == 0:
        if n == 0:
            yield ()
        return
    for a in range(n + 1):
        for rest in compositions(n - a, k - 1):
            yield (a,) + rest

@lru_cache(None)
def gen(n, maxdeg):
    if n == 0:
        return frozenset([None])
    out = set()
    for k in range(1, maxdeg + 1):
        for parts in compositions(n - 1, k):
            for combo in product(*[gen(p, maxdeg) for p in parts]):
                out.add(tuple(sorted(combo, key=key)))
    return frozenset(out)

def open_trees(nv, maxdeg):
    return sorted(gen(nv, maxdeg), key=key)

def size(t):
    return 0 if t is None else 1 + sum(size(c) for c in t)

def is_lin(t):
    return t is None or (len(t) == 1 and is_lin(t[0]))

def C(m):
    return (None,) * m

def show(t):
    if t is None:
        return 'η'
    if all(c is None for c in t):
        return f'C{len(t)}'
    return f'C{len(t)}[' + ','.join(show(c) for c in t) + ']'

def isprime(p):
    return p > 1 and all(p % d for d in range(2, p))

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

# ------------------------------------- Laurent polynomials (dicts) ---

def ladd(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}

def lneg(p):
    return {k: -v for k, v in p.items()}

def lmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            r[i + j] = r.get(i + j, 0) + x * y
    return {k: v for k, v in r.items() if v}

def lpow(a, k):
    r = {0: 1}
    for _ in range(k):
        r = lmul(r, a)
    return r

def lsh(a, s):
    return {k + s: v for k, v in a.items()}

def lsub(a, s):  # a(x^s)
    return {k * s: v for k, v in a.items()}

def lprod(ps):
    r = {0: 1}
    for p in ps:
        r = lmul(r, p)
    return r

ONE = {0: 1}

# ----------------------------- general size recursion (as in assoc2) ---

@lru_cache(None)
def lamx(S, T, As, Bs, e=0):
    """sum_{R' in Sh(S,T)} prod_A F°(R',A) prod_B F(R',B) x^(e|V(R')|) (dict)."""
    if Bs:
        B, rest = Bs[0], Bs[1:]
        if B is None:
            return lamx(S, T, As, rest, e + 1)
        return ladd(lamx(S, T, tuple(sorted((B,) + As, key=key)), rest, e),
                    lsh(lamx(S, T, As, tuple(B) + rest, e), 1))
    if S is None and T is None:
        return dict(ONE) if not As else {}
    tot = {}
    if S is not None:
        tot = ladd(tot, lprod([lamx(s, T, (), As, e) for s in S]))
    if T is not None:
        tot = ladd(tot, lprod([lamx(S, t, (), As, e) for t in T]))
    return lsh(tot, len(As) + e)

def Lpoly(S, T, U): return lamx(S, T, (), (U,))
def Rpoly(S, T, U): return lamx(U, T, (), (S,))

# ------------------------- enumeration of triple shuffles ('L' leaves) ---

def conv(t):
    return 'L' if t is None else tuple(conv(c) for c in t)

def sub(t, path):
    for j in path:
        t = t[j]
    return t

def triple_shuffles(ts):
    k = len(ts)

    @lru_cache(None)
    def go(state):
        subs = [sub(ts[i], state[i]) for i in range(k)]
        if all(s == 'L' for s in subs):
            return ('L',)
        out = []
        for i in range(k):
            if subs[i] != 'L':
                kids = []
                for j in range(len(subs[i])):
                    st = list(state); st[i] = state[i] + (j,)
                    kids.append(go(tuple(st)))
                for combo in product(*kids):
                    out.append((i, combo))
        return tuple(out)
    return list(go(tuple(() for _ in ts)))

def branches(R, k):
    out = {}
    stack = [(R, tuple(() for _ in range(k)), ())]
    while stack:
        R, st, w = stack.pop()
        if R == 'L':
            out[st] = w
            continue
        i, kids = R
        for j, c in enumerate(kids):
            s2 = list(st); s2[i] = st[i] + (j,)
            stack.append((c, tuple(s2), w + ((i, st[i]),)))
    return out

def consistent(R, i, j):
    seen = {}
    for lam, w in branches(R, 3).items():
        pos = {x: n for n, x in enumerate(w)}
        for a in pos:
            if a[0] != i:
                continue
            for b in pos:
                if b[0] == j:
                    o = pos[a] < pos[b]
                    if seen.setdefault((a, b), o) != o:
                        return False
    return True

def rot(R):
    """Rotate the inputs of every copy of the vertex of U = C_p (tree index 2)."""
    if R == 'L':
        return R
    i, kids = R
    kids = tuple(rot(c) for c in kids)
    if i == 2:
        kids = kids[1:] + kids[:1]
    return (i, kids)

def nverts(R):
    return 0 if R == 'L' else 1 + sum(nverts(c) for c in R[1])

def inv_stat(R, ts):
    """inv(R) = sum over vertices of the sizes of the earlier trees still pending."""
    def n_at(t, path):
        s = sub(t, path)
        return 0 if s == 'L' else 1 + sum(n_at(t, path + (j,)) for j in range(len(s)))
    tot = 0
    stack = [(R, tuple(() for _ in ts))]
    while stack:
        R, st = stack.pop()
        if R == 'L':
            continue
        i, kids = R
        tot += sum(n_at(ts[l], st[l]) for l in range(i))
        for j, c in enumerate(kids):
            s2 = list(st); s2[i] = st[i] + (j,)
            stack.append((c, tuple(s2)))
    return tot

def inv_bits(R, idx):
    m = 0
    for lam, w in branches(R, 3).items():
        for a in range(len(w)):
            for b in range(a + 1, len(w)):
                if w[a][0] > w[b][0]:
                    m |= 1 << idx[(lam, w[b], w[a])]
    return m

def leaf_paths(t, p=()):
    if t == 'L':
        return [p]
    return [q for j, c in enumerate(t) for q in leaf_paths(c, p + (j,))]

def ground(ts):
    idx = {}
    for lam in product(*[leaf_paths(t) for t in ts]):
        ch = [[(l, lam[l][:d]) for d in range(len(lam[l]))] for l in range(3)]
        for l in range(3):
            for l2 in range(l + 1, 3):
                for u in ch[l]:
                    for u2 in ch[l2]:
                        idx[(lam, u, u2)] = len(idx)
    return idx

def lazy(ts, X, idx):
    """The lazy shuffle G(X) of the k-fold lattice theorem (k = 3)."""
    lams = list(product(*[leaf_paths(t) for t in ts]))

    def blocked(e, i):
        v = (i, e[i])
        for lam in lams:
            if all(lam[l][:len(e[l])] == e[l] for l in range(3)):
                for l2 in range(i + 1, 3):
                    for d in range(len(e[l2]), len(lam[l2])):
                        if X >> idx[(lam, v, (l2, lam[l2][:d]))] & 1:
                            return True
        return False

    def go(e):
        subs = [sub(ts[i], e[i]) for i in range(3)]
        cand = [i for i in range(3) if subs[i] != 'L']
        if not cand:
            return 'L'
        i = next(i for i in cand if not blocked(e, i))
        kids = []
        for j in range(len(subs[i])):
            st = list(e); st[i] = e[i] + (j,)
            kids.append(go(tuple(st)))
        return (i, tuple(kids))
    return go(tuple(() for _ in ts))

# ------------------------------------------------ the class (S,C_n,C_p) ---

@lru_cache(None)
def I(A, k):
    """I^{(k)}_A(x) = sum over ideals E of V(A) of x^{sum_{v in E}(a_v - k)}."""
    if A is None:
        return ((0, 1),)
    p = lprod([dict(I(c, k)) for c in A])
    return tuple(sorted(ladd(ONE, lsh(p, len(A) - k)).items()))

def Id(A, k):
    return dict(I(A, k))

@lru_cache(None)
def Phi_x(A, k, q):
    if A is None:
        return ((0, 1),)
    a = len(A)
    r = ladd(lpow(Id(A, q), k), lsh(lprod([dict(Phi_x(c, k, q)) for c in A]), (a - k) + k * (a - q)))
    return tuple(sorted(r.items()))

@lru_cache(None)
def Psi_x(A, n, p):
    if A is None:
        return tuple(sorted(ladd({n - p: 1}, ONE).items()))
    a = len(A)
    r = ladd(lsh(lpow(Id(A, p), n), n - p), lsub(Id(A, n), p),
             lsh(lprod([dict(Psi_x(c, n, p)) for c in A]), p * (a - n) + (a - p)))
    return tuple(sorted(r.items()))

def PL_formula(S, n, p):
    return lsh(dict(Psi_x(S, n, p)), n * p * size(S) + p + 1)

def PR_formula(S, n, p):
    c = n * p * size(S)
    return ladd(lsh(dict(Phi_x(S, n, p)), c + n + 1), lsh(dict(Phi_x(S, p, n)), c + p + 1))

def frontier_ideals(S):
    """All ideals D of V(S): (arities of the vertices of D, subtrees above fr(D))."""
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
    """Normalised (x^{-(npn_S+p+1)}) polynomials of L∩R, L\\R (mixed), R\\L (off)."""
    both, mixed, off = {}, {}, {}
    for d, f in frontier_ideals(S):
        w = sum(p * (a - n) + (a - p) for a in d)
        As = [lsh(lpow(Id(e, p), n), n - p) for e in f]
        Bs = [lsub(Id(e, n), p) for e in f]
        Cs = [lpow(Id(e, n), p) for e in f]
        pa, pb, pc = lprod(As), lprod(Bs), lprod(Cs)
        pab = lprod([ladd(a, b) for a, b in zip(As, Bs)])
        both = ladd(both, lsh(ladd(pa, pb), w))
        mixed = ladd(mixed, lsh(ladd(pab, lneg(pa), lneg(pb)), w))
        off = ladd(off, lsh(ladd(pc, lneg(pb)), w))
    return both, mixed, off

@lru_cache(None)
def J(A):
    if A is None:
        return 1
    r = 1
    for c in A:
        r *= J(c)
    return 1 + r

@lru_cache(None)
def Phi(k, A):
    if A is None:
        return 1
    r = 1
    for c in A:
        r *= Phi(k, c)
    return J(A) ** k + r

@lru_cache(None)
def Psi(n, A):
    if A is None:
        return 2
    r = 1
    for c in A:
        r *= Psi(n, c)
    return J(A) ** n + J(A) + r

@lru_cache(None)
def Theta(A):
    if A is None:
        return 1
    r = 1
    for c in A:
        r *= Theta(c)
    return J(A) + r

@lru_cache(None)
def ext(A, k, mx):
    """(extremal value of g_k over the ideals of A, number of extremal ideals)."""
    if A is None:
        return (0, 1)
    v, c = len(A) - k, 1
    for ch in A:
        x, y = ext(ch, k, mx)
        v += x; c *= y
    opts = [(0, 1), (v, c)]
    best = max(o[0] for o in opts) if mx else min(o[0] for o in opts)
    return (best, sum(o[1] for o in opts if o[0] == best))

def criteria(S, n, p):
    """Which of the criteria (a)-(e) of the extreme-size theorem hold, with the
    sign they predict for the lowest / highest coefficient of P_L - P_R."""
    ids = frontier_ideals(S)
    c = lambda a: p * (a - n) + (a - p)
    om = [(sum(c(a) for a in d) + sum(p * ext(e, n, False)[0] for e in f), len(f),
           [ext(e, n, False)[1] for e in f]) for d, f in ids]
    Om = [(sum(c(a) for a in d) + sum(p * ext(e, n, True)[0] for e in f), len(f),
           [ext(e, n, True)[1] for e in f]) for d, f in ids]
    M = min(o[0] for o in om); opt = [o for o in om if o[0] == M]
    X = max(o[0] for o in Om); optX = [o for o in Om if o[0] == X]
    out = {}
    if n < p:
        if any(o[1] >= 2 for o in opt): out['a'] = ('lo', +1)
        if any(max(o[2]) >= 2 for o in optX): out['b'] = ('hi', -1)
    elif n > p:
        if any(o[1] >= 2 for o in optX): out['c'] = ('hi', +1)
        if any(max(o[2]) >= 2 for o in opt): out['d'] = ('lo', -1)
    else:
        for side, op in (('lo', opt), ('hi', optX)):
            if all(max(o[2]) == 1 for o in op) and any(o[1] >= 2 for o in op):
                out['e+' + side] = (side, +1)
            if all(o[1] == 1 for o in op) and any(max(o[2]) >= 2 for o in op):
                out['e-' + side] = (side, -1)
    return out

def sign_at(d, side):
    k = min(d) if side == 'lo' else max(d)
    return 1 if d[k] > 0 else -1

# -------------------------------------------------------------- main ---

def main():
    t0 = time.time()

    print("== 1. enumeration: fixed points, congruences, joins")
    small = [t for k in (1, 2, 3) for t in open_trees(k, 2)]
    nfix = nlat = 0
    for S in small:
        for T in small[:4]:
            for p in (2, 3):
                ts = (conv(S), conv(T), conv(C(p)))
                Rs = triple_shuffles(ts)
                if len(Rs) > 150:
                    continue
                Ls = {R for R in Rs if consistent(R, 0, 1)}
                Rr = {R for R in Rs if consistent(R, 1, 2)}
                check({R for R in Rs if rot(R) == R} == Ls, ('fix', S, T, p))
                check(len(Ls) == sum(Lpoly(S, T, C(p)).values()), ('count', S, T, p))
                for stat in (nverts, lambda R: inv_stat(R, ts)):
                    a, b, c, d = (Counter(stat(R) for R in X) for X in (Rs, Ls, Rr, Rr & Ls))
                    check(all((a[k] - b[k]) % p == 0 for k in a), ('mod Sh', S, T, p))
                    check(all((c[k] - d[k]) % p == 0 for k in c), ('mod R', S, T, p))
                check(Counter(nverts(R) for R in Ls) == Counter(Lpoly(S, T, C(p))), 'PL')
                nfix += 1
    for S in small[:6]:
        for T in small[:3]:
            for U in small[:5]:
                ts = (conv(S), conv(T), conv(U))
                Rs = triple_shuffles(ts)
                if len(Rs) > 60:
                    continue
                idx = ground(ts)
                inv = {R: inv_bits(R, idx) for R in Rs}
                for i, j in ((0, 1), (1, 2)):
                    Xs = [R for R in Rs if consistent(R, i, j)]
                    Xset = set(Xs)
                    check(all(lazy(ts, inv[a] | inv[b], idx) in Xset for a in Xs for b in Xs),
                          ('join', S, T, U, i))
                nlat += 1
    print(f"   L = Fix(rotation) and congruences on {nfix} triples; joins on {nlat} "
          f"({time.time() - t0:.1f} s)")

    print("== 2. the class (S, C_n, C_p): formulas")
    nf = 0
    for S in [S for N in range(1, 5) for S in open_trees(N, 3)] + open_trees(5, 2):
        if True:
            for n in (1, 2, 3):
                for p in (1, 2, 3):
                    check(PL_formula(S, n, p) == Lpoly(S, C(n), C(p)), ('PL', S, n, p))
                    check(PR_formula(S, n, p) == Rpoly(S, C(n), C(p)), ('PR', S, n, p))
                    check(Psi(n, S) == sum(Lpoly(S, C(n), C(p)).values()), 'Psi')
                    check(Phi(n, S) + Phi(p, S) == sum(Rpoly(S, C(n), C(p)).values()), 'Phi')
                    both, mixed, off = parts(S, n, p)
                    c = n * p * size(S) + p + 1
                    check(lsh(ladd(both, mixed), c) == PL_formula(S, n, p), 'parts L')
                    check(lsh(ladd(both, off), c) == PR_formula(S, n, p), 'parts R')
                    check(all(v > 0 for v in mixed.values()) and all(v > 0 for v in off.values()), 'pos')
                    if isprime(p):
                        check(Phi(p, S) % p == Theta(S) % p, 'Theta')
                        check(all(v % p == 0 for v in off.values()), 'off mod p')
                    nf += 1
    # L∩R, L\R, R\L against enumeration
    ne = 0
    for S in [t for k in (1, 2, 3) for t in open_trees(k, 3)]:
        for n in (1, 2):
            for p in (2, 3):
                ts = (conv(S), conv(C(n)), conv(C(p)))
                Rs = triple_shuffles(ts)
                if len(Rs) > 250:
                    continue
                Ls = {R for R in Rs if consistent(R, 0, 1)}
                Rr = {R for R in Rs if consistent(R, 1, 2)}
                both, mixed, off = parts(S, n, p)
                c = n * p * size(S) + p + 1
                for X, P in ((Ls & Rr, both), (Ls - Rr, mixed), (Rr - Ls, off)):
                    check(Counter(nverts(R) for R in X) == Counter(lsh(P, c)), ('decomp', S, n, p))
                ne += 1
    print(f"   formulas on {nf} cases, decomposition L∩R, L\\R, R\\L on {ne} "
          f"({time.time() - t0:.1f} s)")

    print("== 3. the separation criteria")
    ncrit = Counter()
    pool3 = [S for N in range(1, 5) for S in open_trees(N, 3)] + \
        [S for N in (5, 6) for S in open_trees(N, 2)]
    for S in pool3:
        if True:
            for e in [S] + list(S):
                if e is None:
                    continue
                for n in range(1, 5):
                    for p in range(2, 5):
                        A = lsh(lpow(Id(e, p), n), n - p); B = lsub(Id(e, n), p)
                        if n < p:
                            check(min(A) <= min(B) - (p - n) and max(A) <= max(B) - (p - n), 'edge<')
                        if n > p:
                            check(min(A) >= min(B) + (n - p) and max(A) >= max(B) + (n - p), 'edge>')
            for n in range(1, 5):
                for p in range(2, 5):
                    if canon(S) == canon(C(p)):
                        continue
                    both, mixed, off = parts(S, n, p)
                    d = ladd(mixed, lneg(off))
                    for name, (side, sg) in criteria(S, n, p).items():
                        check(d and sign_at(d, side) == sg, ('criterion', name, S, n, p))
                        ncrit[name[0]] += 1
    # T = L_1: the explicit form (a'), (b') of criteria (a), (b)
    def unary_tip(t):
        return t is not None and ((len(t) == 1 and is_lin(t[0])) or any(unary_tip(c) for c in t))
    for S in pool3:
        if is_lin(S):
            continue
        for p in (2, 3, 4):
            ids = frontier_ideals(S)
            v1 = [sum((p + 1) * a - 2 * p for a in d) for d, f in ids]
            v2 = [sum(a - p for a in d) for d, f in ids]
            a1 = any(v == min(v1) and max(d) >= 2 for v, (d, f) in zip(v1, ids) if d)
            b1 = any(v == max(v2) and any(unary_tip(e) for e in f) for v, (d, f) in zip(v2, ids))
            cr = criteria(S, 1, p)
            check(('a' in cr) == a1 and ('b' in cr) == b1, ('T = L_1', S, p))
    print(f"   criteria verified when they apply: {dict(sorted(ncrit.items()))} "
          f"({time.time() - t0:.1f} s)")

    print("== 4. coincidences in the class (S, C_n, C_p)")
    co = []
    for maxN, maxd in ((7, 3), (10, 2)):
        for N in range(1, maxN + 1):
            for S in gen(N, maxd):
                for n in range(1, 6):
                    for p in range(2, 6):
                        if canon(S) == canon(C(p)) or Psi(n, S) != Phi(n, S) + Phi(p, S):
                            continue
                        co.append((S, n, p))
    co = sorted(set((canon(S), n, p) for S, n, p in co), key=key)
    st = Counter()
    for S, n, p in co:
        both, mixed, off = parts(S, n, p)
        d = ladd(mixed, lneg(off))
        check(d, ('coincidence not separated', S, n, p))
        rel = '<' if n < p else ('=' if n == p else '>')
        if criteria(S, n, p):
            how = 'theorem'
        elif isprime(p) and any(v % p for v in mixed.values()):
            how = 'mod p'
        elif not mixed or min(mixed) != min(off) or max(mixed) != max(off):
            how = 'extremes of L\\R, R\\L'
        else:
            how = 'extreme coefficients'
        st[(rel, how)] += 1
    for k in sorted(st):
        print(f"   n {k[0]} p: {k[1]}: {st[k]}")
    check(len(co) == 88, len(co))
    check(st[('<', 'theorem')] == 47 and st[('>', 'mod p')] == 5, st)
    print(f"   {len(co)} coincidences, all with P_L != P_R ({time.time() - t0:.1f} s)")

    print(f"ALL OK ({time.time() - t0:.1f} s)")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print("FAILED", e)
        sys.exit(1)
