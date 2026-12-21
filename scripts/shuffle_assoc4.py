"""The class (S, C_p, C_p): the size polynomials of the two bracketings always differ.

Companion of latex/extensiones/extensiones_V_asociatividad.tex, §sec:tam (theorem `teo:tamnp`) and lean/ShuffleAssoc4.lean.
Trees with leaves: None = unit tree eta, a tuple = a vertex whose entries are its
inputs (open trees: no empty tuples). For n = p, normalising by x^(p^2 n_S + p + 1),
    P_L = Psi_S,   P_R = 2 Phi_S,   Delta = Psi_S - 2 Phi_S,
    I_A = 1 + x^(a-p) prod I_{A_j},  Psi_A = I_A^p + I_A(x^p) + x^((p+1)(a-p)) prod Psi_{A_j},
    Phi_A = I_A^p + x^((p+1)(a-p)) prod Phi_{A_j},  (Psi_eta = 2, Phi_eta = I_eta = 1).

Checked here, in exact integer arithmetic (exit status 1 on any failure):
 1. the closed formulas against the general size recursion of the paper (lamx, as in
    scripts/shuffle_assoc3.py, copied here) for small S and n = p = 2, 3;
 2. the leading-coefficient recursions (mu, kappa, phi, psi) and (nu, kappa', phi', psi')
    against the ideals (all S in range A) and against the extreme coefficients of the
    polynomials (S in range A with <= 8 vertices if p <= 3, <= 5 if p >= 4), p = 2..5;
    the inequalities delta = psi - 2 phi >= 0, delta' >= 0, phi >= kappa^p, and
    psi' >= 2^(p+1) phi' when nu >= 1;
 3. the zero sets: delta = 0 iff S = C_1^k[X] with X in Pos or X = C_p[Pos,...,Pos];
    delta' = 0 iff S in Neg or S = C_p[Neg,...,Neg] (Pos, Neg tested by enumerating
    the ideals of V(S));
 4. the unary lemma, for 2 <= n <= p: if S = C_1[A] has g_n < 0 on its non-empty
    ideals, the top coefficient of P_L - P_R (normalised) is -p kappa'_n(A), in degree
    1 - n + nu_n(A);
 5. the theorem: Delta != 0 for every S != eta, C_p in range B (by the case split
    (a) delta > 0, (b) delta' > 0, (c) S = C_1[A] in Neg; Delta itself for <= 5
    vertices), and all coincidences lambda_L = lambda_R with n = p in range B;
 6. the elementary inequality (2^p-2)K^p - (1+K)^p + (1+K) >= K - 1;
 7. (evidence, n != p) the coincidences lambda_L = lambda_R, S not C_p, in range B,
    1 <= n <= 5, 2 <= p <= 5: P_L != P_R in all of them.
Range A: S with <= 6 vertices and <= 4 inputs, or <= 9 vertices and <= 2 inputs.
Range B: S with <= 7 vertices and <= 3 inputs, or <= 11 vertices and <= 2 inputs.
About a minute; ends with "all assoc4 checks passed".
"""
from functools import lru_cache
from itertools import product
from collections import Counter
import sys, time

sys.setrecursionlimit(100000)

# ------------------------------------------------------------ trees ---

def key(t):
    return repr(t)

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
            for combo in product(*[gen(q, maxdeg) for q in parts]):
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

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

# --------------------------- Laurent polynomials: dict exponent -> coeff ---

ONE = {0: 1}

def ladd(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}

def lscale(p, c):
    return {k: c * v for k, v in p.items() if c * v}

def lmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            r[i + j] = r.get(i + j, 0) + x * y
    return {k: v for k, v in r.items() if v}

def lpow(a, k):
    r = ONE
    for _ in range(k):
        r = lmul(r, a)
    return r

def lprod(ps):
    r = ONE
    for p in ps:
        r = lmul(r, p)
    return r

def lsh(a, s):
    return {k + s: v for k, v in a.items()}

def lsubs(a, s):  # a(x^s)
    return {k * s: v for k, v in a.items()}

# ----------------------------- general size recursion (as in assoc2/3) ---

@lru_cache(None)
def lamx(S, T, As, Bs, e=0):
    """sum_{R' in Sh(S,T)} prod_A F°(R',A) prod_B F(R',B) x^(e|V(R')|)."""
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

# ------------------------------------------------ the class (S,C_n,C_p) ---

@lru_cache(None)
def Ipoly(A, k):
    if A is None:
        return ONE
    return ladd(ONE, lsh(lprod([Ipoly(c, k) for c in A]), len(A) - k))

@lru_cache(None)
def Phipoly(A, k, q):
    if A is None:
        return ONE
    a = len(A)
    return ladd(lpow(Ipoly(A, q), k),
                lsh(lprod([Phipoly(c, k, q) for c in A]), (a - k) + k * (a - q)))

@lru_cache(None)
def Psipoly(A, n, p):
    if A is None:
        return ladd({n - p: 1}, ONE)
    a = len(A)
    return ladd(lsh(lpow(Ipoly(A, p), n), n - p), lsubs(Ipoly(A, n), p),
                lsh(lprod([Psipoly(c, n, p) for c in A]), p * (a - n) + (a - p)))

def QL(S, n, p):
    return Psipoly(S, n, p)

def QR(S, n, p):
    return ladd(lsh(Phipoly(S, n, p), n - p), Phipoly(S, p, n))

def Delta(S, p):
    return ladd(QL(S, p, p), lscale(QR(S, p, p), -1))

@lru_cache(None)
def J(A):
    if A is None:
        return 1
    r = 1
    for c in A:
        r *= J(c)
    return 1 + r

@lru_cache(None)
def PhiN(k, A):
    if A is None:
        return 1
    r = 1
    for c in A:
        r *= PhiN(k, c)
    return J(A) ** k + r

@lru_cache(None)
def PsiN(n, A):
    if A is None:
        return 2
    r = 1
    for c in A:
        r *= PsiN(n, c)
    return J(A) ** n + J(A) + r

# ------------------------------------ leading-coefficient recursions ---

@lru_cache(None)
def low(A, p):
    """(mu, kappa, phi, psi): minimum of g = sum(a_v - p) over the ideals, number of
    minimisers, and the coefficients of x^((p+1) mu) in Phi_A and Psi_A."""
    if A is None:
        return (0, 1, 1, 2)
    ch = [low(c, p) for c in A]
    s = len(A) - p + sum(c[0] for c in ch)
    mu = min(0, s)
    e0, e1 = int(mu == 0), int(s == mu)
    K = F = P = 1
    for c in ch:
        K *= c[1]; F *= c[2]; P *= c[3]
    kap = e0 + e1 * K
    return (mu, kap, e0 * kap ** p + e1 * F, e0 * (kap ** p + kap) + e1 * P)

@lru_cache(None)
def top(A, p):
    """(nu, kappa', phi', psi'): the same with maxima."""
    if A is None:
        return (0, 1, 1, 2)
    ch = [top(c, p) for c in A]
    s = len(A) - p + sum(c[0] for c in ch)
    nu = max(0, s)
    e0, e1 = int(nu == 0), int(s == nu)
    K = F = P = 1
    for c in ch:
        K *= c[1]; F *= c[2]; P *= c[3]
    kap = e0 + e1 * K
    return (nu, kap, e0 * kap ** p + e1 * F, e0 * (kap ** p + kap) + e1 * P)

# ------------------------------------- ideals, Pos, Neg (by enumeration) ---

@lru_cache(None)
def ideal_values(A, p):
    """Sorted tuple of g(E) = sum_{v in E}(a_v - p) over the ideals E of V(A)
    (with multiplicity), the empty ideal first."""
    if A is None:
        return (0,)
    vals = [len(A) - p]
    for c in A:
        vals = [x + y for x in vals for y in ideal_values(c, p)]
    return (0,) + tuple(vals)

def is_pos(A, p):
    return all(v > 0 for v in ideal_values(A, p)[1:])

def is_neg(A, p):
    return all(v < 0 for v in ideal_values(A, p)[1:])

def in_Zlo(S, p):
    while S is not None and len(S) == 1:
        S = S[0]
    return is_pos(S, p) or (len(S) == p and all(is_pos(c, p) for c in S))

def in_Zhi(S, p):
    return is_neg(S, p) or (len(S) == p and all(is_neg(c, p) for c in S))

# -------------------------------------------------------------- main ---

def main():
    t0 = time.time()
    small = [S for N in range(1, 5) for S in open_trees(N, 3)] + open_trees(5, 2)
    pool = [S for N in range(1, 7) for S in open_trees(N, 4)] + \
           [S for N in range(7, 10) for S in open_trees(N, 2)]
    mid = [S for N in range(1, 8) for S in open_trees(N, 3)] + \
          [S for N in range(8, 12) for S in open_trees(N, 2)]
    mid = list(dict.fromkeys(mid))

    print("== 1. closed formulas against the general size recursion", flush=True)
    nf = 0
    for S in small:
        for p in (2, 3):
            L, R = Lpoly(S, C(p), C(p)), Rpoly(S, C(p), C(p))
            c = p * p * size(S) + p + 1
            check(lsh(QL(S, p, p), c) == L, ('PL', S, p))
            check(lsh(QR(S, p, p), c) == R, ('PR', S, p))
            check(sum(L.values()) == PsiN(p, S) and sum(R.values()) == 2 * PhiN(p, S), 'λ')
            nf += 1
    print(f"   {nf} cases ({time.time() - t0:.1f} s)", flush=True)

    print("== 2. leading coefficients, inequalities;  3. zero sets;  4. unary lemma", flush=True)
    nl = Counter()
    for S in pool:
        for p in (2, 3, 4, 5):
            mu, kap, phi, psi = low(S, p)
            nu, kap2, phi2, psi2 = top(S, p)
            vals = ideal_values(S, p)
            check(mu == min(vals) and kap == vals.count(mu), 'mu')
            check(nu == max(vals) and kap2 == vals.count(nu), 'nu')
            d, d2 = psi - 2 * phi, psi2 - 2 * phi2
            check(d >= 0 and d2 >= 0, ('delta', S, p))
            check(phi >= kap ** p and phi2 >= kap2 ** p, 'phi >= kappa^p')
            if nu >= 1:
                check(psi2 >= 2 ** (p + 1) * phi2, ('rho', S, p))
            check((d == 0) == in_Zlo(S, p), ('Zlo', show(S), p))
            check((d2 == 0) == in_Zhi(S, p), ('Zhi', show(S), p))
            nl['rec'] += 1
            if (p >= 4 and size(S) > 5) or size(S) > 8:
                continue
            Ps, Ph = Psipoly(S, p, p), Phipoly(S, p, p)
            for P in (Ps, Ph):
                check(min(P) >= (p + 1) * mu and max(P) <= (p + 1) * nu, 'degrees')
            check(Ps.get((p + 1) * mu, 0) == psi and Ph.get((p + 1) * mu, 0) == phi, 'low')
            check(Ps.get((p + 1) * nu, 0) == psi2 and Ph.get((p + 1) * nu, 0) == phi2, 'top')
            nl['poly'] += 1
            if S is not None and len(S) == 1:
                A = S[0]
                for n in range(2, p + 1):   # unary lemma, n <= p
                    va = ideal_values(A, n)
                    nuA, kA = max(va), va.count(max(va))
                    if nuA <= n - 2:
                        D = ladd(QL(S, n, p), lscale(QR(S, n, p), -1))
                        check(max(D) == 1 - n + nuA and D[max(D)] == -p * kA, ('unary', S, n, p))
                        nl['unary'] += 1
    print(f"   {nl['rec']} (S, p) by the recursions, {nl['poly']} against the polynomials, "
          f"{nl['unary']} instances of the unary lemma ({time.time() - t0:.1f} s)", flush=True)

    print("== 5. the theorem: Delta != 0 for S != eta, C_p (n = p)", flush=True)
    cases = Counter()
    coinc = []
    for S in mid:
        if S is None:
            continue
        for p in (2, 3, 4, 5):
            if S == C(p):
                check(not Delta(S, p), 'C_p trivial')
                continue
            d = low(S, p)[3] - 2 * low(S, p)[2]
            d2 = top(S, p)[3] - 2 * top(S, p)[2]
            if d > 0:
                case = 'c_lo > 0'
            elif d2 > 0:
                case = 'c_hi > 0'
            else:
                check(len(S) == 1 and is_neg(S, p), ('residual', S, p))
                case = 'unary Neg'
            cases[case] += 1
            if size(S) <= 5:
                check(Delta(S, p), ('Delta = 0', S, p))
            if PsiN(p, S) == 2 * PhiN(p, S):
                check(Delta(S, p), ('coincidence', S, p))
                coinc.append((show(S), p, case))
    print(f"   cases: {dict(cases)}", flush=True)
    print(f"   {len(coinc)} coincidences λ_L = λ_R with n = p, all with P_L != P_R; by case:"
          f" {dict(Counter(c[2] for c in coinc))} ({time.time() - t0:.1f} s)", flush=True)
    for name in ('C1[C2[C3,η]]', 'C2[C1[C1[C1[C1[C2[C2[C1,η],C2]]]]],C1[C1[C2]]]'):
        for c in coinc:
            if c[0] == name:
                print(f"   {name}, p = {c[1]}: {c[2]}", flush=True)

    print("== 6. (2^p-2)K^p - (1+K)^p + (1+K) >= K - 1", flush=True)
    for p in range(2, 12):
        for K in range(1, 60):
            check((2 ** p - 2) * K ** p - (1 + K) ** p + (1 + K) >= K - 1, ('h', p, K))
            check((1 + K) ** p <= 2 ** (p - 1) * (1 + K ** p), ('convex', p, K))

    print("== 7. evidence for n != p: coincidences have P_L != P_R", flush=True)
    nc = Counter()
    for S in mid:
        if S is None:
            continue
        for n in range(1, 6):
            for p in range(2, 6):
                if n == p or S == C(p):
                    continue
                if PsiN(n, S) == PhiN(n, S) + PhiN(p, S):
                    check(QL(S, n, p) != QR(S, n, p), ('n != p', S, n, p))
                    nc['<' if n < p else '>'] += 1
    print(f"   {sum(nc.values())} coincidences (n<p: {nc['<']}, n>p: {nc['>']}), "
          f"all separated ({time.time() - t0:.1f} s)")
    print("all assoc4 checks passed", flush=True)

if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print("FAILED", e)
        sys.exit(1)
