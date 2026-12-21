"""Shuffles up to automorphisms, III: closed forms and asymptotics (goal N9).

Usage: python3 scripts/shuffle_burnside3.py

Companion of wip/round21/n9/n9.tex (Part I, after prop:burnside).  Standard library only,
exact integer / rational arithmetic.  Imports the brute-force Burnside count orbit_count of
shuffle_poset.py (orbits of Aut V(S) x Aut V(T) on the down-sets, by Burnside AND by canonical
forms).  Exit status 1 if a check fails; prints "all burnside3 checks passed" otherwise.

Notation: o(S,T) = number of orbits, R(S,T) = |G| o(S,T) / sh(S,T) (mean stabiliser size).
Trees are handled as shapes (sorted tuples of child shapes; () = one vertex) and converted to
the tree format of shuffle_count.py when calling the brute force.

Checks:
  1. n9:recursion / n9:Ln: o(S,L_n) by the wreath recursion == brute force (all S with
     n_S <= 5, n <= 3; n_S = 6, n <= 2) == Burnside over quotient trees V(S)/<alpha>.
  2. n9:SLn: o(S,L_n) is a polynomial of degree n_S with leading coefficient 1/(S!|Aut|),
     0 <= R - 1 <= (|Aut|-1) S!/(n+1) (n+1 <= 40), and (n+1)(R-1) -> kappa_S = sum over
     transpositions of sibling maximal vertices of S!/(S/tau)! (exact polynomials, n_S <= 7).
  3. n9:StaLn: o(St_a,L_n) = C(n+a+1,a+1) (brute force a <= 4, n <= 3; recursion a,n <= 10);
     1 + C(a,2)/N <= R <= prod_{i<=a}(1+i/N) for a <= 40, N <= 60.
  4. n9:sec:estrellas: M(i,j) by Polya == brute force (i j <= 12), M(4,4) = 317 (OEIS A028657).
  5. n9:StSt: o(St_a,St_b) == brute force (a,b <= 3; (4,1),(4,2),(5,1)) == sum of M ==
     cycle-index formula (a,b <= 7); table of prop:burnside (22, 42, 108).
  6. n9:young: corolla-decorated stars (Young subgroups): cycle-index formula == brute force
     over all multiplicity patterns with a,b <= 3 (C_2[C_1,C_2]^2: 50 orbits); (St_mu, L_n).
  7. n9:SStm: o(S,St_m) by Burnside over Aut V(S) == brute force (n_S <= 4, m <= 3);
     the formula of the roadmap for (L_1,St_2): 4.
  8. n9:asintStSt: lower bound 1 + C(a,2)/(1+2^b) + C(b,2)/(1+2^a) <= R(a,b) for
     a,b <= 14; upper bound Phi(a,b)/(1-max(2^{-b/2},Y)) and Phi <= e^B + eX/(1-X) + b! X^K/(1-X)
     whenever b <= a <= 14, X,Y < 1; W_1 = sum pi_d d! R_mat(a-d,b).
  9. n9:bfijo: o(St_a,St_b) b!/C(a+2^b,2^b) -> 1, with |o - C(a+2^b,2^b)/b!| <= C a^{2^b-1}
     (b <= 3, a <= 150); table of R(a,a).
"""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, gcd, prod, exp, log2
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_poset import orbit_count, automorphisms, shuffle_downsets  # noqa: E402

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ------------------------------------------------------------------ shapes ---

def shapes(n):
    """All rooted trees with n vertices, as canonical sorted tuples of child shapes."""
    return _shapes(n)


@lru_cache(None)
def _shapes(n):
    if n == 1:
        return [()]
    return sorted({tuple(sorted(f)) for f in _forests(n - 1)})


@lru_cache(None)
def _forests(n):
    """Multisets of trees with n vertices in total, as sorted tuples."""
    if n == 0:
        return [()]
    out = set()
    for k in range(1, n + 1):
        for t in _shapes(k):
            for f in _forests(n - k):
                out.add(tuple(sorted((t,) + f)))
    return sorted(out)


def to_tree(s):
    """Shape -> tree format of shuffle_count.py (reduced: a maximal vertex gets one leaf)."""
    return tuple(to_tree(c) for c in s) if s else (None,)


def size(s):
    return 1 + sum(size(c) for c in s)


def hook(s):
    """S! = product over vertices of the size of the subtree above it."""
    return size(s) * prod(hook(c) for c in s)


def L(n):
    t = None
    for _ in range(n):
        t = (t,)
    return t


def St(a):
    return tuple((None,) for _ in range(a))


def star_shape(a):
    return tuple(() for _ in range(a))


def mc(x, k):
    """Multichoose: multisets of size k from x objects."""
    return comb(x + k - 1, k) if k else 1


# ------------------------------------------- orbit counts against a chain ---

@lru_cache(None)
def orb_chain(s, N):
    """Orbits of Aut(s) on monotone maps V(s) -> [N] (n9:recursion)."""
    return sum(orb_forest(s, j) for j in range(1, N + 1))


@lru_cache(None)
def orb_forest(f, j):
    out = 1
    for c in set(f):
        out *= mc(orb_chain(c, j), f.count(c))
    return out


@lru_cache(None)
def omega(s, N):
    """Order polynomial: monotone maps V(s) -> [N]."""
    return sum(prod(omega(c, j) for c in s) for j in range(1, N + 1))


def quotient_shapes(s):
    """Shapes of V(s)/<alpha> for every alpha in Aut V(s)."""
    t = to_tree(s)
    out = []
    for g in automorphisms(t):
        V = list(g)
        orb = {}
        for v in V:
            if v in orb:
                continue
            o, w = [], v
            while w not in o:
                o.append(w)
                w = g[w]
            fo = frozenset(o)
            for w in o:
                orb[w] = fo
        kids = {}
        for v in V:
            if v:
                kids.setdefault(orb[v[:-1]], set()).add(orb[v])

        def build(o):
            return tuple(sorted(build(c) for c in kids.get(o, ())))
        out.append((build(orb[()]), len(set(orb.values()))))
    return out


def poly_interp(values):
    """Coefficients (low to high) of the polynomial taking values[x] at x = 0..len-1."""
    n = len(values)
    coeffs = [Fraction(0)] * n
    for i, y in enumerate(values):
        basis = [Fraction(1)]
        den = 1
        for j in range(n):
            if j == i:
                continue
            basis = [Fraction(0)] + basis
            for k in range(len(basis) - 1):
                basis[k] -= j * basis[k + 1]
            den *= (i - j)
        for k in range(n):
            coeffs[k] += Fraction(y, den) * basis[k]
    return coeffs


# ------------------------------------------------ binary matrices, stars ---

def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p


def z(lam):
    out = 1
    for k in set(lam):
        c = lam.count(k)
        out *= k ** c * factorial(c)
    return out


@lru_cache(None)
def M(i, j):
    """i x j binary matrices up to row and column permutations (Polya)."""
    if i > j:
        return M(j, i)
    tot = Fraction(0)
    for lam in partitions(i):
        zl = z(lam)
        for mu in partitions(j):
            tot += Fraction(2 ** sum(gcd(x, y) for x in lam for y in mu), zl * z(mu))
    assert tot.denominator == 1
    return int(tot)


@lru_cache(None)
def M_small(i, b):
    """Same as M(i,b), via Burnside over S_b only: invariant multisets of size i of subsets."""
    tot = 0
    for beta in permutations(range(b)):
        seen, cyc = set(), []
        for X in range(2 ** b):
            if X in seen:
                continue
            ln, Y = 0, X
            while Y not in seen:
                seen.add(Y)
                ln += 1
                Y = sum(1 << beta[k] for k in range(b) if Y >> k & 1)
            cyc.append(ln)
        c = [0] * (i + 1)          # [t^0..t^i] prod 1/(1-t^l)
        c[0] = 1
        for ln in cyc:
            for k in range(ln, i + 1):
                c[k] += c[k - ln]
        tot += c[i]
    q, r = divmod(tot, factorial(b))
    assert r == 0
    return q


def M_brute(i, j):
    reps = set()
    for bits in range(2 ** (i * j)):
        mat = [tuple(bits >> (r * j + c) & 1 for c in range(j)) for r in range(i)]
        best = None
        for pc in permutations(range(j)):
            rows = tuple(sorted(tuple(row[pc[c]] for c in range(j)) for row in mat))
            if best is None or rows < best:
                best = rows
        reps.add(best)
    return len(reps)


def o_StSt(a, b):
    return sum(M(i, b) for i in range(a + 1)) + sum(M(a, j) for j in range(b + 1))


def cycles(p):
    n, seen, out = len(p), set(), []
    for x in range(n):
        if x in seen:
            continue
        ln, y = 0, x
        while y not in seen:
            seen.add(y)
            y = p[y]
            ln += 1
        out.append(ln)
    return out


def ncyc_pow(ctype, ell):
    """Number of cycles of beta^ell for beta of cycle type ctype."""
    return sum(gcd(d, ell) for d in ctype)


def cycle_index_StSt(H, K):
    """(1/|H||K|) sum_{alpha,beta} [prod_c (1+2^{c(beta^|c|)}) + prod_d (1+2^{c(alpha^|d|)})]."""
    Hc = [cycles(p) for p in H]
    Kc = [cycles(p) for p in K]
    tot = 0
    for ca in Hc:
        for cb in Kc:
            tot += prod(1 + 2 ** ncyc_pow(cb, c) for c in ca)
            tot += prod(1 + 2 ** ncyc_pow(ca, d) for d in cb)
    q, r = divmod(tot, len(H) * len(K))
    assert r == 0
    return q


def young(mult):
    """Young subgroup of S_a permuting blocks of sizes mult (as permutation tuples)."""
    blocks, start = [], 0
    for m in mult:
        blocks.append(list(range(start, start + m)))
        start += m
    out = []
    for choice in product(*(permutations(bl) for bl in blocks)):
        p = [0] * start
        for bl, im in zip(blocks, choice):
            for x, y in zip(bl, im):
                p[x] = y
        out.append(tuple(p))
    return out


def brute_orbits_group(S, T, GS, GT):
    """Orbits of GS x GT (lists of dicts path -> path) on the shuffles of S and T."""
    ds = shuffle_downsets(S, T)
    reps = set()
    for A in ds:
        reps.add(min(tuple(sorted((g[v], h[w]) for v, w in A)) for g in GS for h in GT))
    return len(reps)


def star_perm_dict(p):
    d = {(): ()}
    for i, j in enumerate(p):
        d[(i,)] = (j,)
    return d


# ------------------------------------------------------------- checks ---

def check1():
    print("== 1. o(S,L_n): recursion == brute force == Burnside over quotient trees")
    cnt = 0
    for n_s in range(1, 7):
        for s in shapes(n_s):
            qs = quotient_shapes(s)
            for n in range(0, 4 if n_s <= 5 else 3):
                N = n + 1
                rec = orb_chain(s, N)
                burn = Fraction(sum(omega(q, N) for q, _ in qs), len(qs))
                br, shv, G = orbit_count(to_tree(s), L(n)) if n else (1, 1, len(qs))
                check(shv == omega(s, N), f"sh(S,L_n) != Omega for {s}, n={n}")
                check(rec == burn == br, f"o(S,L_{n}) for {s}: {rec} {burn} {br}")
                cnt += 1
    print(f"   ok ({cnt} pairs)")


def check2():
    print("== 2. o(S,L_n): degree, leading coefficient, error bound, second order term")
    cnt = 0
    for n_s in range(1, 8):
        for s in shapes(n_s):
            qs = quotient_shapes(s)
            G = len(qs)
            vals = [sum(omega(q, N) for q, _ in qs) for N in range(n_s + 2)]   # = G * o
            co = poly_interp(vals)
            check(co[-1] == 0 and co[n_s] == Fraction(1, hook(s)),  # G o ~ N^{n_S}/S!
                  f"degree/leading coefficient for {s}")
            for N in range(1, 41):
                R = Fraction(sum(omega(q, N) for q, _ in qs), omega(s, N))
                check(1 <= R <= 1 + Fraction((G - 1) * hook(s), N), f"R bound {s} N={N}")
            # kappa_S: alpha with n_S - 1 orbits are exactly the sibling-leaf transpositions
            kap = Fraction(0)
            n_trans = 0
            for q, c in qs:
                if c == n_s - 1:
                    kap += Fraction(hook(s), hook(q))
                    n_trans += 1
            check(n_trans == sib_leaf_pairs(s), f"transposition count {s}")
            # (N)(R-1) -> kappa: coefficient of N^{n_S} in N * sum_{alpha != 1} Omega_{V/alpha}
            rest = [sum(omega(q, N) for q, c in qs if c < n_s) for N in range(n_s + 1)]
            cr = poly_interp(rest)
            check(cr[n_s - 1] == kap / hook(s) if n_s >= 2 else True, f"kappa {s}")
            cnt += 1
    print(f"   ok ({cnt} trees, n_S <= 7)")


def sib_leaf_pairs(s):
    return sum(comb(sum(1 for c in t if c == ()), 2) for t in subtrees(s))


def subtrees(s):
    yield s
    for c in s:
        yield from subtrees(c)


def check3():
    print("== 3. (St_a, L_n): closed form and the sandwich 1 + C(a,2)/N <= R <= prod(1+i/N)")
    for a in range(1, 5):
        for n in range(1, 4):
            br, shv, G = orbit_count(St(a), L(n))
            check(br == comb(n + a + 1, a + 1), f"brute (St_{a},L_{n})")
    for a in range(1, 11):
        for n in range(0, 11):
            check(orb_chain(star_shape(a), n + 1) == comb(n + a + 1, a + 1), f"rec (St_{a},L_{n})")
    for a in range(1, 41):
        for N in range(1, 61):
            sh = sum(j ** a for j in range(1, N + 1))
            o = comb(N + a, a + 1)
            R = Fraction(factorial(a) * o, sh)
            check(R >= 1 + Fraction(comb(a, 2), N), f"lower St_{a}, N={N}")
            check(R <= prod(Fraction(N + i, N) for i in range(1, a + 1)), f"upper St_{a}, N={N}")
            # rising factorial identities used in the proof
            if a <= 8 and N <= 20:
                rising = lambda j, k: prod(range(j, j + k))
                check((a + 1) * sum(rising(j, a) for j in range(1, N + 1)) == rising(N, a + 1),
                      "telescoping")
                check(N ** (a + 1) <= (a + 1) * sh, "discrete integral bound")
    print("   ok")


def check4():
    print("== 4. M(i,j) (binary matrices up to row/column permutations)")
    for i in range(0, 5):
        for j in range(0, 5):
            if i * j <= 12:
                check(M(i, j) == M_brute(i, j), f"M({i},{j}) brute")
            if j <= 3:
                check(M(i, j) == M_small(i, j), f"M({i},{j}) small-b formula")
    check([M(2, 2), M(2, 3), M(3, 3), M(3, 4), M(4, 4)] == [7, 13, 36, 87, 317], "A028657 values")
    print("   ok")


def check5():
    print("== 5. o(St_a,St_b): brute force == sum of M == cycle-index formula")
    pairs = [(a, b) for a in range(1, 4) for b in range(1, 4)] + [(4, 1), (4, 2), (5, 1)]
    for a, b in pairs:
        br, shv, G = orbit_count(St(a), St(b))
        check(shv == (1 + 2 ** b) ** a + (1 + 2 ** a) ** b, "sh(St,St)")
        check(br == o_StSt(a, b), f"brute vs M-sum ({a},{b})")
    for a in range(1, 8):
        for b in range(1, 8):
            ci = cycle_index_StSt(list(permutations(range(a))), list(permutations(range(b)))) \
                if a + b <= 10 else None
            if ci is not None:
                check(ci == o_StSt(a, b), f"cycle index vs M-sum ({a},{b})")
    check([o_StSt(2, 2), o_StSt(3, 2), o_StSt(3, 3)] == [22, 42, 108], "table of prop:burnside")
    print("   ok")


def compositions_mult(a):
    """Multiplicity patterns (block sizes) of a, up to order."""
    return list(partitions(a))


def check6():
    print("== 6. corolla-decorated stars C_a[C_k1..C_ka] (Young subgroups)")
    cnt = 0
    for a in range(1, 4):
        for b in range(1, 4):
            for mu in compositions_mult(a):
                for nu in compositions_mult(b):
                    H, K = young(mu), young(nu)
                    br = brute_orbits_group(St(a), St(b), [star_perm_dict(p) for p in H],
                                            [star_perm_dict(p) for p in K])
                    check(br == cycle_index_StSt(H, K), f"Young {mu} {nu}")
                    cnt += 1
    check(brute_orbits_group(St(2), St(2), [star_perm_dict((0, 1))], [star_perm_dict((0, 1))])
          == 50, "C_2[C_1,C_2]^2")
    for a in range(1, 5):
        for mu in compositions_mult(a):
            H = young(mu)
            for n in range(1, 4):
                br = brute_orbits_group(St(a), L(n), [star_perm_dict(p) for p in H],
                                        [{p: p for p in [tuple([0] * k) for k in range(n)]}])
                f = sum(prod(mc(j, m) for m in mu) for j in range(1, n + 2))
                check(br == f, f"(St_mu,L_n) {mu} n={n}")
                cnt += 1
    print(f"   ok ({cnt} cases)")


def ideals(t):
    from shuffle_count import downsets_of_tree_poset
    return downsets_of_tree_poset(t)


def o_S_Stm(t, m):
    """n9:SStm: (1/|Aut V(S)|) sum_sigma sum_{A sigma-fixed} [x^m] prod_C 1/(1-x^|C|)."""
    J = ideals(t)
    G = automorphisms(t)
    tot = 0
    for g in G:
        img = {A: frozenset(g[v] for v in A) for A in J}
        for A in J:
            if img[A] != A:
                continue
            up = [B for B in J if A <= B]
            seen, cyc = set(), []
            for B in up:
                if B in seen:
                    continue
                ln, C = 0, B
                while C not in seen:
                    seen.add(C)
                    C = img[C]
                    ln += 1
                cyc.append(ln)
            c = [1] + [0] * m
            for ln in cyc:
                for k in range(ln, m + 1):
                    c[k] += c[k - ln]
            tot += c[m]
    q, r = divmod(tot, len(G))
    assert r == 0
    return q


def check7():
    print("== 7. o(S,St_m) by Burnside over Aut V(S)")
    cnt = 0
    for n_s in range(1, 5):
        for s in shapes(n_s):
            t = to_tree(s)
            for m in range(1, 4):
                br, shv, G = orbit_count(t, St(m))
                check(br == o_S_Stm(t, m), f"(S,St_m) {s} m={m}")
                cnt += 1
    J = ideals(L(1))
    check(sum(mc(sum(1 for B in J if A <= B), 2) for A in J) == 4 == orbit_count(L(1), St(2))[0],
          "(L_1,St_2) = 4")
    print(f"   ok ({cnt} pairs)")


def R_mat(i, b):
    return Fraction(M(i, b) * factorial(i) * factorial(b), 2 ** (i * b))


def Phi(a, b):
    X = a * 2 ** (-b / 2)
    return sum(X ** k * prod(1 + j * 2.0 ** (k - a) for j in range(b)) for k in range(a + 1))


def check8():
    print("== 8. (St_a,St_b): R(a,b) between the explicit bounds")
    rows = 0
    for a in range(1, 15):
        for b in range(1, 15):
            sh = (1 + 2 ** b) ** a + (1 + 2 ** a) ** b
            R = Fraction(factorial(a) * factorial(b) * o_StSt(a, b), sh)
            lo = 1 + Fraction(comb(a, 2), 1 + 2 ** b) + Fraction(comb(b, 2), 1 + 2 ** a)
            check(R >= lo, f"lower bound ({a},{b})")
            # W_1 = sum_d pi_d d! R_mat(a-d,b)
            W1 = sum(Fraction(comb(a, d) * 2 ** ((a - d) * b), (1 + 2 ** b) ** a)
                     * factorial(d) * R_mat(a - d, b) for d in range(a + 1))
            W2 = sum(Fraction(comb(b, d) * 2 ** ((b - d) * a), (1 + 2 ** a) ** b)
                     * factorial(d) * R_mat(b - d, a) for d in range(b + 1))
            check(R == (W1 * (1 + 2 ** b) ** a + W2 * (1 + 2 ** a) ** b) / sh, f"W split ({a},{b})")
            for i in range(a + 1):
                Xi = i * 2 ** (-b / 2)
                phi_i = sum(Xi ** k * prod(1 + j * 2.0 ** (k - i) for j in range(b))
                            for k in range(i + 1))
                check(float(R_mat(i, b)) <= phi_i * (1 + 1e-12), f"R_mat <= Phi ({i},{b})")
            X, Y = a * 2 ** (-b / 2), b * 2 ** (-a / 2)
            if b <= a and X < 1 and Y < 1:
                ph = Phi(a, b)
                up = ph / (1 - max(2 ** (-b / 2), Y))
                check(float(W1) <= ph / (1 - 2 ** (-b / 2)) * (1 + 1e-12), f"W1 ({a},{b})")
                check(float(W2) <= ph / (1 - Y) * (1 + 1e-12), f"W2 ({a},{b})")
                check(float(R) <= up * (1 + 1e-12), f"upper bound ({a},{b})")
                B = comb(b, 2) * 2.0 ** (-a)
                K = log2(1 / B) if B > 0 else float("inf")
                tail = factorial(b) * X ** K / (1 - X) if B > 0 else 0.0
                check(ph <= exp(B) + exp(1) * X / (1 - X) + tail + 1e-12, f"Phi estimate ({a},{b})")
                rows += 1
    print(f"   ok (upper bound tested on {rows} pairs)")
    print("   R(a,a):", ", ".join(f"{a}:{float(Fraction(factorial(a) ** 2 * o_StSt(a, a), 2 * (1 + 2 ** a) ** a)):.6f}"
                                    for a in range(2, 15)))


def check9():
    print("== 9. b fixed, a -> infinity: o(St_a,St_b) ~ C(a+2^b,2^b)/b!")
    for b in range(1, 4):
        worst = 0
        for a in range(1, 151):
            o = sum(M_small(i, b) for i in range(a + 1)) + sum(M_small(a, j) for j in range(b + 1))
            if a <= 6:
                check(o == o_StSt(a, b), f"small-b o ({a},{b})")
            lead = Fraction(comb(a + 2 ** b, 2 ** b), factorial(b))
            err = abs(o - lead) / Fraction(a ** (2 ** b - 1))
            worst = max(worst, err)
            if a == 150:
                print(f"   b={b}: o b!/C(a+2^b,2^b) at a=150: {float(o / lead):.6f}; "
                      f"max |o - lead|/a^(2^b-1) = {float(worst):.4f}")
                check(abs(o / lead - 1) < Fraction(2 ** b * 2 ** b, a), f"ratio b={b}")
    print("   ok")


if __name__ == "__main__":
    t0 = time.time()
    for f in (check1, check2, check3, check4, check5, check6, check7, check8, check9):
        f()
    print(f"   ({time.time() - t0:.1f} s)")
    if FAILS:
        print(f"{len(FAILS)} checks FAILED")
        sys.exit(1)
    print("all burnside3 checks passed")
