"""Palindromic rank polynomials, part II: truncation, stems, caterpillars, spiders.

F_{S,T}(q) = sum over ideals I of P = V(S)^op x V(T) of q^{|I|}, computed by the
q-recursion F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j) (a tree is the
tuple of its children; () is a vertex without children).  F_{S,T} is
palindromic iff F_{S,T} = F_{T,S} (reversal law).  Companion of
teo:primeradif in latex/extensiones/extensiones_II_rangos.tex and lean/ShuffleSymmetry2.lean.

Notation (root at depth 1): S^{(m)} = forest of the vertices v with
h(v) = |S_v| <= m (an up-set), S_{(m)} = subtree of the vertices at depth
<= m, eta_j(S) = #{v : h(v) = j}, delta_j(S) = #{v at depth j}, w_S = eta_1.

Checks (exit status 1 if one fails), all exact:
  1. truncation lemma: c_j(S,T) = c_j(S,T_{(m)}) for j <= m and
     c_{m+1}(S,T) = c_{m+1}(S,T_{(m)}) + w_S delta_{m+1}(T)          (<= 7 vertices)
  2. top lemma: c_j(S,T) = [q^j] prod_{C in S^{(m)}} F(C,T) for j <= m (<= 7)
  3. first-difference theorem: if S^{(m-1)} = T^{(m-1)}, S_{(m-1)} = T_{(m-1)}
     (as rooted forests) then c_j(S,T) = c_j(T,S) for j < m and
     c_m(S,T) - c_m(T,S) = eta_m(S) - eta_m(T) - w (delta_m(S) - delta_m(T))
     for m >= 2, at the first m where the truncations differ          (<= 8)
  4. c_3(S,T) = f_3(S) + (2 C(w,2) + a_S) r_T + w_S (C(r_T,2) + g_T)   (<= 8)
  5. stem lemma: with k_T the stem length of T and rho_T the degree of its
     first branching vertex, c_j(S,T) = [q^j] H_S for j <= k_T and
     c_{k_T+1}(S,T) = [q^{k_T+1}] H_S + (rho_T - 1) w_S, H_S = prod 1/(1-q^{h(v)})
                                                                        (<= 8)
  6. same top, different stems: F(L_a + X, L_b + X) is not palindromic
     (X with root degree >= 2, |V(X)| <= 5, 0 <= a < b <= 5), first
     asymmetric coefficient c_{a+2}; the largest first index found is printed
  7. caterpillars and spiders up to 9 vertices: the only palindromic pairs
     are S = T and pairs of linear trees (consistency with the theorems)
  8. the mixed case: c_3(S,T) - c_3(T,S) = 1 + w^2 - lambda_3 - w g_S for
     S = C_{w-1}[C,...,C, C_1^j[St_2]], T a spider with w legs of length >= 2
  9. Y = C_1[St_2] against C_2[L_2, L_c]: first difference c_4 (c = 3) or c_5
     (c >= 4), and c_5 is constant (38 against 35) for c >= 5 (c <= 12)
 10. the sign of mean - n_S n_T / 2 is not transitive (a 3-cycle)

With the argument --hash13 the script also writes, compiles (cc -O2) and runs a
C program that evaluates F_{S,T}(z) - F_{T,S}(z) modulo 2^61 - 1 for all
20299^2 ordered pairs of rooted trees with at most 13 vertices (about 3.3 GB of
memory and 10 s): a non-zero value proves F_{S,T} != F_{T,S}, and it reports
the pairs with equal values other than S = T and pairs of linear trees (none).
"""
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import comb

OK = True


def fail(msg):
    global OK
    OK = False
    print("FAIL:", msg)


# ------------------------------------------------------------------ trees ---

def gen_trees(nmax):
    """trees[n] = sorted list of canonical rooted trees with n vertices."""
    trees = {1: [()]}
    forests = {0: {()}}
    for m in range(1, nmax):
        fs = set()
        for k in range(1, m + 1):
            for t in trees[k]:
                for f in forests[m - k]:
                    fs.add(tuple(sorted(f + (t,))))
        forests[m] = fs
        trees[m + 1] = sorted(fs)
    return trees


def all_trees(nmax):
    tr = gen_trees(nmax)
    return [t for n in range(1, nmax + 1) for t in tr[n]]


SIZE = {}


def size(t):
    if t not in SIZE:
        SIZE[t] = 1 + sum(size(c) for c in t)
    return SIZE[t]


def leaves(t):
    return 1 if not t else sum(leaves(c) for c in t)


def linear(t):
    return not t or (len(t) == 1 and linear(t[0]))


def chain(n):
    t = ()
    for _ in range(n - 1):
        t = (t,)
    return t


def canon(t):
    return tuple(sorted(canon(c) for c in t))


def top(t, m):
    """S^{(m)} as a sorted tuple of trees."""
    if size(t) <= m:
        return (t,)
    return tuple(sorted(x for c in t for x in top(c, m)))


def trunc(t, m):
    """S_{(m)}: vertices at depth <= m, root at depth 1."""
    if m <= 1:
        return ()
    return tuple(sorted(trunc(c, m - 1) for c in t))


def hooks(t, acc=None):
    acc = [0] * (size(t) + 2) if acc is None else acc
    acc[size(t)] += 1
    for c in t:
        hooks(c, acc)
    return acc


def levels(t, d=1, acc=None):
    acc = [0] * (size(t) + 2) if acc is None else acc
    acc[d] += 1
    for c in t:
        levels(c, d + 1, acc)
    return acc


def stem(t):
    """(k, rho): k vertices before and including the first vertex with != 1 children."""
    k = 1
    while len(t) == 1:
        t = t[0]
        k += 1
    return k, len(t)


def ones(t):
    return (1 if t == ((),) else 0) + sum(ones(c) for c in t)


def count_shape(t, shape):
    return (1 if t == shape else 0) + sum(count_shape(c, shape) for c in t)


def is_caterpillar(t):
    nl = [c for c in t if c]
    return len(nl) <= 1 and all(is_caterpillar(c) for c in nl)


def is_spider(t):
    return all(linear(c) for c in t)


# ------------------------------------------------------------ polynomials ---

def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, x in enumerate(b):
        r[i] += x
    return r


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


MEMO = {}


def F(S, T):
    k = (S, T)
    if k not in MEMO:
        p = [1]
        for s in S:
            p = pmul(p, F(s, T))
        r = [1]
        for t in T:
            r = pmul(r, F(S, t))
        MEMO[k] = padd(p, [0] * size(S) + r)
    return MEMO[k]


def coef(p, j):
    return p[j] if 0 <= j < len(p) else 0


def hook_series(S, deg):
    """Coefficients 0..deg of prod_v 1/(1 - q^{h(v)})."""
    out = [1] + [0] * deg
    for h, mult in enumerate(hooks(S)):
        for _ in range(mult if h > 0 else 0):
            for j in range(h, deg + 1):
                out[j] += out[j - h]
    return out


# ----------------------------------------------------------------- checks ---

def check_truncation(trees):
    bad = 0
    for S in trees:
        for T in trees:
            a = F(S, T)
            dT = levels(T)
            for m in range(1, size(T) + 1):
                b = F(S, canon(trunc(T, m)))
                if any(coef(a, j) != coef(b, j) for j in range(m + 1)):
                    bad += 1
                if m + 1 < len(a) and m + 1 < len(dT):
                    if coef(a, m + 1) != coef(b, m + 1) + leaves(S) * dT[m + 1]:
                        bad += 1
    print("1. truncation lemma and its correction term (<= %d vertices):" % size(trees[-1]),
          "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("truncation lemma")


def check_top(trees):
    bad = 0
    for S in trees:
        for T in trees:
            a = F(S, T)
            for m in range(1, size(S) + 1):
                p = [1]
                for C in top(S, m):
                    p = pmul(p, F(C, T))
                if any(coef(a, j) != coef(p, j) for j in range(m + 1)):
                    bad += 1
    print("2. top lemma (<= %d vertices):" % size(trees[-1]), "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("top lemma")


def check_first_difference(trees):
    bad = npairs = 0
    for S in trees:
        eS, dS = hooks(S), levels(S)
        for T in trees:
            if S == T:
                continue
            npairs += 1
            eT, dT = hooks(T), levels(T)
            a, b = F(S, T), F(T, S)
            m = 1
            while top(S, m) == top(T, m) and trunc(S, m) == trunc(T, m):
                m += 1
            if any(a[j] != b[j] for j in range(min(m, len(a)))):
                bad += 1
            elif m < len(a):
                if m == 1:
                    pred = leaves(S) - leaves(T)
                else:
                    g = lambda v, j: v[j] if j < len(v) else 0
                    pred = (g(eS, m) - g(eT, m)) - leaves(S) * (g(dS, m) - g(dT, m))
                if a[m] - b[m] != pred:
                    bad += 1
    print("3. first-difference theorem on %d ordered pairs:" % npairs, "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("first-difference theorem")


def check_c3(trees):
    bad = 0
    for S in trees:
        w = leaves(S)
        f3 = comb(w, 3) + ones(S) * (w - 1) + count_shape(S, ((), ())) + count_shape(S, chain(3))
        for T in trees:
            c = F(S, T)
            if len(c) > 3:
                g = sum(len(x) for x in T)
                if c[3] != f3 + (2 * comb(w, 2) + ones(S)) * len(T) + w * (comb(len(T), 2) + g):
                    bad += 1
    print("4. formula for c_3:", "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("c_3")


def check_stem(trees):
    bad = 0
    for S in trees:
        for T in trees:
            if linear(T):
                continue
            k, rho = stem(T)
            a = F(S, T)
            H = hook_series(S, k + 1)
            if any(coef(a, j) != H[j] for j in range(k + 1)):
                bad += 1
            if k + 1 < len(a) and a[k + 1] != H[k + 1] + (rho - 1) * leaves(S):
                bad += 1
    print("5. stem lemma (hook series):", "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("stem lemma")


def check_same_top():
    bad = 0
    worst = (0, None)
    for n in range(3, 6):
        for X in gen_trees(n)[n]:
            if len(X) < 2:
                continue
            for a in range(0, 6):
                for b in range(a + 1, 6):
                    S, T = X, X
                    for _ in range(a):
                        S = (S,)
                    for _ in range(b):
                        T = (T,)
                    p, q = F(S, T), F(T, S)
                    k0 = min((j for j in range(len(p)) if p[j] != q[j]), default=None)
                    if k0 != a + 2:
                        bad += 1
                    if k0 is not None and k0 > worst[0]:
                        worst = (k0, (a, b, X))
    print("6. same top, different stems: first asymmetric coefficient c_{a+2} in all cases;",
          "largest index %d for (a, b, X) = %s:" % (worst[0], worst[1]), "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("same top")


def check_classes(nmax):
    trees = [t for t in all_trees(nmax) if is_caterpillar(t) or is_spider(t)]
    bad = 0
    for S in trees:
        for T in trees:
            if S != T and not (linear(S) and linear(T)) and F(S, T) == F(T, S):
                bad += 1
    print("7. caterpillars and spiders with <= %d vertices (%d trees): unexplained palindromic pairs:"
          % (nmax, len(trees)), bad)
    if bad:
        fail("classes")


def check_mixed():
    bad = cnt = 0
    for w in range(2, 5):
        for j in range(0, 3):
            top_ = ((), ())
            for _ in range(j):
                top_ = (top_,)
            S = canon(tuple([()] * (w - 2) + [top_]))
            gS = sum(len(x) for x in S)
            for legs in [(2,) * w, (2,) * (w - 1) + (3,), (3,) * w, (2,) * (w - 1) + (5,), (4,) * (w - 1) + (2,)]:
                T = canon(tuple(chain(l) for l in legs))
                lam3 = sum(1 for l in legs if l >= 3)
                d = F(S, T)[3] - F(T, S)[3]
                cnt += 1
                if d != 1 + w * w - lam3 - w * gS:
                    bad += 1
                if F(S, T)[:3] != F(T, S)[:3]:
                    bad += 1
    print("8. mixed caterpillar/spider case, c_3 difference on %d pairs:" % cnt, "ok" if bad == 0 else "FAILED (%d)" % bad)
    if bad:
        fail("mixed case")


def check_Y():
    Y = (((), ()),)
    bad = 0
    rows = []
    for c in range(3, 13):
        T = canon((chain(2), chain(c)))
        p, q = F(Y, T), F(T, Y)
        k0 = min(j for j in range(len(p)) if p[j] != q[j])
        rows.append((c, k0, p[k0], q[k0]))
        if k0 != (4 if c == 3 else 5) or (c >= 5 and (p[5], q[5]) != (38, 35)):
            bad += 1
    print("9. Y = C_1[St_2] vs C_2[L_2, L_c], (c, first index, values):", rows[:4], "...",
          "ok" if bad == 0 else "FAILED")
    if bad:
        fail("Y family")


def check_mean_cycle():
    A, B, C = (((), (), ()),), ((((), ()),),), ((), (((), ()),))

    def dev(S, T):
        c = F(S, T)
        return Fraction(2 * sum(k * x for k, x in enumerate(c)) - size(S) * size(T) * sum(c), 2 * sum(c))
    d = (dev(A, B), dev(B, C), dev(C, A))
    print("10. mean - n_S n_T/2 on the cycle C_1[St_3] -> C_1[C_1[St_2]] -> C_2[C, C_1[St_2]] -> C_1[St_3]:",
          [str(x) for x in d])
    if not all(x > 0 for x in d):
        fail("mean cycle")


# ------------------------------------------------------- 13-vertex search ---

C_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const uint64_t P = (((uint64_t)1) << 61) - 1;
static inline uint64_t mulmod(uint64_t a, uint64_t b) {
    u128 x = (u128)a * b;
    uint64_t r = (uint64_t)(x & P) + (uint64_t)(x >> 61);
    if (r >= P) r -= P; return r;
}
int main(void) {
    const uint64_t Z = 1234567891011ULL;
    int M; if (scanf("%d", &M) != 1) return 2;
    int *sz = malloc(M * sizeof(int)), *lin = malloc(M * sizeof(int));
    int *koff = malloc((M + 1) * sizeof(int)), *kid = malloc((size_t)M * 16 * sizeof(int));
    int nk = 0;
    for (int i = 0; i < M; i++) {
        int k; if (scanf("%d %d %d", &sz[i], &lin[i], &k) != 3) return 2;
        koff[i] = nk;
        for (int j = 0; j < k; j++) { if (scanf("%d", &kid[nk]) != 1) return 2; nk++; }
    }
    koff[M] = nk;
    uint64_t zp[64]; zp[0] = 1; for (int i = 1; i < 64; i++) zp[i] = mulmod(zp[i-1], Z);
    uint64_t *H = malloc((size_t)M * M * sizeof(uint64_t));
    if (!H) { printf("no memory\n"); return 2; }
    for (int a = 0; a < M; a++) {
        uint64_t *Ha = H + (size_t)a * M;
        for (int b = 0; b < M; b++) {
            uint64_t p = 1, r = 1;
            for (int j = koff[a]; j < koff[a+1]; j++) p = mulmod(p, H[(size_t)kid[j] * M + b]);
            for (int j = koff[b]; j < koff[b+1]; j++) r = mulmod(r, Ha[kid[j]]);
            uint64_t v = p + mulmod(zp[sz[a]], r); if (v >= P) v -= P;
            Ha[b] = v;
        }
    }
    long long diag = 0, linp = 0, bad = 0;
    for (int a = 0; a < M; a++)
        for (int b = a; b < M; b++)
            if (H[(size_t)a * M + b] == H[(size_t)b * M + a]) {
                if (a == b) diag++; else if (lin[a] && lin[b]) linp++;
                else { bad++; if (bad <= 10) printf("CANDIDATE %d %d\n", a, b); }
            }
    printf("%d %lld %lld %lld\n", M, diag, linp, bad);
    return bad ? 1 : 0;
}
"""


def hash13(nmax=13):
    t0 = time.time()
    trees = all_trees(nmax)
    idx = {t: i for i, t in enumerate(trees)}
    lines = [str(len(trees))]
    for t in trees:
        lines.append("%d %d %d %s" % (size(t), 1 if linear(t) else 0, len(t), " ".join(str(idx[c]) for c in t)))
    with tempfile.TemporaryDirectory() as d:
        src, exe = os.path.join(d, "h.c"), os.path.join(d, "h")
        with open(src, "w") as f:
            f.write(C_SOURCE)
        subprocess.run(["cc", "-O2", "-o", exe, src], check=True)
        res = subprocess.run([exe], input="\n".join(lines), capture_output=True, text=True)
    out = res.stdout.strip().splitlines()
    M, diag, linp, bad = map(int, out[-1].split())
    print("hashed search, rooted trees with <= %d vertices: %d trees, %d ordered pairs; equal values "
          "only for S = T (%d) and pairs of linear trees (%d unordered); unexplained: %d (%.0fs)"
          % (nmax, M, M * M, diag, linp, bad, time.time() - t0))
    if res.returncode != 0 or bad or linp != nmax * (nmax - 1) // 2:
        fail("13-vertex hashed search: %s" % out[:10])


if __name__ == "__main__":
    t0 = time.time()
    check_truncation(all_trees(7))
    check_top(all_trees(7))
    t8 = all_trees(8)
    check_first_difference(t8)
    check_c3(t8)
    check_stem(t8)
    check_same_top()
    check_classes(9)
    check_mixed()
    check_Y()
    check_mean_cycle()
    print("(%.1fs)" % (time.time() - t0))
    if "--hash13" in sys.argv:
        hash13()
    print("ALL OK" if OK else "SOME CHECK FAILED")
    sys.exit(0 if OK else 1)
