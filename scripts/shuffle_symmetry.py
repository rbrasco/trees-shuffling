"""When is the rank polynomial F_{S,T}(q) of the shuffle lattice palindromic?

F_{S,T}(q) = sum over ideals I of V(S)^op x V(T) of q^{|I|}, computed by the
q-recursion F(S,T) = prod_i F(S_i,T) + q^{n_S} prod_j F(S,T_j) (as in
shuffle_rank.py; a tree is the tuple of its children, () a vertex without
children, bare leaf edges omitted).  By the reversal law
F_{T,S}(q) = q^{n_S n_T} F_{S,T}(1/q), F_{S,T} is palindromic iff
F_{S,T} = F_{T,S}.

Checks, for all ordered pairs of rooted trees with at most NEXACT (= 9)
vertices each (486 trees, 236196 pairs), with exact polynomials (packed into
big integers, Kronecker substitution):

  * F_{S,T} is palindromic exactly when S = T or both trees are linear
    (and the paper's count of 127 pairs for <= 7 vertices);
  * c_1(S,T) = w_S (number of leaves) and c_2(S,T) = d_2(S) + w_S r_T, with
    d_2(S) the number of 2-element descendant-closed vertex sets and r_T the
    root degree (ShuffleSymmetry.lean: coeff_rankPoly_one/_two);
  * the stronger observation that already the mean rank, F'(1)/F(1), equals
    n_S n_T / 2 only in those cases;
  * agreement with shuffle_rank.rank_poly on all pairs with <= 6 vertices.

Then, for all pairs with at most NHASH (default 10, argument 1) vertices,
F_{S,T} - F_{T,S} is evaluated at a fixed point modulo the prime 2^61 - 1; a
non-zero value proves F_{S,T} != F_{T,S}, so finding no unexplained pair with
equal values proves the claim for those sizes.  (With NHASH = 12 this covers
7813 trees and 61042969 pairs and takes about three minutes.)

Exits with status 1 if any check fails.
"""
import os
import sys
import time
from array import array

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

NEXACT = 9
NHASH = int(sys.argv[1]) if len(sys.argv) > 1 else 10
OK = True


def fail(msg):
    global OK
    OK = False
    print("FAIL:", msg)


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


def index_trees(nmax):
    trees = gen_trees(nmax)
    allt = [t for n in range(1, nmax + 1) for t in trees[n]]
    idx = {t: i for i, t in enumerate(allt)}
    kids = [[idx[c] for c in t] for t in allt]
    size = [0] * len(allt)
    for i in range(len(allt)):
        size[i] = 1 + sum(size[c] for c in kids[i])
    linear = [False] * len(allt)
    for i in range(len(allt)):
        linear[i] = not kids[i] or (len(kids[i]) == 1 and linear[kids[i][0]])
    return trees, allt, kids, size, linear


def leaves(t):
    return 1 if not t else sum(leaves(c) for c in t)


def d2(t):
    """Number of 2-element descendant-closed vertex sets of t."""
    w = [leaves(c) for c in t]
    e2 = sum(w[i] * w[j] for i in range(len(w)) for j in range(i + 1, len(w)))
    return (1 if t == ((),) else 0) + sum(d2(c) for c in t) + e2


# ------------------------------------------------------------ exact part ---
t0 = time.time()
trees, allt, kids, size, linear = index_trees(NEXACT)
M = len(allt)
print("trees with <= %d vertices:" % NEXACT, [len(trees[n]) for n in range(1, NEXACT + 1)], "total", M)
B = NEXACT * NEXACT + 8          # bits per coefficient; F(1) = sh(S,T) <= 2^(n_S n_T)
MASK = (1 << B) - 1
F = [[0] * M for _ in range(M)]
for a, b in sorted(((a, b) for a in range(M) for b in range(M)), key=lambda p: size[p[0]] + size[p[1]]):
    p = 1
    for s in kids[a]:
        p *= F[s][b]
    r = 1
    for t in kids[b]:
        r *= F[a][t]
    F[a][b] = p + (r << (B * size[a]))


def coeffs(a, b):
    x, out = F[a][b], []
    for _ in range(size[a] * size[b] + 1):
        out.append(x & MASK)
        x >>= B
    return out


pal = [(a, b) for a in range(M) for b in range(M) if F[a][b] == F[b][a]]
explained = [(a, b) for (a, b) in pal if a == b or (linear[a] and linear[b])]
nlin = sum(linear)
print("ordered pairs %d, palindromic %d (= %d with S = T + %d with S != T both linear)"
      % (M * M, len(pal), M, nlin * (nlin - 1)))
if len(pal) != len(explained) or len(pal) != M + nlin * (nlin - 1):
    fail("unexplained palindromic pairs: %s" % [(allt[a], allt[b]) for (a, b) in pal if (a, b) not in explained][:5])
small = [i for i in range(M) if size[i] <= 7]
n7 = sum(1 for a in small for b in small if F[a][b] == F[b][a])
print("pairs with <= 7 vertices: %d, palindromic %d (paper: 7225, 127)" % (len(small) ** 2, n7))
if (len(small) ** 2, n7) != (7225, 127):
    fail("count for <= 7 vertices")

W = [leaves(t) for t in allt]
D2 = [d2(t) for t in allt]
bad = 0
for a in range(M):
    for b in range(M):
        c = coeffs(a, b)
        if c[0] != 1 or c[1] != W[a] or (len(c) > 2 and c[2] != D2[a] + W[a] * len(kids[b])):
            bad += 1
        if F[a][b] == F[b][a] and W[a] != W[b]:
            bad += 1
print("c_0 = 1, c_1 = w_S, c_2 = d_2(S) + w_S r_T on all pairs:", "ok" if bad == 0 else "FAILED (%d)" % bad)
if bad:
    fail("low coefficients")

meanhalf = 0
for a in range(M):
    for b in range(M):
        c = coeffs(a, b)
        if 2 * sum(k * x for k, x in enumerate(c)) == size[a] * size[b] * sum(c):
            if not (a == b or (linear[a] and linear[b])):
                meanhalf += 1
print("pairs with mean rank n_S n_T / 2 other than S = T or both linear:", meanhalf)
if meanhalf:
    fail("mean-rank observation")

try:
    from shuffle_rank import rank_poly
    mism = 0
    six = [i for i in range(M) if size[i] <= 6]
    for a in six:
        for b in six:
            ref = list(rank_poly(allt[a], allt[b]))
            if ref != coeffs(a, b):
                mism += 1
    print("agreement with shuffle_rank.rank_poly on %d pairs (<= 6 vertices):" % len(six) ** 2,
          "ok" if mism == 0 else "FAILED (%d)" % mism)
    if mism:
        fail("cross-check with shuffle_rank.py")
except ImportError as e:
    fail("cannot import shuffle_rank: %s" % e)
print("exact part: %.1fs" % (time.time() - t0))
del F

# ----------------------------------------------------------- hashed part ---
t1 = time.time()
trees, allt, kids, size, linear = index_trees(NHASH)
M = len(allt)
P = (1 << 61) - 1
Z = 1234567891011
zp = [pow(Z, k, P) for k in range(NHASH + 2)]
H = [array('q', [0]) * M for _ in range(M)]
bysize = [[] for _ in range(2 * NHASH + 1)]
for a in range(M):
    for b in range(M):
        bysize[size[a] + size[b]].append((a, b))
for lst in bysize:
    for a, b in lst:
        Ha = H[a]
        p = 1
        for s in kids[a]:
            p = p * H[s][b] % P
        r = 1
        for t in kids[b]:
            r = r * Ha[t] % P
        Ha[b] = (p + zp[size[a]] * r) % P
cand = [(a, b) for a in range(M) for b in range(a + 1, M)
        if H[a][b] == H[b][a] and not (linear[a] and linear[b])]
print("hashed search, trees with <= %d vertices (%d trees, %d ordered pairs): %d unexplained candidates (%.1fs)"
      % (NHASH, M, M * M, len(cand), time.time() - t1))
if cand:
    fail("hashed candidates (verify exactly): %s" % [(allt[a], allt[b]) for a, b in cand[:5]])

print("ALL OK" if OK else "SOME CHECK FAILED")
sys.exit(0 if OK else 1)
