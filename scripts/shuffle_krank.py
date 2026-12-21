"""Graded structure of k-fold shuffles: exchange order and q-analogues.

Companion to sec:kgraduado in latex/extensiones/extensiones_V_asociatividad.tex and lean/ShuffleKRank.lean.
Trees carry their leaves: 'L' is a bare edge (eta), a tuple of trees is a
vertex with those inputs.  All trees here are stump-free.  A k-fold shuffle is
'L' (all coordinates are leaves) or (i, (R_1, ..., R_m)): a copy of the root
of the current subtree of S_i, with the shuffles above its m inputs.

Checked (exit status 1 on any failure):
  * enumeration count = the k-fold recursion sh (Prop. reck);
  * the statistics inv, coinv, kappa computed vertex by vertex have the
    generating functions given by the q-recursions (F_inv, F_kappa, G(q,t));
  * k = 2: inv(R) = |B_R| (height in the lattice of shuffles), F = rank poly;
  * linear trees: F_inv = q-multinomial = prod of Gaussian binomials;
  * reversal: G(S_k..S_1; q,t) = G(S_1..S_k; t,q);
  * N = inv + coinv is constant iff all vertices of all trees have the same
    arity m, and then N = sum_{|A|>=2} (m-1)^{|A|-2} prod_A n;
  * the sum over branches of the branch inversions has the q-recursion with
    weight sum_{l<i} D_l prod_{l' != l} leaves(S_l') and strictly increases
    along every exchange;
  * exchange order: acyclic, every exchange a cover, unique min R_min and max
    R_max, dual under reversal of the list, graded iff the criterion of
    teo:kgraduado, and then its rank function is kappa;
  * lattice property (conjecture), on every poset with at most LATTICE_MAX
    elements.
Runs in well under a minute.
"""
import sys
import itertools
import random
from functools import lru_cache
from itertools import combinations_with_replacement

sys.setrecursionlimit(100000)
LATTICE_MAX = 600
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('FAIL', msg)


# ------------------------------------------------------------ trees -------
def sub(t, path):
    for j in path:
        t = t[j]
    return t


def size(t):
    return 0 if t == 'L' else 1 + sum(size(c) for c in t)


def nleaves(t):
    return 1 if t == 'L' else sum(nleaves(c) for c in t)


def arities(t):
    if t == 'L':
        return set()
    s = {len(t)}
    for c in t:
        s |= arities(c)
    return s


def linear(t):
    return arities(t) <= {1}


def lin(n):
    t = 'L'
    for _ in range(n):
        t = (t,)
    return t


@lru_cache(None)
def trees_n(n, maxdeg):
    """Stump-free trees with n vertices, inputs as multisets, arity <= maxdeg."""
    if n == 0:
        return ('L',)
    pool = [(s, t) for s in range(n) for t in trees_n(s, maxdeg)]
    out = []
    for d in range(1, maxdeg + 1):
        for combo in combinations_with_replacement(range(len(pool)), d):
            if sum(pool[c][0] for c in combo) == n - 1:
                out.append(tuple(pool[c][1] for c in combo))
    return tuple(out)


def trees_upto(n, maxdeg=3):
    return [t for m in range(1, n + 1) for t in trees_n(m, maxdeg)]


# -------------------------------------------------------- polynomials -----
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def b_add(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
    return r


def b_mul(a, b):
    r = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + x * y
    return r


# ---------------------------------------------------- the recursions ------
def w_inv(ts, i):
    return sum(size(t) for t in ts[:i])


def w_co(ts, i):
    return sum(size(t) for t in ts[i + 1:])


def w_kap(ts, i):
    s, P = 0, 1
    for t in ts[:i]:
        s += size(t) * P
        P *= nleaves(t)
    return s


@lru_cache(None)
def sh(ts):
    if all(t == 'L' for t in ts):
        return 1
    tot = 0
    for i, t in enumerate(ts):
        if t != 'L':
            p = 1
            for c in t:
                p *= sh(ts[:i] + (c,) + ts[i + 1:])
            tot += p
    return tot


@lru_cache(None)
def Fq(ts, which):
    W = {'inv': w_inv, 'kap': w_kap}[which]
    if all(t == 'L' for t in ts):
        return (1,)
    res = [0]
    for i, t in enumerate(ts):
        if t != 'L':
            p = [0] * W(ts, i) + [1]
            for c in t:
                p = pmul(p, Fq(ts[:i] + (c,) + ts[i + 1:], which))
            res = padd(res, p)
    return tuple(trim(res))


@lru_cache(None)
def G(ts):
    """Bivariate sum q^inv t^coinv as a dict {(a, b): count}."""
    if all(t == 'L' for t in ts):
        return {(0, 0): 1}
    res = {}
    for i, t in enumerate(ts):
        if t != 'L':
            p = {(w_inv(ts, i), w_co(ts, i)): 1}
            for c in t:
                p = b_mul(p, G(ts[:i] + (c,) + ts[i + 1:]))
            res = b_add(res, p)
    return res


def depthsum(t):
    """Sum over the leaves of t of the number of vertices below the leaf."""
    if t == 'L':
        return 0
    return sum(depthsum(c) + nleaves(c) for c in t)


def w_br(ts, i):
    s = 0
    for l in range(i):
        P = 1
        for l2, t in enumerate(ts):
            if l2 != l:
                P *= nleaves(t)
        s += depthsum(ts[l]) * P
    return s


@lru_cache(None)
def Fbr(ts):
    if all(t == 'L' for t in ts):
        return (1,)
    res = [0]
    for i, t in enumerate(ts):
        if t != 'L':
            p = [0] * w_br(ts, i) + [1]
            for c in t:
                p = pmul(p, Fbr(ts[:i] + (c,) + ts[i + 1:]))
            res = padd(res, p)
    return tuple(trim(res))


def branch_inversions(R):
    """Sum over the root-to-leaf paths of R of the inversions of the word of
    tree indices crossed along the path."""
    tot = 0
    stack = [(R, ())]
    while stack:
        R, word = stack.pop()
        if R == 'L':
            tot += sum(1 for a in range(len(word)) for b in range(a + 1, len(word))
                       if word[a] > word[b])
            continue
        i, kids = R
        for c in kids:
            stack.append((c, word + (i,)))
    return tot


# ------------------------------------------------ explicit shuffles -------
def shuffles(ts):
    k = len(ts)

    @lru_cache(None)
    def gen(state):
        subs = [sub(ts[i], state[i]) for i in range(k)]
        if all(s == 'L' for s in subs):
            return ('L',)
        out = []
        for i in range(k):
            if subs[i] != 'L':
                kids = []
                for j in range(len(subs[i])):
                    st = list(state)
                    st[i] = state[i] + (j,)
                    kids.append(gen(tuple(st)))
                for combo in itertools.product(*kids):
                    out.append((i, combo))
        return tuple(out)

    return list(gen(tuple(() for _ in ts)))


def vertices(ts, R):
    """Yield (i, state) for every vertex of R."""
    stack = [(R, tuple(() for _ in ts))]
    while stack:
        R, state = stack.pop()
        if R == 'L':
            continue
        i, kids = R
        yield i, state
        for j, c in enumerate(kids):
            st = list(state)
            st[i] = state[i] + (j,)
            stack.append((c, tuple(st)))


def stats(ts, R):
    """(inv, coinv, kappa) from the definitions, vertex by vertex."""
    k = len(ts)
    inv = co = kap = 0
    for i, state in vertices(ts, R):
        subs = [sub(ts[l], state[l]) for l in range(k)]
        n = [size(s) for s in subs]
        inv += sum(n[:i])
        co += sum(n[i + 1:])
        P = 1
        for l in range(i):
            kap += n[l] * P
            P *= nleaves(subs[l])
    return inv, co, kap


def exchanges_up(R):
    """Shuffles obtained from R by one exchange moving a vertex of a later
    tree below a vertex of an earlier one."""
    res = []
    if R == 'L':
        return res
    i, kids = R
    if all(c != 'L' for c in kids) and len({c[0] for c in kids}) == 1 and kids[0][0] > i:
        j = kids[0][0]
        mw = len(kids[0][1])
        res.append((j, tuple((i, tuple(c[1][b] for c in kids)) for b in range(mw))))
    for p, c in enumerate(kids):
        for c2 in exchanges_up(c):
            res.append((i, kids[:p] + (c2,) + kids[p + 1:]))
    return res


def reverse_shuffle(R, k):
    if R == 'L':
        return 'L'
    i, kids = R
    return (k - 1 - i, tuple(reverse_shuffle(c, k) for c in kids))


def r_extreme(ts, top):
    """R_min (top=False): always cross the first non-eta tree; R_max: the last."""
    k = len(ts)

    def go(state):
        subs = [sub(ts[i], state[i]) for i in range(k)]
        idx = [i for i in range(k) if subs[i] != 'L']
        if not idx:
            return 'L'
        i = idx[-1] if top else idx[0]
        kids = []
        for j in range(len(subs[i])):
            st = list(state)
            st[i] = state[i] + (j,)
            kids.append(go(tuple(st)))
        return (i, tuple(kids))

    return go(tuple(() for _ in ts))


def poset(ts, want_lattice):
    Rs = shuffles(ts)
    N = len(Rs)
    ix = {R: n for n, R in enumerate(Rs)}
    up = [[ix[R2] for R2 in exchanges_up(R)] for R in Rs]
    reach = [None] * N
    lens = [None] * N
    onstack = [False] * N
    acyclic = [True]

    def go(n):
        if reach[n] is not None:
            return
        onstack[n] = True
        for m in up[n]:
            if onstack[m]:
                acyclic[0] = False
                continue
            go(m)
        onstack[n] = False
        r = 1 << n
        for m in up[n]:
            if reach[m] is not None:
                r |= reach[m]
        reach[n] = r
        if up[n]:
            lens[n] = (min(lens[m][0] for m in up[n]) + 1, max(lens[m][1] for m in up[n]) + 1)
        else:
            lens[n] = (0, 0)

    for n in range(N):
        go(n)
    hasdown = [False] * N
    for n in range(N):
        for m in up[n]:
            hasdown[m] = True
    mins = [Rs[n] for n in range(N) if not hasdown[n]]
    maxs = [Rs[n] for n in range(N) if not up[n]]
    covers = all(not any(m2 != m and (reach[m2] >> m) & 1 for m2 in up[n])
                 for n in range(N) for m in up[n])
    graded = all(a == b for a, b in lens)
    lattice = None
    if want_lattice and N <= LATTICE_MAX:
        byreach = set(reach)
        lattice = all((reach[a] & reach[b]) in byreach for a in range(N) for b in range(a + 1, N))
    return dict(Rs=Rs, up=up, acyclic=acyclic[0], mins=mins, maxs=maxs, covers=covers,
                graded=graded, lattice=lattice)


def criterion(ts):
    ts = [t for t in ts if t != 'L']
    if len(ts) <= 2 or all(linear(t) for t in ts):
        return True
    if len(ts) == 3:
        A = [arities(t) for t in ts]
        if all(len(a) == 1 for a in A):
            p, r, m = (min(a) for a in A)
            return r == p + m - 1
    return False


# -------------------------------------------------------- k = 2: B_R ------
def edge_le(e, v):
    """e ⊑ v: the edge with path e lies on the path from the root to out(v)."""
    return v[:len(e)] == e


def B_set(ts, R):
    S, T = ts
    VS = [p for p in paths(S)]
    B = set()
    for i, state in vertices(ts, R):
        if i == 1:  # a copy a ⊗ w of w = vertex at state[1], a = state[0]
            for v in VS:
                if edge_le(state[0], v):
                    B.add((v, state[1]))
    return B


def paths(t, p=()):
    if t == 'L':
        return []
    out = [p]
    for j, c in enumerate(t):
        out += paths(c, p + (j,))
    return out


# --------------------------------------------------------------- main -----
def gauss(a, b):
    """[a+b choose b]_q by q-Pascal."""
    @lru_cache(None)
    def g(a, b):
        if a == 0 or b == 0:
            return (1,)
        return tuple(padd(list(g(a - 1, b)), [0] * a + list(g(a, b - 1))))
    return list(g(a, b))


def main():
    random.seed(1)
    small = trees_upto(2, 3)            # 12 trees: C1, C2, C3 and 9 with 2 vertices
    tiny = trees_upto(3, 2)

    # 1-2: counts and statistics, k = 3 and k = 4 (posets with <= 400 elements)
    tuples = [c for c in itertools.product(small, repeat=3) if sh(c) <= 400]
    tuples += [c for c in itertools.product(trees_upto(1, 2) + list(trees_n(2, 2)), repeat=4)
               if sum(size(t) for t in c) <= 5 and sh(c) <= 400]
    tuples += [c for c in itertools.product(tiny, repeat=3)
               if sum(size(t) for t in c) <= 5 and sh(c) <= 400]
    nstat = 0
    for ts in tuples:
        Rs = shuffles(ts)
        check(len(Rs) == sh(ts), f'count {ts}')
        inv_d, kap_d, biv = [0], [0], {}
        for R in Rs:
            a, b, c = stats(ts, R)
            while len(inv_d) <= a:
                inv_d.append(0)
            while len(kap_d) <= c:
                kap_d.append(0)
            inv_d[a] += 1
            kap_d[c] += 1
            biv[(a, b)] = biv.get((a, b), 0) + 1
        check(trim(inv_d) == list(Fq(ts, 'inv')), f'F_inv {ts}')
        check(trim(kap_d) == list(Fq(ts, 'kap')), f'F_kap {ts}')
        check(biv == G(ts), f'G {ts}')
        rev = tuple(reversed(ts))
        check(G(rev) == {(b, a): v for (a, b), v in G(ts).items()}, f'reversal {ts}')
        # N = inv + coinv constant iff all arities equal
        Ns = {a + b for (a, b) in biv}
        allar = set().union(*(arities(t) for t in ts))
        if sum(t != 'L' for t in ts) >= 3:
            check((len(Ns) == 1) == (len(allar) == 1), f'N constant iff equal arity {ts}')
        if len(allar) == 1:
            d = min(allar) - 1
            n = [size(t) for t in ts]
            Nf = sum(d ** (len(A) - 2) * eval('*'.join(map(str, (n[i] for i in A))))
                     for r in range(2, len(n) + 1) for A in itertools.combinations(range(len(n)), r))
            check(Ns == {Nf}, f'N formula {ts}')
        if sh(ts) <= 100:
            br = {R: branch_inversions(R) for R in Rs}
            d = [0] * (max(br.values()) + 1)
            for v in br.values():
                d[v] += 1
            check(trim(d) == list(Fbr(ts)), f'F_br {ts}')
            check(all(br[R2] > br[R] for R in Rs for R2 in exchanges_up(R)),
                  f'branch inversions strictly increase {ts}')
        nstat += 1
    print(f'statistics and q-recursions: {nstat} tuples (k = 3, 4)')

    # 3: k = 2, inv = |B_R|, F = rank polynomial (q-recursion of Prop. qrec)
    pairs = [(S, T) for S in trees_upto(3, 3) for T in trees_upto(3, 3)]
    random.shuffle(pairs)
    for S, T in pairs[:300]:
        ts = (S, T)
        for R in shuffles(ts):
            check(stats(ts, R)[0] == len(B_set(ts, R)), f'k=2 inv=|B_R| {ts}')
        check(Fq(ts, 'inv') == Fq(ts, 'kap'), f'k=2 inv=kap {ts}')
        G2 = G(ts)
        check({a + b for (a, b) in G2} == {size(S) * size(T)}, f'k=2 homogeneous {ts}')
    print('k = 2: inv = |B_R| and F_inv = F_kappa = F_{S,T}: 300 pairs')

    # 4: linear trees, q-multinomial
    for ns in itertools.product(range(4), repeat=3):
        ts = tuple(lin(n) for n in ns)
        prod_ = [1]
        acc = 0
        for n in ns:
            prod_ = pmul(prod_, gauss(acc, n))
            acc += n
        check(list(Fq(ts, 'inv')) == trim(prod_), f'q-multinomial {ns}')
        check(Fq(ts, 'inv') == Fq(ts, 'kap'), f'linear inv=kap {ns}')
    print('linear trees: q-multinomial for all (n1,n2,n3) in [0,3]^3')

    # degree of F_inv versus inv(R_max) = sum_i n_i (sum_{l<i} n_l) prod_{j>i} leaves_j
    nfail = 0
    for ts in itertools.product(small, repeat=3):
        n = [size(t) for t in ts]
        lv = [nleaves(t) for t in ts]
        top = sum(n[i] * sum(n[:i]) * eval('*'.join(['1'] + [str(x) for x in lv[i + 1:]]))
                  for i in range(3))
        deg = len(Fq(ts, 'inv')) - 1
        check(deg >= top, f'deg F >= inv(R_max) {ts}')
        nfail += deg != top
    check(nfail == 657, 'deg F = inv(R_max) fails in 657 of 1728 triples')
    print(f'deg F_inv > inv(R_max) in {nfail} of {len(small) ** 3} triples')

    # 5-7: the exchange order
    k3 = [c for c in itertools.product(small, repeat=3) if sh(c) <= 250]
    k4 = [c for c in itertools.product(trees_upto(1, 2) + list(trees_n(2, 1)), repeat=4)
          if sum(size(t) for t in c) <= 5 and sh(c) <= 250]
    ngr = nlat = nlat_checked = 0
    for ts in k3 + k4:
        P = poset(ts, want_lattice=True)
        Rs, up = P['Rs'], P['up']
        check(P['acyclic'], f'acyclic {ts}')
        check(P['covers'], f'every exchange is a cover {ts}')
        check(P['mins'] == [r_extreme(ts, False)], f'unique min {ts}')
        check(P['maxs'] == [r_extreme(ts, True)], f'unique max {ts}')
        check(P['graded'] == criterion(ts), f'graded iff criterion {ts}')
        if P['graded']:
            ngr += 1
            kap = {R: stats(ts, R)[2] for R in Rs}
            check(all(kap[Rs[m]] == kap[R] + 1 for R, u in zip(Rs, up) for m in u),
                  f'rank = kappa {ts}')
        if P['lattice'] is not None:
            nlat_checked += 1
            nlat += P['lattice']
            check(P['lattice'], f'lattice {ts}')
        # duality: reversing the coordinates is an anti-isomorphism
        k = len(ts)
        rev = tuple(reversed(ts))
        Q = poset(rev, want_lattice=False)
        qix = {R: n for n, R in enumerate(Q['Rs'])}
        E1 = {(qix[reverse_shuffle(Rs[m], k)], qix[reverse_shuffle(R, k)])
              for R, u in zip(Rs, up) for m in u}
        E2 = {(n, m) for n, u in enumerate(Q['up']) for m in u}
        check(E1 == E2, f'duality {ts}')
    print(f'exchange order: {len(k3) + len(k4)} tuples (k = 3, 4); graded {ngr} '
          f'(exactly the criterion); lattice {nlat}/{nlat_checked} checked')

    # corolla triples: graded iff r = p + m - 1
    for p, r, m in itertools.product(range(1, 4), repeat=3):
        ts = (tuple('L' * p), tuple('L' * r), tuple('L' * m))
        P = poset(ts, want_lattice=True)
        check(P['graded'] == (r == p + m - 1), f'corollas {p, r, m}')
        check(P['lattice'] is not False, f'corollas lattice {p, r, m}')
    print('corolla triples (C_p, C_r, C_m), 1 <= p, r, m <= 3: graded iff r = p + m - 1')

    if FAIL:
        print(len(FAIL), 'failures')
        sys.exit(1)
    print('all checks passed')


if __name__ == '__main__':
    main()
