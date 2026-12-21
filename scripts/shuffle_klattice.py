"""The exchange order on k-fold shuffles is a lattice.

Companion to teo:kreticulo in latex/extensiones/extensiones_V_asociatividad.tex and
lean/ShuffleKLattice.lean. Trees carry their leaves: 'L' is a bare edge, a
tuple of trees is a vertex with those inputs (stump-free). A k-fold shuffle is
'L' or (i, (R_1, ..., R_m)): a copy of the root of the current subtree of S_i
with the shuffles above its m inputs. A branch is a tuple lam of leaves; its
word lists the vertices (i, path) crossed from the root. Inv(R) is the set of
triples (lam, u, u') with u in S_l, u' in S_l', l < l', u' before u on lam
(stored as a bitmask).

Checked (exit status 1 on any failure):
  * R -> (words of the branches) is injective, and the families of words in
    the image are exactly the consistent ones (two branches agree up to and
    including their first separating letter), on small lists;
  * every ascending exchange enlarges Inv strictly;
  * the exchange order is inclusion of Inv (lema:orden);
  * greedy(Inv R) = R;
  * for all pairs (a, b): greedy(Inv a | Inv b) is the join, the order is a
    lattice, and the descent of the key lemma: in every R with
    Inv R >= X = Inv a | Inv b, R != greedy(X), a topmost X-bad vertex has
    all its children copies of the same vertex v_l, and exchanging there
    stays in U(X) (lema:clave);
  * the two negative remarks: restricting to two trees is not a 2-fold
    shuffle in c(ab|ba), and the componentwise join in the product of the
    multinomial lattices of the branches leaves the image for (C2, L1, L1).
Runs in well under a minute.
"""
import sys
import itertools
from functools import lru_cache
from itertools import combinations_with_replacement

sys.setrecursionlimit(100000)
FAIL = []
DESC = [0]


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('FAIL', msg)


def sub(t, path):
    for j in path:
        t = t[j]
    return t


def size(t):
    return 0 if t == 'L' else 1 + sum(size(c) for c in t)


@lru_cache(None)
def trees_n(n, maxdeg):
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


def leaf_paths(t, p=()):
    if t == 'L':
        return [p]
    return [q for j, c in enumerate(t) for q in leaf_paths(c, p + (j,))]


def lin(n):
    t = 'L'
    for _ in range(n):
        t = (t,)
    return t


def nshuffles(ts):
    k = len(ts)

    @lru_cache(None)
    def go(st):
        subs = [sub(ts[i], st[i]) for i in range(k)]
        if all(s == 'L' for s in subs):
            return 1
        tot = 0
        for i in range(k):
            if subs[i] != 'L':
                p = 1
                for j in range(len(subs[i])):
                    s2 = list(st); s2[i] = st[i] + (j,)
                    p *= go(tuple(s2))
                tot += p
        return tot
    return go(tuple(() for _ in ts))


class Problem:
    def __init__(self, ts):
        self.ts = ts
        self.k = k = len(ts)
        self.lams = list(itertools.product(*[leaf_paths(t) for t in ts]))
        # ground set: (lam, u, u2), u in tree l, u2 in tree l2 > l, both on lam
        self.idx = {}
        for lam in self.lams:
            ch = [[(l, lam[l][:d]) for d in range(len(lam[l]))] for l in range(k)]
            for l in range(k):
                for l2 in range(l + 1, k):
                    for u in ch[l]:
                        for u2 in ch[l2]:
                            self.idx[(lam, u, u2)] = len(self.idx)
        self._mask = {}

    def shuffles(self):
        ts, k = self.ts, self.k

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
                        st = list(state); st[i] = state[i] + (j,)
                        kids.append(gen(tuple(st)))
                    for combo in itertools.product(*kids):
                        out.append((i, combo))
            return tuple(out)
        return list(gen(tuple(() for _ in ts)))

    def branches(self, R):
        out = {}
        stack = [(R, tuple(() for _ in range(self.k)), ())]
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

    def inv(self, R):
        m = 0
        idx = self.idx
        for lam, w in self.branches(R).items():
            for a in range(len(w)):
                for b in range(a + 1, len(w)):
                    if w[a][0] > w[b][0]:
                        m |= 1 << idx[(lam, w[b], w[a])]
        return m

    def mask(self, e, i):
        """bits (lam, v_i(e), u2) with lam above e and u2 remaining at e, tree(u2) > i"""
        key = (e, i)
        if key in self._mask:
            return self._mask[key]
        k = self.k
        v = (i, e[i])
        m = 0
        for lam in self.lams:
            if all(lam[l][:len(e[l])] == e[l] for l in range(k)):
                for l2 in range(i + 1, k):
                    for d in range(len(e[l2]), len(lam[l2])):
                        m |= 1 << self.idx[(lam, v, (l2, lam[l2][:d]))]
        self._mask[key] = m
        return m

    def greedy(self, X):
        ts, k = self.ts, self.k

        def go(e):
            subs = [sub(ts[i], e[i]) for i in range(k)]
            idx = [i for i in range(k) if subs[i] != 'L']
            if not idx:
                return 'L'
            for i in idx:
                if not (X & self.mask(e, i)):
                    break
            else:
                raise AssertionError('all blocked')
            kids = []
            for j in range(len(subs[i])):
                st = list(e); st[i] = e[i] + (j,)
                kids.append(go(tuple(st)))
            return (i, tuple(kids))
        return go(tuple(() for _ in ts))


def exchanges_up(R):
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


def popcount(x):
    return bin(x).count('1')


def descent_check(P, X, R):
    """R in U(X), R != greedy(X): find a topmost X-bad vertex; check that its
    children are copies of the same vertex v_l of the greedy tree l and that
    the descending exchange there stays in U(X). Returns the new shuffle."""
    ts, k = P.ts, P.k

    def choice(e):
        subs = [sub(ts[i], e[i]) for i in range(k)]
        for i in range(k):
            if subs[i] != 'L' and not (X & P.mask(e, i)):
                return i
        return None

    def go(R, e):
        """returns (has_bad, new_R or None)"""
        if R == 'L':
            return False, None
        i, kids = R
        for p, c in enumerate(kids):
            st = list(e); st[i] = e[i] + (p,)
            bad, new = go(c, tuple(st))
            if bad:
                return True, (i, kids[:p] + (new,) + kids[p + 1:]) if new is not None else None
        l = choice(e)
        if l == i:
            return False, None
        # x is a topmost X-bad vertex
        ok = l is not None and l < i and all(c != 'L' and c[0] == l for c in kids)
        if not ok:
            return True, None
        mv = len(kids[0][1])
        return True, (l, tuple((i, tuple(c[1][b] for c in kids)) for b in range(mv)))

    bad, new = go(R, tuple(() for _ in ts))
    return new if bad else None


def analyse(ts):
    P = Problem(ts)
    Rs = P.shuffles()
    N = len(Rs)
    check(N == nshuffles(ts), f'count {ts}')
    ix = {R: n for n, R in enumerate(Rs)}
    I = [P.inv(R) for R in Rs]
    check(len(set(I)) == N, f'Inv injective {ts}')
    up = [[ix[R2] for R2 in exchanges_up(R)] for R in Rs]
    check(all(I[n] & ~I[m] == 0 and I[m] != I[n] for n in range(N) for m in up[n]),
          f'exchanges enlarge Inv {ts}')
    reach = [0] * N
    for n in sorted(range(N), key=lambda n: -popcount(I[n])):
        r = 1 << n
        for m in up[n]:
            r |= reach[m]
        reach[n] = r
    check(all(((reach[a] >> b) & 1) == (1 if I[a] & ~I[b] == 0 else 0)
              for a in range(N) for b in range(N)), f'order = inclusion {ts}')
    check(all(P.greedy(I[n]) == Rs[n] for n in range(N)), f'greedy(Inv R) = R {ts}')
    upsets = set(reach)
    ok_lat = ok_join = ok_desc = True
    for a in range(N):
        for b in range(a + 1, N):
            ub = reach[a] & reach[b]
            if ub not in upsets:
                ok_lat = False
            X = I[a] | I[b]
            g = ix[P.greedy(X)]
            if reach[g] != ub:
                ok_join = False
            # descent lemma on every R in U(X) (all of them for small posets)
            if N <= 40:
                for R in range(N):
                    if R != g and X & ~I[R] == 0:
                        DESC[0] += 1
                        new = descent_check(P, X, Rs[R])
                        if new is None or new not in ix or X & ~I[ix[new]] != 0 \
                                or ix[Rs[R]] not in up[ix[new]]:
                            ok_desc = False
    check(ok_lat, f'lattice {ts}')
    check(ok_join, f'greedy join {ts}')
    check(ok_desc, f'descent lemma {ts}')
    return N


# ------------------------------------- consistent families of words ------
def chains(ts, lam):
    return [[(i, lam[i][:d]) for d in range(len(lam[i]))] for i in range(len(ts))]


def words(ch):
    k = len(ch)
    out = []

    def rec(pos, w):
        if all(pos[i] == len(ch[i]) for i in range(k)):
            out.append(tuple(w))
            return
        for i in range(k):
            if pos[i] < len(ch[i]):
                p2 = list(pos); p2[i] += 1
                rec(p2, w + [ch[i][pos[i]]])
    rec([0] * k, [])
    return out


def split_letters(lam, mu):
    out = set()
    for i in range(len(lam)):
        a, b = lam[i], mu[i]
        if a != b:
            d = 0
            while a[d] == b[d]:
                d += 1
            out.add((i, a[:d]))
    return out


def consistent(fam):
    lams = list(fam)
    for x in range(len(lams)):
        for y in range(x + 1, len(lams)):
            lam, mu = lams[x], lams[y]
            sp = split_letters(lam, mu)
            w1, w2 = fam[lam], fam[mu]
            p = next(n for n, c in enumerate(w1) if c in sp)
            if w1[:p + 1] != w2[:p + 1]:
                return False
    return True


def count_consistent(ts):
    lams = list(itertools.product(*[leaf_paths(t) for t in ts]))
    W = [words(chains(ts, lam)) for lam in lams]
    return sum(consistent(dict(zip(lams, ws))) for ws in itertools.product(*W))


def main():
    L1, L2, C2, C3 = lin(1), lin(2), ('L', 'L'), ('L', 'L', 'L')
    V = (L1, 'L')

    # 1: consistent families of words = shuffles
    for ts in [(L1, L1, C2), (C2, L1, L1), (C2, C2, L1), (C3, L1, L1), (L2, C2, L1),
               (V, L1, L1), (C2, L1, L1, L1)]:
        P = Problem(ts)
        Rs = P.shuffles()
        fams = {tuple(sorted(P.branches(R).items())) for R in Rs}
        check(len(fams) == len(Rs), f'branch words injective {ts}')
        check(all(consistent(P.branches(R)) for R in Rs), f'shuffles consistent {ts}')
        check(count_consistent(ts) == len(Rs), f'consistent families = shuffles {ts}')
    print('consistent families of branch words = k-fold shuffles: 7 lists')

    # 2: negative remarks
    ts = (L1, L1, C2)
    R = (2, ((0, ((1, ('L',)),)), (1, ((0, ('L',)),))))       # c(ab|ba)
    br = Problem(ts).branches(R)
    check(len({tuple(x for x in w if x[0] < 2) for w in br.values()}) == 2,
          'c(ab|ba): the relative order of a and b depends on the branch')
    ts = (C2, L1, L1)
    P = Problem(ts)
    R1 = (0, ((1, ((2, ('L',)),)), (2, ((1, ('L',)),))))       # a(bc|cb)
    R2 = (1, ((0, ((2, ('L',)), (2, ('L',)))),))               # ba(c|c)
    B1, B2 = P.branches(R1), P.branches(R2)

    def wjoin(w1, w2):
        U = set()
        for w in (w1, w2):
            U |= {(w[b], w[a]) for a in range(len(w)) for b in range(a + 1, len(w)) if w[a][0] > w[b][0]}
        cands = [w for w in words([list(x for x in w1 if x[0] == i) for i in range(3)])
                 if {(w[b], w[a]) for a in range(len(w)) for b in range(a + 1, len(w))
                     if w[a][0] > w[b][0]} >= U]
        return min(cands, key=lambda w: sum(1 for a in range(len(w)) for b in range(a + 1, len(w))
                                            if w[a][0] > w[b][0]))
    fam = {lam: wjoin(B1[lam], B2[lam]) for lam in B1}
    check(not consistent(fam), 'componentwise join of a(bc|cb) and ba(c|c) is not a shuffle')
    print('negative remarks: pairwise restriction, componentwise join')

    # 3: the lattice theorem
    small = trees_upto(2, 3)
    tuples = [ts for ts in itertools.product(small, repeat=3) if nshuffles(ts) <= 80]
    tuples += [(C2, C2, C2, L1), (L1, C2, L1, L1), (C2, L2, C2), (V, C2, C2)]
    tot = 0
    for ts in tuples:
        tot += analyse(ts)
    print(f'lattice, order = inclusion, greedy join, descent lemma: {len(tuples)} lists '
          f'(k = 3, 4), {tot} shuffles, {DESC[0]} descents')

    if FAIL:
        print(len(FAIL), 'failures')
        sys.exit(1)
    print('all checks passed')


if __name__ == '__main__':
    main()
