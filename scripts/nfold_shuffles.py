"""k-fold shuffles of trees and the non-associativity of the tensor product.

A k-fold shuffle of S_1..S_k is a tree whose edges are k-tuples of edges and
whose vertices are a vertex of one S_i together with edges of the others;
root = tuple of roots, leaves = all tuples of leaves. For k = 2 these are the
shuffles of the thesis.

Trees here are *labelled*: a vertex is (label, children) and a bare edge is
None. Input trees get labels (i, path); the output shuffles keep those
labels, so a shuffle of a shuffle can be compared with a genuine 3-fold one.
"""
from functools import lru_cache
from itertools import product
from math import prod, comb, factorial
import sys, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_count import sh_recursive, random_tree


def label(t, i, path=()):
    """Turn a nested-tuple tree into a labelled one with labels (i, path)."""
    if t is None:
        return None
    return ((i, path), tuple(label(c, i, path + (j,)) for j, c in enumerate(t)))

def canonical(tree):
    """Positional comparison: inputs keep their order and leaves stay, since
    shuffle edges are labelled by tuples of edges."""
    return tree

# ---------------------------------------------------------- enumeration ---

def kfold_shuffles(trees):
    """All k-fold shuffles, as canonical labelled trees."""
    trees = tuple(t for t in trees if t is not None)
    if not trees:
        return {None}
    result = set()
    for i, t in enumerate(trees):
        lab, kids = t
        branch_sets = [kfold_shuffles(trees[:i] + (c,) + trees[i + 1:]) for c in kids]
        for combo in product(*branch_sets):
            result.add(canonical((lab, tuple(combo))))
    return result

def kfold_count(trees):
    """The recursion sh(S_1..S_k) = sum_i prod_j sh(.., S_i^{(j)}, ..)."""
    @lru_cache(maxsize=None)
    def f(ts):
        ts = tuple(t for t in ts if t is not None)
        if not ts:
            return 1
        return sum(prod(f(ts[:i] + (c,) + ts[i + 1:]) for c in ts[i][1]) for i in range(len(ts)))
    return f(tuple(trees))

def iterated(order, S, T, U):
    """Maximal trees of (S (x) T) (x) U  if order == 'left', of S (x) (T (x) U)
    if order == 'right', as sets of canonical 3-labelled trees."""
    if order == "left":
        return {R2 for R in kfold_shuffles((S, T)) for R2 in kfold_shuffles((R, U))}
    return {R2 for R in kfold_shuffles((T, U)) for R2 in kfold_shuffles((S, R))}

# ---------------------------------------------- pairwise consistency test ---

def branches(tree, prefix=()):
    """Sequences of labels along root-to-leaf paths."""
    if tree is None:
        return [prefix]
    lab, kids = tree
    kids = [k for k in kids]
    if not kids:
        return [prefix + (lab,)]
    return [b for k in kids for b in branches(k, prefix + (lab,))]

def pairwise_consistent(R, i, j):
    """True if, for every vertex v of S_i and w of S_j that occur together on
    some branch of R, v and w are always crossed in the same order."""
    seen = {}
    for b in branches(R):
        pos = {lab: k for k, lab in enumerate(b)}
        vs = [l for l in b if l[0] == i]
        ws = [l for l in b if l[0] == j]
        for v in vs:
            for w in ws:
                first = pos[v] < pos[w]
                if seen.setdefault((v, w), first) != first:
                    return False
    return True

# ------------------------------------------------------------------ main ---

if __name__ == "__main__":
    import random
    rng = random.Random(3)
    L = lambda n: None if n == 0 else (L(n - 1),)

    print("== k = 2 agrees with the thesis recursion")
    for _ in range(100):
        S, T = random_tree(rng.randrange(1, 6), rng, True), random_tree(rng.randrange(1, 6), rng, True)
        a = sh_recursive(S, T)
        assert a == kfold_count((label(S, 0), label(T, 1)))
        if a <= 300:
            assert a == len(kfold_shuffles((label(S, 0), label(T, 1))))
    print("   ok")

    print("== linear trees: multinomial coefficients")
    for ns in [(1, 1, 1), (2, 1, 1), (2, 2, 1), (3, 2, 2), (1, 1, 1, 1), (2, 1, 1, 1)]:
        ts = tuple(label(L(n), i) for i, n in enumerate(ns))
        multinomial = factorial(sum(ns)) // prod(factorial(n) for n in ns)
        assert kfold_count(ts) == len(kfold_shuffles(ts)) == multinomial
    print("   ok")

    print("== smallest non-associative example: S = T = L_1, U = C_2")
    S, T, U = label(L(1), 0), label(L(1), 1), label((None, None), 2)
    full = kfold_shuffles((S, T, U))
    left, right = iterated("left", S, T, U), iterated("right", S, T, U)
    print(f"   3-fold shuffles: {len(full)}   (S*T)*U: {len(left)}   S*(T*U): {len(right)}")
    assert left <= full and right <= full
    missing = full - left
    for R in sorted(missing, key=repr):
        print("   not in (S*T)*U:", R)

    print("== (S*T)*U = the 3-fold shuffles that are pairwise consistent on (S,T)")
    bad = 0
    for _ in range(60):
        S, T, U = (label(random_tree(rng.randrange(1, 4), rng), i) for i in range(3))
        full = kfold_shuffles((S, T, U))
        if len(full) > 2000:
            continue
        left = iterated("left", S, T, U)
        right = iterated("right", S, T, U)
        assert left == {R for R in full if pairwise_consistent(R, 0, 1)}
        assert right == {R for R in full if pairwise_consistent(R, 1, 2)}
        assert len(full) == kfold_count((S, T, U))
        bad += (left != full) + (right != full)
    print(f"   ok; {bad} of the iterated products were strictly smaller than the 3-fold set")

    print("== table: 3-fold count vs iterated products")
    C = lambda m: tuple([None] * m)
    star = lambda m: tuple((None,) for _ in range(m))
    cases = {"L1,L1,C2": (L(1), L(1), C(2)), "L2,L1,C2": (L(2), L(1), C(2)),
             "L1,L1,star2": (L(1), L(1), star(2)), "C2,C2,C2": (C(2), C(2), C(2)),
             "L2,C2,C2": (L(2), C(2), C(2)), "star2,L1,C2": (star(2), L(1), C(2)),
             "L1,C2,L1": (L(1), C(2), L(1))}
    for name, ts in cases.items():
        S, T, U = (label(t, i) for i, t in enumerate(ts))
        full = kfold_shuffles((S, T, U))
        print(f"   {name:14s} full = {len(full):4d}   (S*T)*U = {len(iterated('left', S, T, U)):4d}"
              f"   S*(T*U) = {len(iterated('right', S, T, U)):4d}")
