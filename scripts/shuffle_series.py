"""Shuffle series of a tree (Ahmad, Dolores-Cuenca, Shabbir, "Shuffle series",
J. Algebraic Combin. 61 (2025), arXiv:2311.08717) checked against the order
polynomial sh(S, L_n) = Omega_{V(S)}(n+1) of this project.

The shuffle series of S is SH(S)(x) = sum_{n >= 0} sh(S, L_n) x^n, L_0 = eta.
The vertex poset of a tree is series-parallel: V(S) = point (+) (V(S_1) || ...
|| V(S_m)), with (+) the ordinal sum (root below) and || the disjoint union.
Their calculus: a point has SH = 1/(1-x)^2, disjoint union is the Hadamard
(coefficientwise) product, and ordinal sum is (f, g) -> f * (1 - x) * g.
Series are truncated power series as lists of coefficients.
"""
from functools import lru_cache
from itertools import product
from math import comb
import sys, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_count import order_polynomial, sh_recursive, L, nverts
from shuffle_rank import all_trees

N = 12   # number of coefficients kept


def point():
    return [n + 1 for n in range(N)]               # 1/(1-x)^2

def hadamard(f, g):
    return [a * b for a, b in zip(f, g)]

def cauchy(f, g):
    out = [0] * N
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            if i + j < N:
                out[i + j] += a * b
    return out

def ordinal_sum(f, g):
    one_minus_x = [1, -1] + [0] * (N - 2)
    return cauchy(cauchy(f, one_minus_x), g)

@lru_cache(maxsize=None)
def shuffle_series(S):
    """SH(S) for a tree S in the tuple notation (None = bare edge)."""
    if S is None:
        return tuple([1] * N)                       # eta: sh(eta, L_n) = 1 for every n
    forest = [1] * N
    for child in S:
        if child is not None:
            forest = hadamard(forest, shuffle_series(child))
    return tuple(ordinal_sum(point(), forest))


if __name__ == "__main__":
    print("== chains: SH(L_m) = 1/(1-x)^(m+1)")
    for m in range(0, 5):
        assert list(shuffle_series(L(m))) == [comb(n + m, m) for n in range(N)]
    print("   ok")
    print("== shuffle series = (sh(S, L_n))_n = order polynomial, all trees with <= 7 vertices")
    trees = all_trees(7)
    for S in trees:
        series = shuffle_series(S)
        assert list(series) == [order_polynomial(S, n) for n in range(N)], S
        assert list(series) == [sh_recursive(S, L(n)) for n in range(N)], S
    print(f"   ok ({len(trees)} trees, {N} coefficients each)")
    print("== examples")
    claw = ((None,), (None,))
    print("   SH(claw)      =", list(shuffle_series(claw))[:8], " (sum of squares 1, 5, 14, 30, ...)")
    big_S = ((None, None, None), (None, None, None))
    print("   SH(annex S)   =", list(shuffle_series(big_S))[:8])
