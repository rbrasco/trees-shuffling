"""Closed forms for families and asymptotics for complete binary trees.

What is checked, and against what:
  * tree against star:  sh(S, St_m) = sum_{A in J(V(S))} |up(A)|^m,
    where up(A) is the set of down-sets containing A
    -- closed form vs the memoised recursion sh_recursive;
  * two stars:          sh(St_a, St_b) = (1 + 2^b)^a + (1 + 2^a)^b
    -- closed form vs sh_recursive;
  * sh(S, L_n) is a polynomial in n of degree |V(S)| with leading
    coefficient 1 / S!, S! the hook product (Hoffbeck-Moerdijk Prop. 3.5)
    -- finite differences of order_polynomial vs the hook product;
  * complete binary trees B_p (p vertices on every branch, 2^p - 1 vertices):
    beta(p,q) = beta(p-1,q)^2 + beta(p,q-1)^2, beta(0,q) = beta(p,0) = 1,
    is the recursion of Hoffbeck-Moerdijk specialised to (B_p, B_q).  It is
    checked against two independent computations for p, q <= 3:
    sh_recursive(B_p, B_q) (general recursion on the trees themselves) and
    sh_downsets(B_p, B_q) (direct count of down-sets of V(S) x V(T)^op).
    Then log2 beta(p,p) / 4^p is tabulated (it converges, so
    sh = 2^{Theta(|V(S)||V(T)|)}), and 2^(w^2) <= beta(p,p) <= 2^(|V|^2)
    is verified numerically for p <= 12.
"""
from fractions import Fraction
from functools import lru_cache
from math import prod, factorial, log2
import sys, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_count import (sh_recursive, sh_downsets, downsets_of_tree_poset, order_polynomial,
                           vertices, nverts, random_tree)

star = lambda m: tuple((None,) for _ in range(m))
L = lambda n: None if n == 0 else (L(n - 1),)
B = lambda p: None if p == 0 else (B(p - 1), B(p - 1))     # complete binary, p vertices per branch

def up_count(J, A):
    return sum(1 for B in J if A <= B)

def sh_star_formula(S, m):
    J = downsets_of_tree_poset(S)
    return sum(up_count(J, A) ** m for A in J)

def hook_product(S):
    V = vertices(S)
    return prod(sum(1 for q in V if q[:len(p)] == p) for p in V)

def leading_coefficient(S):
    """Leading coefficient of n -> sh(S, L_n) via finite differences."""
    d = nverts(S)
    vals = [Fraction(order_polynomial(S, n)) for n in range(d + 2)]
    for _ in range(d):
        vals = [b - a for a, b in zip(vals, vals[1:])]
    assert vals[0] == vals[1], "not a polynomial of degree d"
    return vals[0] / factorial(d)

@lru_cache(maxsize=None)
def beta(p, q):
    if p == 0 or q == 0:
        return 1
    return beta(p - 1, q) ** 2 + beta(p, q - 1) ** 2

def log2_big(n):
    k = n.bit_length() - 1
    return k + log2(n >> max(0, k - 52)) - min(k, 52)

if __name__ == "__main__":
    import random
    rng = random.Random(11)

    print("== tree against star: sum_A |up(A)|^m")
    for _ in range(60):
        S = random_tree(rng.randrange(1, 7), rng, True)
        for m in range(0, 5):
            assert sh_recursive(S, star(m) if m else ()) == sh_star_formula(S, m), (S, m)
    print("   ok")

    print("== two stars")
    assert all(sh_recursive(star(a), star(b)) == (1 + 2 ** b) ** a + (1 + 2 ** a) ** b
               for a in range(1, 7) for b in range(1, 7))
    print("   ok")

    print("== sh(S, L_n): polynomial of degree |V(S)| with leading coefficient 1/S!")
    for _ in range(40):
        S = random_tree(rng.randrange(1, 7), rng, True)
        assert leading_coefficient(S) == Fraction(1, hook_product(S)), S
    print("   ok")
    S = ((None,), (None,))          # claw: sum of squares 1^2 + ... + (n+1)^2
    assert all(order_polynomial(S, n) == sum(i * i for i in range(1, n + 2)) for n in range(8))
    print("   claw check: sh(claw, L_n) = sum_{i<=n+1} i^2  ok")

    print("== complete binary trees B_p (p vertices per branch, 2^p - 1 vertices)")
    for p in range(0, 4):
        for q in range(0, 4):
            S, T = B(p), B(q)
            if S is None or T is None:
                assert beta(p, q) == 1
                continue
            assert beta(p, q) == sh_recursive(S, T) == sh_downsets(S, T), (p, q)
    print("   beta(p,q) = sh_recursive(B_p,B_q) = sh_downsets(B_p,B_q) for p, q <= 3  ok")
    print("   p   log2 beta(p,p)      log2 beta / 4^p    log2 beta / (|V|^2)")
    for p in range(1, 13):
        lb = log2_big(beta(p, p))
        nv = 2 ** p - 1
        print(f"   {p:2d}   {lb:14.3f}      {lb / 4 ** p:.6f}         {lb / nv ** 2:.6f}")
    print("   (upper bound 2^(|V|^2) and lower bound 2^(w^2) with w = 2^(p-1) give")
    print("    1/4 <= log2 beta(p,p) / |V|^2 <= 1 for every p)")
    for p in range(1, 13):
        lb = log2_big(beta(p, p))
        assert (2 ** (p - 1)) ** 2 <= lb + 1e-9 and lb <= (2 ** p - 1) ** 2 + 1e-9
    print("   ok")
