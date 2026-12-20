"""Print and check every number/edge drawn in the hand-written figures fig:diccionario, fig:intercambio, fig:nivelesL2T10, fig:estrella22 and fig:noasoc of latex/extensiones (figs/*.tex)."""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from shuffle_poset_viz import ShufflePoset, EXAMPLE6          # noqa: E402
from shuffle_rank import rank_poly                              # noqa: E402
from shuffle_sperner import L, St                               # noqa: E402
from shuffle_sperner2 import T10, T1                            # noqa: E402
from shuffle_stars import (model_LS, scd_product, successor,    # noqa: E402
                           scd_std, phi)
from shuffle_poset import shuffle_downsets                      # noqa: E402
from shuffle_count import vertices                              # noqa: E402
import nfold_shuffles as nf                                     # noqa: E402


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)
    print("ok  ", msg)


def example6():
    """fig:diccionario / fig:intercambio: S = L_2 (v1 < v2), T = C_2[eta, C_1] (w1 < w2)."""
    P = ShufflePoset(*EXAMPLE6)
    name = {(): 1, (0,): 2}          # S paths -> v index
    tname = {(): 1, (1,): 2}         # T paths -> w index
    cells = {(v, w) for v in vertices(EXAMPLE6[0]) for w in vertices(EXAMPLE6[1])}
    print("== example 6: B_R = complement of the script's down-set A")
    for i in sorted(range(len(P.names)), key=lambda i: P.names[i]):
        B = sorted((name[v], tname[w]) for v, w in cells - P.downsets[i])
        print("   R_%d  height %d  B = %s" % (P.names[i], P.height[i], B))
        print("        tree", P.trees[i])
    covers = sorted((P.names[a], P.names[b]) for a, b in P.covers)
    print("   covers (lower, upper):", covers)
    check(covers == [(1, 2), (2, 3), (2, 4), (3, 5), (4, 5), (5, 6)], "Hasse diagram of example 6")


def l2t10():
    """fig:nivelesL2T10: levels of (L_2, T_10) and the antichain A_{z;12,14}."""
    c = list(rank_poly(L(2), T10))
    print("== (L_2, T_10): F =", c, "sum", sum(c), "max", max(c))
    check(c == [1, 1, 3, 4, 6, 7, 11, 17, 24, 29, 33, 34, 34, 33, 34, 33, 29, 20, 11, 4, 1], "F_{L2,T10}")
    # enumerate ideals B of V(L2)^op x V(T10) as complements of the down-sets A
    S, T = L(2), T10
    cells = {(v, w) for v in vertices(S) for w in vertices(T)}
    Bs = [frozenset(cells - A) for A in shuffle_downsets(S, T)]
    check(len(Bs) == 369 and sorted(len(B) for B in Bs) == sorted(k for k, n in enumerate(c) for _ in range(n)),
          "369 ideals, level sizes = F")
    # z = (s, a): s = root of L_2 (max of V(L2)^op), a = the maximal child of the root of T10
    a = [p for p in vertices(T) if len(p) == 1 and T[p[0]] == ()]
    check(len(a) == 1, "T10 has one maximal child a of the root")
    z = ((), a[0])
    lo = [B for B in Bs if len(B) == 12 and z in B]
    hi = [B for B in Bs if len(B) == 14 and z not in B]
    print("   level 12: %d contain z, %d do not;  level 14: %d contain z, %d do not"
          % (len(lo), c[12] - len(lo), c[14] - len(hi), len(hi)))
    check((len(lo), len(hi)) == (12, 23), "12 + 23 = 35")
    check(not any(x <= y for x in lo for y in hi), "A_{z;12,14} is an antichain")
    check(rank_poly(L(2), T1)[8] == 12 and rank_poly(L(2), T1)[10] == 11, "[q^8], [q^10] of F_{L2,T1}")


def stars22():
    """fig:estrella22: M_{2,2}, its covers, levels and the three chains of the
    order matchings of the proof of teo:L2estrella (same maps as shuffle_stars.proof_L2_star)."""
    a = 2
    E, rank, up = model_LS(2, a)
    covers = sorted((e, f) for e in E for f in up(e))
    lev = {}
    for e in E:
        lev.setdefault(rank(e), []).append(e)
    print("== M_{2,2}:", len(E), "elements; levels", [len(lev[k]) for k in sorted(lev)])
    check([len(lev[k]) for k in sorted(lev)] == list(rank_poly(L(2), St(2))), "levels of M_{2,2} = F_{L2,St2}")
    print("   covers:", len(covers))
    for e, f in covers:
        print("     ", e, "<", f)
    bool_chains = [[()]]
    for _ in range(a):
        bool_chains = scd_product(bool_chains, [[(0,), (1,)]])
    bnext, qnext = successor(bool_chains), successor(scd_std(a))
    qprev = {y: x for x, y in qnext.items()}
    nxt = {}
    kstar = a + 2
    for k in range(2 * a + 2):
        for e in (lev[k] if k < kstar else lev[k + 1]):
            r, x = e[0], e[1:]
            if k >= kstar:
                nxt[(2,) + qprev[x]] = e
            elif k == 0:
                nxt[e] = (1,) + (0,) * a
            else:
                i = k - 1
                if 2 * i < a:
                    nxt[e] = (r,) + (bnext[x] if r == 1 else qnext[x])
                elif a >= 3 or i >= 2:
                    nxt[e] = (2,) + x if r == 1 else (2,) + phi(a, i)[x]
                else:
                    nxt[e] = {(1, 1, 0): (1, 1, 1), (1, 0, 1): (2, 0, 1), (2, 0, 0): (2, 1, 0)}[e]
    starts = [e for e in E if e not in nxt.values()]
    chains = []
    for s in starts:
        ch = [s]
        while ch[-1] in nxt:
            ch.append(nxt[ch[-1]])
        chains.append(ch)
    for ch in chains:
        print("   chain:", " < ".join("%d|%s" % (e[0], "".join(map(str, e[1:]))) for e in ch))
    check(sorted(e for ch in chains for e in ch) == sorted(E), "chains partition M_{2,2}")
    check(all(f in up(e) for ch in chains for e, f in zip(ch, ch[1:])), "chains are saturated")
    check(len(chains) == len(lev[kstar]) == 3 and all(any(rank(e) == kstar for e in ch) for ch in chains),
          "3 chains, each meeting level a+2 = 4")


def noasoc():
    """fig:noasoc: the 8 triple shuffles of (L_1, L_1, C_2) and the two bracketings."""
    S, T, U = nf.label((None,), 0), nf.label((None,), 1), nf.label((None, None), 2)
    allR = nf.kfold_shuffles((S, T, U))
    left, right = nf.iterated("left", S, T, U), nf.iterated("right", S, T, U)
    check((len(allR), len(left), len(right)) == (8, 6, 8), "8 triple shuffles; 6 and 8 by bracketing")
    nm = {0: "a", 1: "b", 2: "c"}

    def show(t):
        if t is None:
            return "|"
        return nm[t[0][0]] + "(" + ",".join(show(k) for k in t[1]) + ")"
    for R in sorted(allR, key=show):
        print("   %-24s (S,T)-consistent %-5s in (ST)U %-5s in S(TU) %s"
              % (show(R), nf.pairwise_consistent(R, 0, 1), R in left, R in right))
    check(all((R in left) == nf.pairwise_consistent(R, 0, 1) for R in allR), "left bracketing = (S,T)-consistent")


if __name__ == "__main__":
    example6()
    l2t10()
    stars22()
    noasoc()
