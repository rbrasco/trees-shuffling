# Certified enclosure for c = lim log2 beta(p,p)/4^p (extensiones_I_reticulo.tex, remark after prop:binarios)
# via interval arithmetic in Decimal with directed rounding. Usage: python3 scripts/beta_enclosure.py [S=40]
from decimal import Decimal as D, getcontext, localcontext, ROUND_FLOOR, ROUND_CEILING
import sys
PREC = 70
getcontext().prec = PREC
MARGIN = D(10) ** (-(PREC - 10))      # covers the <=1/2 ulp error of correctly rounded ln/exp
LN2 = D(2).ln()
LN2_lo, LN2_hi = LN2 - MARGIN, LN2 + MARGIN

def g_bounds(d_lo, d_hi):
    """bounds for log2(1+2^{-2d}) with d in [d_lo,d_hi], d>=0 (decreasing in d)."""
    def g(d):
        return (D(1) + (-2 * d * LN2).exp()).ln() / LN2
    lo = g(d_hi) - MARGIN * 10
    hi = g(d_lo) + MARGIN * 10
    return max(lo, D(0)), min(hi, D(1))

S = int(sys.argv[1]) if len(sys.argv) > 1 else 40
lo = {}; hi = {}
for s in range(0, S + 1):
    for p in range(0, s + 1):
        q = s - p
        if p == 0 or q == 0:
            lo[p, q] = hi[p, q] = D(0); continue
        # f(x,y)=log2(4^x+4^y) is increasing in x and y: evaluate at the corners
        def f(x, y, rnd, lower):
            m, n = max(x, y), min(x, y)
            gl, gh = g_bounds(m - n, m - n)
            with localcontext() as c:
                c.rounding = rnd
                return 2 * m + (gl if lower else gh)
        lo[p, q] = f(lo[p-1, q], lo[p, q-1], ROUND_FLOOR, True)
        hi[p, q] = f(hi[p-1, q], hi[p, q-1], ROUND_CEILING, False)

def div(x, k, rnd):
    with localcontext() as c:
        c.rounding = rnd
        return x / (D(2) ** k)

print("p  c_p lower  c_p upper")
for p in range(1, S // 2 + 1):
    print(p, f"{div(lo[p,p], 2*p, ROUND_FLOOR):.15f}", f"{div(hi[p,p], 2*p, ROUND_CEILING):.15f}")
print("s  M_s upper (argmax p)  M_s + 2^-s")
for s in range(2, S + 1):
    best = max(((div(hi[p, s-p], s, ROUND_CEILING), p) for p in range(0, s+1)))
    print(s, f"{best[0]:.15f}", best[1], f"{best[0] + D(2)**(-s):.15f}")
