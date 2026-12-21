# Long exact check for obs:evid3 (not in check_all.sh; run from the repo root):
#  (a) all unordered pairs of connected posets X, Q outside the class T with
#      |X|, |Q| <= 5, K <= 10;
#  (b) connected 6-element posets outside T against N and K22, K <= 6.
import sys, time
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from shuffle_correlation3 import posets_upto, connected, in_T, omegas, product
from fractions import Fraction
t0 = time.time()
L = posets_upto(6)
print('posets generated %.0fs' % (time.time() - t0), flush=True)
def run(pairs, Kmax, tag):
    cnt, worst = 0, None
    cache = {}
    for X, Q in pairs:
        for P in (X, Q):
            if P not in cache: cache[P] = omegas(list(P), Kmax)
        n, m = len(X), len(Q)
        om = omegas(product(X, Q), Kmax)
        for K in range(2, Kmax + 1):
            lhs = om[K - 1] * K ** (n * m); rhs = cache[X][K - 1] ** m * cache[Q][K - 1] ** n
            cnt += 1
            if lhs <= rhs: print('FAIL', X, Q, K, flush=True)
            r = Fraction(lhs, rhs)
            if worst is None or r < worst[0]: worst = (r, X, Q, K)
    print(tag, len(pairs), 'pairs;', cnt, 'triples; least ratio %.6f' % float(worst[0]), worst[1:], '%.0fs' % (time.time() - t0), flush=True)
out5 = [P for n in (4, 5) for P in L[n] if connected(P) and not in_T(P)]
run([(X, Q) for i, X in enumerate(out5) for Q in out5[:i + 1]], 10, '(a)')
out6 = [P for P in L[6] if connected(P) and not in_T(P)]
c6 = sum(connected(P) for P in L[6])
print('6-element connected posets:', c6, 'outside T:', len(out6), flush=True)
run([(X, Q) for X in out6 for Q in ((0, 0, 1, 3), (0, 0, 3, 3))], 6, '(b)')
