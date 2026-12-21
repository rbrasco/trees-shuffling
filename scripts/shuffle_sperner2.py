"""The Sperner question for the shuffle lattice, part 2 (sec:sperner2 in latex/extensiones/extensiones_IV_sperner.tex).

Stdlib only; reuses scripts/shuffle_sperner.py (trees, q-recursion, lattices,
widths) and writes, compiles (cc -O2) and runs a C program (C_SOURCE below) that
enumerates J(V(S)^op x V(T)) level by level and computes
  * order-matchings between consecutive levels (Hopcroft-Karp) towards the first
    largest level: if they all exist the lattice is Sperner (Stanley, Topics in
    Algebraic Combinatorics, Prop. 4.4);
  * the largest antichain inside two consecutive levels (Koenig);
  * the largest splitting antichain A_{z;k,l} (lema:separa);
  * the exact width (Dilworth, min-flow) when the matchings fail;
  * optionally, the largest antichain {|I| = k, I not in K} u {|I| = l, I in K}
    over all ideals K (lema:separaideal).

Default run (< 60 s, exit code 1 on any failure):
  1. C program = shuffle_sperner.py (levels and width) on all unordered pairs with
     n_S + n_T <= 8 (exact width forced), and all 2628 unordered pairs with
     n_S + n_T <= 11 are Sperner;
  2. n_S + n_T = 12: the 19 pairs with more than 3*10^6 ideals are identified, all
     unimodal; the three smallest are run (order-matchings exist);
  3. S = L_2: no non-Sperner T with n_T <= 9; 2, 15, 54 with n_T = 10, 11, 12;
     none of them is a spider or has <= 2 leaves or height <= 4; the separation
     by an ideal explains 1, 7, 21 of them;
  4. the stem family (L_2, C_1^m[T10]): q-formula, largest level 34 exactly for
     m <= 13 (bounds of prop:tallosL2), splitting antichain 35 for m <= 13, Sperner
     for 14 <= m <= 22 (exact width = largest level);
  5. the root-leaf families (L_2, C_{j+1}[L_1,...,L_1,X]);
  6. the antichains of lean/ShuffleSperner2.lean (35 and 71 elements), checked
     element by element, and the level bounds 34, 70.
Flags (heavier):
  --big12     the 19 pairs with n_S + n_T = 12 and more than 3*10^6 ideals (about 7 min,
              2 GB of memory): all have order-matchings, so they are Sperner;
  --sweep12   every unordered pair with n_S + n_T = 12 (about 4 min with 4 processes,
              plus --big12 for the 19 large ones): non-Sperner exactly (L_2,T10), (L_2,T10b);
  --l2n13     S = L_2, n_T = 13: 158 non-Sperner trees;
  --sweep13 N every unordered pair with n_S + n_T = 13 and at most N ideals (N = 3e7:
              about 35 min with 7 processes; up to 3e8: about 2 hours more, 2 GB per
              process; pairs with more than 3e7 ideals use the streaming mode, at most
              3 processes): non-Sperner exactly (C, Tstar) and 15 pairs (L_2, T);
  --stars     pairs (St_a, L_n), (St_a, St_b) with n_S n_T <= 64 and at most 3*10^7 ideals;
  --lean      print the Lean lists of the certificates.
"""
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from shuffle_sperner import (trees, size, parents, F, L, St, lattice, levels, width_flow,
                             split_antichain, verify_antichain, padd, pmul)

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


C_SOURCE = r'''/* Sperner data for the shuffle lattice J(V(S)^op x V(T)) (scripts/shuffle_sperner2.py).
   Input, one pair per line:  nS pS[1..nS-1] nT pT[1..nT-1] mode
   (parents in preorder, the root is vertex 0; nS * nT <= 64).  Output, one line per pair:
     N M peak unimodal matchok best2 bestsep z k l width
   N = number of ideals, M = largest level (first at rank peak); matchok = 1 if
   there are order-matchings from every level to the next up to rank peak and from
   every level to the previous one above it (then the lattice is rank-unimodal and
   Sperner, Stanley, Topics in Algebraic Combinatorics, Prop. 4.4); best2 = largest
   antichain inside two consecutive levels (Koenig: c_k + c_{k+1} - nu_k, nu_k the
   maximum matching); bestsep = largest splitting antichain A_{z;k,l} of lema:separa,
   with its z (index v*nT+u), k, l.
   mode >= 0: width = exact width (Dilworth, min-flow on the Hasse diagram) if
              matchok = 0 and N <= mode, else -1;
   mode <  -3: width computed always if N <= -mode (cross-checks);
   mode = -2: streaming version for huge lattices (two passes, two levels in
              memory), width = -1;
   mode = -3: width := largest antichain {|I|=k, I not in K} u {|I|=l, I in K}
              over all ideals K of P and k < l (separation by an ideal).
   If nS * nT > 64 the line is all -1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
typedef unsigned int u32;

static int n;                 /* |P| */
static u64 req[64], upc[64];  /* lower / upper covers in P */

static void rsort(u64 *a, long m, u64 *tmp) {
  int passes = (n + 7) / 8;
  for (int p = 0; p < passes; p++) {
    long c[257]; memset(c, 0, sizeof c);
    int sh = 8 * p;
    for (long i = 0; i < m; i++) c[((a[i] >> sh) & 255) + 1]++;
    for (int i = 0; i < 256; i++) c[i + 1] += c[i];
    for (long i = 0; i < m; i++) tmp[c[(a[i] >> sh) & 255]++] = a[i];
    memcpy(a, tmp, m * sizeof(u64));
  }
}

static long find(const u64 *a, long m, u64 x) {
  long lo = 0, hi = m - 1;
  while (lo <= hi) { long mid = (lo + hi) >> 1; if (a[mid] < x) lo = mid + 1; else if (a[mid] > x) hi = mid - 1; else return mid; }
  return -1;
}

/* generate the next level: each y from x = y minus its maximal element of largest index */
static long nextlevel(const u64 *L, long m, u64 *out) {
  long r = 0;
  for (long i = 0; i < m; i++) {
    u64 x = L[i];
    for (int b = 0; b < n; b++) {
      if ((x >> b) & 1) continue;
      if (req[b] & ~x) continue;
      u64 y = x | (1ULL << b);
      u64 hi = (b == 63) ? 0 : (y & ~((2ULL << b) - 1));
      int ok = 1;
      while (hi) { int e = __builtin_ctzll(hi); hi &= hi - 1; if (!(upc[e] & y)) { ok = 0; break; } }
      if (ok) out[r++] = y;
    }
  }
  return r;
}

static long countnext(const u64 *L, long m) {
  long r = 0;
  for (long i = 0; i < m; i++) {
    u64 x = L[i];
    for (int b = 0; b < n; b++) {
      if ((x >> b) & 1) continue;
      if (req[b] & ~x) continue;
      u64 y = x | (1ULL << b);
      u64 hi = (b == 63) ? 0 : (y & ~((2ULL << b) - 1));
      int ok = 1;
      while (hi) { int e = __builtin_ctzll(hi); hi &= hi - 1; if (!(upc[e] & y)) { ok = 0; break; } }
      r += ok;
    }
  }
  return r;
}

/* Hopcroft-Karp on CSR (left 0..nl-1, right 0..nr-1); returns matching size */
typedef int I32;
static long hk(long nl, long nr, const u32 *off, const u32 *adj) {
  I32 *ml = malloc(nl * sizeof(I32)), *mr = malloc(nr * sizeof(I32));
  I32 *dist = malloc(nl * sizeof(I32)), *q = malloc(nl * sizeof(I32));
  u32 *it = malloc(nl * sizeof(u32)); I32 *st = malloc(nl * sizeof(I32));
  for (long i = 0; i < nl; i++) ml[i] = -1;
  for (long j = 0; j < nr; j++) mr[j] = -1;
  long res = 0;
  for (long i = 0; i < nl; i++)
    for (u32 a = off[i]; a < off[i + 1]; a++) if (mr[adj[a]] < 0) { mr[adj[a]] = i; ml[i] = adj[a]; res++; break; }
  const I32 INF = 0x7fffffff;
  for (;;) {
    long qh = 0, qt = 0; int found = 0;
    for (long i = 0; i < nl; i++) { if (ml[i] < 0) { dist[i] = 0; q[qt++] = i; } else dist[i] = INF; }
    while (qh < qt) {
      long i = q[qh++];
      for (u32 a = off[i]; a < off[i + 1]; a++) {
        I32 k = mr[adj[a]];
        if (k < 0) found = 1;
        else if (dist[k] == INF) { dist[k] = dist[i] + 1; q[qt++] = k; }
      }
    }
    if (!found) break;
    for (long i = 0; i < nl; i++) it[i] = off[i];
    for (long root = 0; root < nl; root++) {
      if (ml[root] >= 0) continue;
      long sp = 0; st[sp++] = root;
      while (sp) {
        I32 i = st[sp - 1]; int adv = 0;
        while (it[i] < off[i + 1]) {
          u32 j = adj[it[i]];
          I32 k = mr[j];
          if (k < 0) {
            for (long s = sp - 1; s >= 0; s--) { I32 u = st[s]; u32 jj = adj[it[u]]; ml[u] = jj; mr[jj] = u; }
            res++; sp = 0; adv = 1; break;
          }
          if (dist[k] != INF && dist[k] == dist[i] + 1) { st[sp++] = k; adv = 1; break; }
          it[i]++;
        }
        if (!adv) { dist[i] = INF; sp--; if (sp) it[st[sp - 1]]++; }
      }
    }
  }
  free(ml); free(mr); free(dist); free(q); free(it); free(st);
  return res;
}

/* match level a (left if upw, else right) with level b = next level */
static long matchlevels(const u64 *A, long na, const u64 *B, long nb, int upw) {
  const u64 *Lf = upw ? A : B; long nlft = upw ? na : nb;
  const u64 *Rt = upw ? B : A; long nrt = upw ? nb : na;
  u32 *off = malloc((nlft + 1) * sizeof(u32));
  long E = 0;
  for (long i = 0; i < nlft; i++) {
    u64 x = Lf[i];
    if (upw) { for (int b = 0; b < n; b++) if (!((x >> b) & 1) && !(req[b] & ~x)) E++; }
    else { u64 y = x; while (y) { int e = __builtin_ctzll(y); y &= y - 1; if (!(upc[e] & x)) E++; } }
  }
  u32 *adj = malloc((E ? E : 1) * sizeof(u32)); E = 0;
  for (long i = 0; i < nlft; i++) {
    off[i] = E; u64 x = Lf[i];
    if (upw) { for (int b = 0; b < n; b++) if (!((x >> b) & 1) && !(req[b] & ~x)) adj[E++] = (u32)find(Rt, nrt, x | (1ULL << b)); }
    else { u64 y = x; while (y) { int e = __builtin_ctzll(y); y &= y - 1; if (!(upc[e] & x)) adj[E++] = (u32)find(Rt, nrt, x & ~(1ULL << e)); } }
  }
  off[nlft] = E;
  long nu = hk(nlft, nrt, off, adj);
  free(adj); free(off);
  return nu;
}

/* streaming version for huge lattices: two generation passes, two levels in memory */
static u64 *genlevel(const u64 *L, long m, long *cnt) {
  long c = countnext(L, m);
  u64 *out = malloc((c ? c : 1) * sizeof(u64));
  *cnt = nextlevel(L, m, out);
  u64 *tmp = malloc((c ? c : 1) * sizeof(u64)); rsort(out, *cnt, tmp); free(tmp);
  return out;
}
/* exact width by min-flow on the Hasse diagram (all levels given) */
typedef struct { long *head, *nxt; u32 *to; int *cap; long na; } G;
static void arc(G *g, long u, long v, int c, int rc) {
  g->to[g->na] = v; g->cap[g->na] = c; g->nxt[g->na] = g->head[u]; g->head[u] = g->na++;
  g->to[g->na] = u; g->cap[g->na] = rc; g->nxt[g->na] = g->head[v]; g->head[v] = g->na++;
}
static long widthflow(int nl, u64 **lev, long *cnt) {
  long N = 0, *base = malloc((nl + 1) * sizeof(long));
  for (int k = 0; k < nl; k++) { base[k] = N; N += cnt[k]; }
  long E = 0;
  for (int k = 0; k + 1 < nl; k++)
    for (long i = 0; i < cnt[k]; i++) { u64 x = lev[k][i]; for (int b = 0; b < n; b++) if (!((x >> b) & 1) && !(req[b] & ~x)) E++; }
  long V = 2 * N + 2, A = 2 * (3 * N + E);
  G g; g.head = malloc(V * sizeof(long)); g.nxt = malloc(A * sizeof(long)); g.to = malloc(A * sizeof(u32)); g.cap = malloc(A * sizeof(int)); g.na = 0;
  for (long v = 0; v < V; v++) g.head[v] = -1;
  const int INF = 1 << 30; long s = 0, t = 1;
  for (int k = 0; k < nl; k++)
    for (long i = 0; i < cnt[k]; i++) {
      long x = base[k] + i, xi = 2 + 2 * x, xo = 3 + 2 * x;
      arc(&g, t, xo, 1, INF); arc(&g, xi, s, 1, INF); arc(&g, xi, xo, INF, 0);
      if (k + 1 < nl) {
        u64 X = lev[k][i];
        for (int b = 0; b < n; b++) if (!((X >> b) & 1) && !(req[b] & ~X)) {
          long j = find(lev[k + 1], cnt[k + 1], X | (1ULL << b));
          arc(&g, xo, 2 + 2 * (base[k + 1] + j), INF, 0);
        }
      }
    }
  long *lv = malloc(V * sizeof(long)), *q = malloc(V * sizeof(long)), *ptr = malloc(V * sizeof(long));
  long *stk = malloc(V * sizeof(long)), *arcs = malloc(V * sizeof(long));
  long flow = 0;
  for (;;) {
    for (long v = 0; v < V; v++) lv[v] = -1;
    long qh = 0, qt = 0; lv[t] = 0; q[qt++] = t;
    while (qh < qt) { long u = q[qh++]; for (long a = g.head[u]; a >= 0; a = g.nxt[a]) if (g.cap[a] > 0 && lv[g.to[a]] < 0) { lv[g.to[a]] = lv[u] + 1; q[qt++] = g.to[a]; } }
    if (lv[s] < 0) break;
    for (long v = 0; v < V; v++) ptr[v] = g.head[v];
    for (;;) {
      long sp = 0, na = 0; stk[sp++] = t;
      while (sp) {
        long u = stk[sp - 1]; if (u == s) break;
        int moved = 0;
        while (ptr[u] >= 0) { long a = ptr[u]; if (g.cap[a] > 0 && lv[g.to[a]] == lv[u] + 1) { stk[sp++] = g.to[a]; arcs[na++] = a; moved = 1; break; } ptr[u] = g.nxt[a]; }
        if (!moved) { sp--; lv[u] = -1; if (na) na--; if (sp) ptr[stk[sp - 1]] = g.nxt[ptr[stk[sp - 1]]]; }
      }
      if (!sp) break;
      int f = INF; for (long i = 0; i < na; i++) if (g.cap[arcs[i]] < f) f = g.cap[arcs[i]];
      for (long i = 0; i < na; i++) { g.cap[arcs[i]] -= f; g.cap[arcs[i] ^ 1] += f; }
      flow += f;
    }
  }
  free(g.head); free(g.nxt); free(g.to); free(g.cap); free(lv); free(q); free(ptr); free(stk); free(arcs); free(base);
  return N - flow;
}

int main(void) {
  int nS, nT; int pS[64], pT[64]; long wlimit;
  while (scanf("%d", &nS) == 1) {
    pS[0] = -1; for (int i = 1; i < nS; i++) scanf("%d", &pS[i]);
    scanf("%d", &nT); pT[0] = -1; for (int i = 1; i < nT; i++) scanf("%d", &pT[i]);
    scanf("%ld", &wlimit);
    n = nS * nT;
    if (n > 64) { printf("-1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1\n"); fflush(stdout); continue; }
    for (int v = 0; v < nS; v++) for (int u = 0; u < nT; u++) {
      u64 r = 0, w = 0;
      for (int c = 0; c < nS; c++) if (pS[c] == v) r |= 1ULL << (c * nT + u);
      if (u) r |= 1ULL << (v * nT + pT[u]);
      if (v) w |= 1ULL << (pS[v] * nT + u);
      for (int c = 0; c < nT; c++) if (pT[c] == u) w |= 1ULL << (v * nT + c);
      req[v * nT + u] = r; upc[v * nT + u] = w;
    }
    int nl = n + 1;
    if (wlimit == -2) {
      long cnt[65]; static long cin2[64][65]; memset(cin2, 0, sizeof cin2);
      u64 *cur = malloc(sizeof(u64)); cur[0] = 0; cnt[0] = 1;
      for (int k = 0; k + 1 < nl; k++) {
        for (long i = 0; i < cnt[k]; i++) { u64 x = cur[i]; while (x) { int e = __builtin_ctzll(x); x &= x - 1; cin2[e][k]++; } }
        u64 *nx = genlevel(cur, cnt[k], &cnt[k + 1]); free(cur); cur = nx;
      }
      for (long i = 0; i < cnt[nl - 1]; i++) { u64 x = cur[i]; while (x) { int e = __builtin_ctzll(x); x &= x - 1; cin2[e][nl - 1]++; } }
      free(cur);
      long N = 0, M = 0; int peak = 0;
      for (int k = 0; k < nl; k++) { N += cnt[k]; if (cnt[k] > M) { M = cnt[k]; peak = k; } }
      int uni = 1;
      for (int k = 0; k < peak; k++) if (cnt[k] > cnt[k + 1]) uni = 0;
      for (int k = peak; k + 1 < nl; k++) if (cnt[k] < cnt[k + 1]) uni = 0;
      long bestsep = 0; int bz = -1, bk = -1, bl = -1;
      for (int z = 0; z < n; z++) for (int k = 0; k < nl; k++) for (int l = k + 1; l < nl; l++) {
        long a = cin2[z][k] + cnt[l] - cin2[z][l];
        if (a > bestsep) { bestsep = a; bz = z; bk = k; bl = l; }
      }
      int matchok = 1; long best2 = M;
      cur = malloc(sizeof(u64)); cur[0] = 0;
      for (int k = 0; k + 1 < nl; k++) {
        long c1; u64 *nx = genlevel(cur, cnt[k], &c1);
        long nu = matchlevels(cur, cnt[k], nx, c1, k < peak);
        if (nu < (k < peak ? cnt[k] : c1)) matchok = 0;
        long a2 = cnt[k] + c1 - nu; if (a2 > best2) best2 = a2;
        free(cur); cur = nx;
        fprintf(stderr, "level %d/%d done\n", k, nl - 1);
      }
      free(cur);
      printf("%ld %ld %d %d %d %ld %ld %d %d %d %ld\n", N, M, peak, uni, matchok, best2, bestsep, bz, bk, bl, -1L);
      fflush(stdout);
      continue;
    }
    /* pass 1: level sizes and splitting counts, streaming */
    long cnt[65]; static long cin[64][65];
    memset(cin, 0, sizeof cin);
    u64 **lev = calloc(nl, sizeof(u64 *));
    lev[0] = malloc(sizeof(u64)); lev[0][0] = 0; cnt[0] = 1;
    long maxc = 1;
    for (int k = 0; k + 1 < nl; k++) {
      long m = countnext(lev[k], cnt[k]);
      lev[k + 1] = malloc((m ? m : 1) * sizeof(u64));
      cnt[k + 1] = nextlevel(lev[k], cnt[k], lev[k + 1]);
      u64 *tmp = malloc((m ? m : 1) * sizeof(u64)); rsort(lev[k + 1], cnt[k + 1], tmp); free(tmp);
      if (cnt[k + 1] > maxc) maxc = cnt[k + 1];
    }
    long N = 0, M = 0; int peak = 0;
    for (int k = 0; k < nl; k++) { N += cnt[k]; if (cnt[k] > M) { M = cnt[k]; peak = k; } }
    int uni = 1;
    for (int k = 0; k < peak; k++) if (cnt[k] > cnt[k + 1]) uni = 0;
    for (int k = peak; k + 1 < nl; k++) if (cnt[k] < cnt[k + 1]) uni = 0;
    for (int k = 0; k < nl; k++)
      for (long i = 0; i < cnt[k]; i++) { u64 x = lev[k][i]; while (x) { int e = __builtin_ctzll(x); x &= x - 1; cin[e][k]++; } }
    long bestsep = 0; int bz = -1, bk = -1, bl = -1;
    for (int z = 0; z < n; z++) for (int k = 0; k < nl; k++) for (int l = k + 1; l < nl; l++) {
      long a = cin[z][k] + cnt[l] - cin[z][l];
      if (a > bestsep) { bestsep = a; bz = z; bk = k; bl = l; }
    }
    /* matchings between consecutive levels */
    int matchok = 1; long best2 = M;
    for (int k = 0; k + 1 < nl; k++) {
      long nu = matchlevels(lev[k], cnt[k], lev[k + 1], cnt[k + 1], k < peak);
      if (nu < (k < peak ? cnt[k] : cnt[k + 1])) matchok = 0;
      long a2 = cnt[k] + cnt[k + 1] - nu;
      if (a2 > best2) best2 = a2;
    }
    long width = -1;
    if (wlimit == -3) {
      /* generalized separation: best over ideals K of max_{k<l} (#{|I|=k, I not in K} + #{|I|=l, I in K}) */
      long bestg = 0; u64 bK = 0; int gk = -1, gl = -1;
      long fk[65];
      for (int a = 0; a < nl; a++) for (long ia = 0; ia < cnt[a]; ia++) {
        u64 K = lev[a][ia];
        for (int j = 0; j < nl; j++) fk[j] = 0;
        for (int j = 0; j <= a; j++) for (long i = 0; i < cnt[j]; i++) if (!(lev[j][i] & ~K)) fk[j]++;
        long sufv = -1; int sufl = -1;
        for (int k = nl - 2; k >= 0; k--) {
          if (fk[k + 1] > sufv) { sufv = fk[k + 1]; sufl = k + 1; }
          long v = cnt[k] - fk[k] + sufv;
          if (v > bestg) { bestg = v; bK = K; gk = k; gl = sufl; }
        }
      }
      width = bestg;
      fprintf(stderr, "K=%llx k=%d l=%d\n", bK, gk, gl);
    }
    if ((!matchok || wlimit < -3) && N <= labs(wlimit)) width = widthflow(nl, lev, cnt);
    for (int k = 0; k < nl; k++) free(lev[k]);
    free(lev);
    printf("%ld %ld %d %d %d %ld %ld %d %d %d %ld\n", N, M, peak, uni, matchok, best2, bestsep, bz, bk, bl, width);
    fflush(stdout);
  }
  return 0;
}
'''

EXE = None
NPROC = max(1, min(8, os.cpu_count() or 1))


def compile_c(d):
    global EXE
    src, exe = os.path.join(d, "sp.c"), os.path.join(d, "sp")
    with open(src, "w") as f:
        f.write(C_SOURCE)
    subprocess.run(["cc", "-O2", "-o", exe, src], check=True)
    EXE = exe


def enc(S, T, mode):
    pS, pT = parents(S), parents(T)
    return "%d %s %d %s %d" % (len(pS), " ".join(map(str, pS[1:])), len(pT), " ".join(map(str, pT[1:])), mode)


def run(pairs, mode=2 * 10**6):
    """Run the C program on a list of pairs (one process)."""
    if not pairs:
        return []
    inp = "\n".join(enc(S, T, mode) for S, T in pairs) + "\n"
    res = subprocess.run([EXE], input=inp, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    out = [tuple(map(int, l.split())) for l in res.stdout.splitlines() if l.strip()]
    if res.returncode != 0 or len(out) != len(pairs):
        FAIL.append("C program failed")
        return [(-1,) * 11] * len(pairs)
    return out


def prun(pairs, mode=2 * 10**6, nproc=NPROC):
    """The same, split among nproc processes (by interleaving, so sizes balance)."""
    chunks = [pairs[i::nproc] for i in range(nproc)]
    with ThreadPoolExecutor(nproc) as ex:
        outs = list(ex.map(lambda ch: run(ch, mode), chunks))
    res = [None] * len(pairs)
    for i, o in enumerate(outs):
        for j, r in enumerate(o):
            res[i + j * nproc] = r
    return res


def verdict(r):
    """'N' (not Sperner: some antichain beats the largest level), 'S' (Sperner:
    order-matchings, or exact width = largest level) or '?'."""
    N, M, peak, uni, mok, b2, bs, z, k, l, w = r
    if max(b2, bs, w) > M:
        return "N"
    if mok == 1 or w == M:
        return "S"
    return "?"


def unordered(total):
    out = []
    for nS in range(1, total // 2 + 1):
        nT = total - nS
        for S in trees(nS):
            for T in trees(nT):
                if nS == nT and T < S:
                    continue
                out.append((S, T))
    return out


# ------------------------------------------------------------- tree data ---

def nleaves(t):
    return 1 if not t else sum(nleaves(c) for c in t)


def height(t):
    return 0 if not t else 1 + max(height(c) for c in t)


def is_spider(t):
    def leg(c):
        return len(c) <= 1 and all(leg(d) for d in c)
    return all(leg(c) for c in t)


def is_caterpillar(t):
    inner = [c for c in t if c]
    return len(inner) <= 1 and all(is_caterpillar(c) for c in inner)


def stem(m, T):
    for _ in range(m):
        T = (T,)
    return T


L2 = L(2)
T1 = ((((), (), ((),)),),)                 # p1 - p2 - p3 - p4, p4 with two leaves and r1 - r2
T1 = (T1,)
T10 = tuple(sorted(((), T1)))
T10b = ((), (), ((((), ((), ())),),))
T11a = (T10,)                              # C_1[T10]
T11b = ((), ((), (((((),), ((),)),),)))


# ------------------------------------------------------------------ checks ---

def check_small():
    print("== C program = shuffle_sperner.py on all unordered pairs with n_S + n_T <= 8")
    pairs = [p for t in range(2, 9) for p in unordered(t)]
    res = run(pairs, -10**7)
    for (S, T), r in zip(pairs, res):
        I, cov, _ = lattice(S, T)
        lv = levels(I)
        w = width_flow(len(I), cov)
        check(r[0] == len(I) and r[1] == max(lv) and r[10] == w, "cross-check %r %r" % (S, T))
        check(r[4] == 0 or w == max(lv), "matching certificate %r %r" % (S, T))
    print("   pairs:", len(pairs))
    print("== all unordered pairs with n_S + n_T <= 11 are Sperner")
    pairs = [p for t in range(2, 12) for p in unordered(t)]
    res = prun(pairs)
    v = [verdict(r) for r in res]
    print("   pairs:", len(pairs), " Sperner:", v.count("S"), " by order-matchings:", sum(r[4] for r in res))
    check(len(pairs) == 2628 and v.count("S") == len(pairs), "n_S + n_T <= 11")


def big12_pairs():
    big = []
    for S, T in unordered(12):
        f = F(S, T)
        if sum(f) > 3 * 10**6:
            big.append((sum(f), S, T, f))
    big.sort()
    return big


def unimodal(f):
    m = f.index(max(f))
    return all(f[i] <= f[i + 1] for i in range(m)) and all(f[i] >= f[i + 1] for i in range(m, len(f) - 1))


def check_big12(full):
    print("== n_S + n_T = 12: the pairs with more than 3*10^6 ideals")
    big = big12_pairs()
    check(len(big) == 19 and all(unimodal(b[3]) for b in big), "the 19 pairs")
    print("   %d pairs, from %d to %d ideals, all unimodal" % (len(big), big[0][0], big[-1][0]))
    todo = big if full else big[:3]
    for N, S, T, f in todo:
        t0 = time.time()
        r = run([(S, T)], 0)[0]
        print("   %r %r: N=%d M=%d order-matchings=%d (%.0fs)" % (S, T, r[0], r[1], r[4], time.time() - t0))
        check(r[0] == N and r[1] == max(f) and r[4] == 1, "big pair %r %r" % (S, T))
    if not full:
        print("   (the other 16 with --big12)")


def check_sweep12():
    print("== every unordered pair with n_S + n_T = 12 and at most 3*10^6 ideals")
    pairs = [p for p in unordered(12) if sum(F(*p)) <= 3 * 10**6]
    res = prun(pairs)
    bad = [p for p, r in zip(pairs, res) if verdict(r) == "N"]
    unk = [p for p, r in zip(pairs, res) if verdict(r) == "?"]
    print("   pairs:", len(pairs), " not Sperner:", bad, " undecided:", len(unk))
    check(len(pairs) == 4216 and sorted(bad) == sorted([(L2, T10), (L2, T10b)]) and not unk, "sweep 12")


def check_L2(nmax, expect):
    print("== S = L_2: non-Sperner trees T by number of vertices")
    for n in range(1, nmax + 1):
        ts = trees(n)
        res = prun([(L2, T) for T in ts])
        v = [verdict(r) for r in res]
        bad = [T for T, x in zip(ts, v) if x == "N"]
        check(v.count("?") == 0, "L2 undecided n_T=%d" % n)
        check(len(bad) == expect.get(n, 0), "L2 count n_T=%d: %d" % (n, len(bad)))
        if bad:
            sep = prun([(L2, T) for T in bad], -3)
            ok_ideal = sum(1 for T, r, g in zip(bad, [res[ts.index(T)] for T in bad], sep) if g[10] > r[1])
            ok_z = sum(1 for T in bad if res[ts.index(T)][6] > res[ts.index(T)][1])
            ok_2 = sum(1 for T in bad if res[ts.index(T)][5] > res[ts.index(T)][1])
            gi = {T: g[10] for T, g in zip(bad, sep)}
            only_w = sum(1 for T in bad if max(res[ts.index(T)][5], gi[T]) <= res[ts.index(T)][1])
            cat = sum(1 for T in bad if is_caterpillar(T))
            print("   n_T=%2d: %5d trees, %3d non-Sperner (caterpillars %d); antichain found by: "
                  "lema:separa %d, an ideal K %d, two consecutive levels %d, none of these %d; min leaves %d, min height %d"
                  % (n, len(ts), len(bad), cat, ok_z, ok_ideal, ok_2, only_w, min(map(nleaves, bad)), min(map(height, bad))))
            check(not any(is_spider(T) for T in bad), "spider n_T=%d" % n)
            check(min(map(nleaves, bad)) >= 3 and min(map(height, bad)) >= 5, "leaves/height n_T=%d" % n)
            check(ok_z <= ok_ideal, "ideal separation generalizes lema:separa")
            if n in (10, 11, 12):
                check((ok_z, ok_ideal) == {10: (1, 1), 11: (5, 7), 12: (15, 21)}[n], "explained n_T=%d" % n)
        else:
            print("   n_T=%2d: %5d trees, none" % (n, len(ts)))


def stem_poly(m, T):
    R = [0] * max(1, 2 * m - 1)
    for i in range(m):
        for j in range(i, m):
            R[i + j] += 1
    br = (0,) * m + (1,) * m
    out = padd((0,) * (2 * m) + F(L2, T), tuple(R) if m else (0,))
    if m:
        out = padd(out, pmul(br, F((), T)))
    return out


def check_stem():
    print("== the stem family (L_2, C_1^m[T10])")
    H, c = F((), T10), F(L2, T10)
    for m in range(0, 31):
        check(stem_poly(m, T10) == F(L2, stem(m, T10)), "stem formula m=%d" % m)
    tail = [sum(H[e + 1:]) for e in range(len(c))]
    check(max(c[d] + tail[d] for d in range(len(c))) == 34, "bound c + tail")
    Spre = [sum(H[:x + 1]) for x in range(len(H))]

    def Sx(x):
        return 0 if x < 0 else Spre[min(x, len(H) - 1)]
    check(max(y // 2 + 1 + Sx(11 - y) for y in range(0, 30)) == 34, "bound for d < 2m, m <= 13")
    mx = [max(F(L2, stem(m, T10))) for m in range(0, 41)]
    check(mx == [34] * 14 + [28 + m // 2 for m in range(14, 41)], "largest levels")
    res = run([(L2, stem(m, T10)) for m in range(0, 23)], 10**7)
    for m, r in enumerate(res):
        want = "N" if m <= 13 else "S"
        check(verdict(r) == want and (m > 13 or r[6] == 35), "stem m=%d" % m)
    print("   largest level 34 for m <= 13, 28 + floor(m/2) for 14 <= m <= 40; not Sperner "
          "(splitting antichain 35) for m <= 13, Sperner (width = largest level) for 14 <= m <= 22")


def check_rootleaves():
    print("== root-leaf families (L_2, C_{j+1}[L_1, ..., L_1, X])")
    for name, X, want in (("X = T1 (T10 for j = 1)", T1, {1, 2, 3}),
                          ("X = C_1^2[C_2[L_1, St_2]] (T10b for j = 2)", ((((), ((), ())),),), {2, 3})):
        ts = [tuple(sorted(((),) * j + (X,))) for j in range(0, 7)]
        res = prun([(L2, T) for T in ts], 10**6)
        ns = {j for j, r in enumerate(res) if verdict(r) == "N"}
        check(ns == want and all(verdict(r) != "?" for r in res), "root leaves %s" % name)
        print("   %s: not Sperner exactly for j in %s (0 <= j <= 6)" % (name, sorted(ns)))


def lean_certificates(show):
    print("== certificates of lean/ShuffleSperner2.lean")
    out = []
    A, B, req = split_antichain(L2, T11a, 2, 14, 16)
    f = F(L2, T11a)
    check(len(A) + len(B) == 35 and verify_antichain(A + B, req) and max(f) == 34, "T11a")
    out.append(("T11a", T11a, A + B))
    I, cov, req = lattice(L2, T11b)
    f = F(L2, T11b)
    lv = {}
    for x in I:
        lv.setdefault(bin(x).count("1"), []).append(x)
    anti = two_level_antichain(lv[13], lv[14])
    check(len(anti) == 71 and verify_antichain(anti, req) and max(f) == 70 and unimodal(f), "T11b")
    out.append(("T11b", T11b, anti))
    print("   (L_2, T11a): antichain 35, largest level 34; (L_2, T11b): antichain 71 in levels 13, 14, "
          "largest level 70, unimodal")
    if show:
        for name, T, anti in out:
            print(lean_list(name, T, anti))


def two_level_antichain(A, B):
    """Koenig: a maximum independent set of the cover graph between two levels."""
    pos = {y: i for i, y in enumerate(B)}
    adj = [[pos[y] for y in B if y & x == x] for x in A]
    mR = [-1] * len(B)

    def aug(u, seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if mR[v] < 0 or aug(mR[v], seen):
                    mR[v] = u
                    return True
        return False
    for u in range(len(A)):
        aug(u, set())
    mL = [-1] * len(A)
    for v, u in enumerate(mR):
        if u >= 0:
            mL[u] = v
    ZL, ZR = {u for u in range(len(A)) if mL[u] < 0}, set()
    st = list(ZL)
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in ZR:
                ZR.add(v)
                w = mR[v]
                if w >= 0 and w not in ZL:
                    ZL.add(w)
                    st.append(w)
    return [A[u] for u in sorted(ZL)] + [B[v] for v in range(len(B)) if v not in ZR]


def paths(t):
    out = []

    def go(t, p):
        out.append(p)
        for i, c in enumerate(t):
            go(c, p + [i])
    go(t, [])
    return out


def lean_list(name, T, anti):
    """Admissible sets of the Lean file: complements of the ideals."""
    PS, PT = paths(L2), paths(T)
    nT = len(PT)
    lp = lambda p: "[" + ",".join(map(str, p)) + "]"
    rows = []
    for x in anti:
        comp = [(PS[i // nT], PT[i % nT]) for i in range(len(PS) * nT) if not x >> i & 1]
        rows.append("  [" + ", ".join("(%s, %s)" % (lp(a), lp(b)) for a, b in comp) + "]")
    return "def antichain_L2_%s : List Shuffle := [\n" % name + ",\n".join(rows) + "]"


def sweep13(nmax):
    print("== every unordered pair with n_S + n_T = 13 and at most %.3g ideals" % nmax)
    pairs = [(sum(F(*p)), p) for p in unordered(13)]
    small = [p for N, p in pairs if N <= 3 * 10**7]
    large = sorted((N, p) for N, p in pairs if 3 * 10**7 < N <= nmax)
    res = prun(small, 2 * 10**6, NPROC)
    res += prun([p for N, p in large], -2, max(1, min(3, NPROC)))
    allp = small + [p for N, p in large]
    bad = [p for p, r in zip(allp, res) if verdict(r) == "N"]
    unk = [p for p, r in zip(allp, res) if verdict(r) == "?"]
    print("   pairs:", len(allp), " not Sperner:", len(bad), " undecided:", len(unk))
    print("   not Sperner with n_S >= 3:", [p for p in bad if size(p[0]) >= 3])
    check(not unk and len(bad) == 16 and all(size(p[0]) <= 2 for p in bad), "sweep 13")


def stars():
    print("== pairs of stars and linear trees")
    pairs = []
    for a in range(2, 10):
        for n in range(2, 16):
            if (a + 1) * n <= 64 and sum(F(St(a), L(n))) <= 3 * 10**7:
                pairs.append((St(a), L(n)))
        for b in range(a, 10):
            if (a + 1) * (b + 1) <= 64 and sum(F(St(a), St(b))) <= 3 * 10**7:
                pairs.append((St(a), St(b)))
    res = prun(pairs, 2 * 10**6, max(1, min(3, NPROC)))
    v = [verdict(r) for r in res]
    print("   pairs:", len(pairs), " Sperner:", v.count("S"))
    check(v.count("S") == len(pairs), "stars")


if __name__ == "__main__":
    t0 = time.time()
    with tempfile.TemporaryDirectory() as d:
        compile_c(d)
        check_small()
        check_big12("--big12" in sys.argv)
        if "--sweep12" in sys.argv:
            check_sweep12()
        check_L2(13 if "--l2n13" in sys.argv else 12, {10: 2, 11: 15, 12: 54, 13: 158})
        check_stem()
        check_rootleaves()
        lean_certificates("--lean" in sys.argv)
        if "--sweep13" in sys.argv:
            sweep13(float(sys.argv[sys.argv.index("--sweep13") + 1]))
        if "--stars" in sys.argv:
            stars()
    print("time %.1fs" % (time.time() - t0))
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("all checks passed")
