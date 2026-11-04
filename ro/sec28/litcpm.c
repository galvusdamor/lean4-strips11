// litcpm.c (HANDOFF.md section 28f): adversary for ConjD in its Phi-minimal form (ConjD.lean).
// A window counts only if some Delta step strictly between k1 and k2 touches var(eff k1).  When a
// random plan (or the BFS plan) of a target violates, S more plans are sampled; a violating plan whose
// Phi = sum_t |P_t| is <= the minimum sampled Phi is printed as a candidate.
// Derived from litcpn.c: adversary for the SELECTION RULE
// "a shortest plan with the most novelty events (first departures + splits) satisfies causal-past
// Sep+" (conjecture N; refreshing splits).  Per target, the BFS plan and one random shortest plan
// are checked; if one violates, S more plans are sampled to estimate the maximum novelty M.  A
// violating plan with novelty >= M is printed as a candidate counterexample to N (confirm with
// novgroup.py).  Score: 1000*(1 if candidate, else 0.5 + 0.05*(novelty - M)) + 10*(20 - min
// witnesses).
// Original header of litcpx.c:
// adversary for the *existential* form of causal-past Sep+.
// The Lean reduction (plan_bound_of_causalSep) needs causal-past Sep+ only for SOME shortest
// solution.  For each target whose BFS plan violates it, sample S random shortest plans and count
// how many violate too.  Score: 1000 * (largest fraction of violating samples over the targets)
// + 10 * (20 - min witnesses on BFS plans) + changes.  A target where all S samples violate is
// printed with the instance (candidate counterexample to the existential form; re-check with
// csep.py --sample).  No self-flips.  Usage: ./litcpx <n> <seconds> <seed> [S] [s]
// (s: seed actions "pv pb ev eb" on stdin).  Env FRESH2=1: refreshing splits.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
#define MAXA 160
#define W 64
typedef struct { int pv, pb, ev, eb; } Act;
int n, N, S = 200, fresh2 = 0; int *dist, *queue, *par, *pact;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) {
  a->pv = rnd() % n; a->pb = rnd() & 1;
  do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1;
}
int plan[4096], kind[4096];

// causal-past Sep+ violations of the plan plan[0..m) to the full goal u; *minw: fewest witnesses
int nnov, phiv;
int violations(Act *Y, int m, int u, int *minw) {
  int R[32]; for (int v = 0; v < n; v++) R[v] = (u >> v) & 1;
  for (int i = m - 1; i >= 0; i--) { Act *a = &Y[plan[i]];
    R[a->ev] = -1;
    if (R[a->pv] == a->pb) kind[i] = 1; else { kind[i] = 0; R[a->pv] = a->pb; } }
  static int tokAt[64], cnt[64 * 64], litE[4096]; static uint64_t below[4096][W], nov[W];
  int ntok = 0, nw = (m + 63) / 64, litlast[64], prevchg[64], lastv[32], viol = 0;
  for (int i = 0; i < 64 * 2 * n; i++) cnt[i] = -1;
  for (int l = 0; l < 2 * n; l++) { tokAt[l] = -1; litlast[l] = -1; prevchg[l] = -1; }
  for (int v = 0; v < n; v++) { lastv[v] = -1; if (R[v] >= 0) tokAt[2 * v + R[v]] = ntok++; }
  for (int q = 0; q < nw; q++) nov[q] = 0;
  for (int i = 0; i < m; i++) { Act *a = &Y[plan[i]]; int lp = 2 * a->pv + a->pb, le = 2 * a->ev + a->eb, T;
    for (int q = 0; q < nw; q++) below[i][q] = 0; below[i][i / 64] |= 1ULL << (i % 64);
    int vs[2] = {a->pv, a->ev};
    for (int z = 0; z < 2; z++) { int v = vs[z];
      if (lastv[v] >= 0) for (int q = 0; q < nw; q++) below[i][q] |= below[lastv[v]][q]; lastv[v] = i; }
    if (kind[i] == 0) { T = tokAt[lp]; tokAt[lp] = -1; if (T < 0 || T >= 64) return -1;
      if (cnt[T * 2 * n + lp] < 0) nov[i / 64] |= 1ULL << (i % 64);
      cnt[T * 2 * n + lp] = le;
      if (litlast[lp] >= 0 && litlast[lp] != le) {
        if (prevchg[lp] >= 0) { int k1 = prevchg[lp], w = 0;
          int bv = litE[k1] / 2, tch = 0;
          for (int j = k1 + 1; j < i && !tch; j++)
            if (((below[i][j / 64] >> (j % 64)) & 1) && (Y[plan[j]].pv == bv || Y[plan[j]].ev == bv)) tch = 1;
          if (tch) {
          for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[i][q] & ~below[k1][q] & nov[q]);
          if (w < *minw) *minw = w; if (!w) viol++; } }
        prevchg[lp] = i; }
      litlast[lp] = le; }
    else { T = ntok++; tokAt[lp] = ntok++; if (ntok >= 64) return -1; nov[i / 64] |= 1ULL << (i % 64); }
    tokAt[le] = T; litE[i] = le; }
  { int size = 0; for (int v = 0; v < n; v++) if (R[v] >= 0) size++;
    phiv = 0; for (int i = 0; i < m; i++) { phiv += size; if (kind[i] == 1) size++; } }
  nnov = 0; for (int q = 0; q < nw; q++) nnov += __builtin_popcountll(nov[q]);
  return viol;
}

// a random shortest plan to u (random predecessor in the BFS layers); returns its length
int sample(Act *Y, int my, int u) {
  int m = dist[u], v = u;
  for (int i = m - 1; i >= 0; i--) { int cw[2 * MAXA], ck[2 * MAXA], nc = 0;
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((v >> a->ev) & 1) != a->eb) continue;
      for (int bit = 0; bit < 2; bit++) { int w = (v & ~(1 << a->ev)) | (bit << a->ev);
        if (dist[w] != dist[v] - 1 || ((w >> a->pv) & 1) != a->pb) continue;
        cw[nc] = w; ck[nc++] = k; } }
    int r = rnd() % nc; plan[i] = ck[r]; v = cw[r]; }
  return m;
}

double ev(Act *Y, int my, int *bestu, double *bestfrac, int show) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = 0; dist[0] = 0;
  while (h < t) { int u = queue[h++];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pb) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; par[v] = u; pact[v] = k; } } }
  int minw = 99; double bf = 0; *bestu = 0;
  for (int qi = 0; qi < t; qi++) { int u = queue[qi]; if (dist[u] < 4) continue;
    int m = 0, w = u; while (w != 0) { plan[m++] = pact[w]; w = par[w]; }
    for (int i = 0; i < m / 2; i++) { int x = plan[i]; plan[i] = plan[m - 1 - i]; plan[m - 1 - i] = x; }
    int mw = 99, v = violations(Y, m, u, &mw); if (v < 0) continue;
    if (mw < minw) minw = mw;
    int vp = v > 0 ? phiv : -1;                    // Phi of a violating plan, if any
    if (vp < 0) { int m2 = sample(Y, my, u), mw2 = 99, v2 = violations(Y, m2, u, &mw2);   // one random plan
      if (v2 >= 0 && mw2 < minw) minw = mw2; if (v2 > 0) vp = phiv; }
    if (vp >= 0) { int Mn = 1 << 30;               // estimate the minimum Phi by sampling
      for (int s = 0; s < S; s++) { int m2 = sample(Y, my, u), mw2 = 99; if (violations(Y, m2, u, &mw2) >= 0 && phiv < Mn) Mn = phiv; }
      double f = 0.5 - 0.01 * (vp - Mn); if (f > 1) f = 1; if (f < 0.01) f = 0.01;
      if (vp <= Mn) f = 1;
      if (f > bf) { bf = f; *bestu = u; }
      if (vp <= Mn && show) { static int shown = 0; if (shown++ < 5) {
          printf("PHIMIN-CANDIDATE: ConjD-violating plan with Phi %d <= min of %d samples (%d) far=", vp, S, Mn); for (int b = n - 1; b >= 0; b--) putchar('0' + ((u >> b) & 1));
          printf("\nactions:"); for (int q = 0; q < my; q++) printf(" %s%d->%s%d", Y[q].pb ? "" : "~", Y[q].pv, Y[q].eb ? "" : "~", Y[q].ev);
          printf("\n"); fflush(stdout); } } } }
  *bestfrac = bf;
  return 1000.0 * bf + 10.0 * (20 - (minw < 20 ? minw : 20));
}

int main(int argc, char **argv) {
  fresh2 = getenv("FRESH2") != NULL; n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; N = 1 << n;
  if (argc > 4) S = atoi(argv[4]);
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N); pact = malloc(4 * N);
  Act A[MAXA], B[MAXA], Best[MAXA]; int m = 2 * n, mb, mbest, bu; double bf;
  if (argc > 5) { m = 0; while (m < MAXA && scanf("%d %d %d %d", &A[m].pv, &A[m].pb, &A[m].ev, &A[m].eb) == 4) m++; }
  else for (int i = 0; i < m; i++) randAct(&A[i]);
  double sc = ev(A, m, &bu, &bf, 1), best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m;
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 30.0 * pow(0.03, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(B, A, sizeof(Act) * m); mb = m; int r = rnd() % 4;
    if (r == 0 && mb < MAXA) randAct(&B[mb++]);
    else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
    else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else if (rnd() & 1) B[k].pb ^= 1; else B[k].eb ^= 1; }
    double s2 = ev(B, mb, &bu, &bf, 1);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2;
      if (sc > best) { best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m;
        printf("best %.1f  (largest violating fraction %.3f)\n", best, bf); fflush(stdout); } }
    if (++it % 2000 == 0 && sc < best - 50) { memcpy(A, Best, sizeof(Act) * mbest); m = mbest; sc = best; }
  }
  ev(Best, mbest, &bu, &bf, 0);
  printf("n=%d S=%d best score=%.1f largest violating fraction=%.3f far=", n, S, best, bf);
  for (int v = n - 1; v >= 0; v--) putchar('0' + ((bu >> v) & 1));
  printf("\nactions:"); for (int k = 0; k < mbest; k++) printf(" %s%d->%s%d", Best[k].pb ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
  printf("\n");
}
