// litcpg.c (HANDOFF.md section 28): causal-past Sep+ adversary for PARTIAL goals, refreshing
// splits (as litcp with FRESH2=1).  litcp only regresses from full target states; the NP
// reduction needs the hypothesis for every goal.  The search state is the action set plus K goal
// masks.  For a mask M, every projected goal g = u & M (u reachable) is solved by a closest u
// (a BFS plan to it is a shortest plan to g), and the plan is regressed from g alone.
// Score: 1000*violations + 10*(20 - min witnesses) + changes, maximised over (mask, goal).
// Env LAPSTAR=1: check LapStar (HANDOFF 29) instead of literal windows.
// Env STAR=1: check ConjD* (witness in past(k2) minus past(k1-), HANDOFF 29) instead.
// Usage: ./litcpg <n> <seconds> <seed> [K] [s]   (s: seed actions "pv pb ev eb" on stdin)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
#define W 64
#define MAXA 160
#define MAXK 16
typedef struct { int pv, pb, ev, eb; } Act;
int n, N, K = 6, star = 0, lapstar = 0; int *dist, *queue, *par, *pact, *bestof;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) {
  a->pv = rnd() % n; a->pb = rnd() & 1;
  do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1;
}
int plan[4096], kind[4096];

// score of the plan plan[0..m) regressed from the goal (M, u); -1 if out of range
int check(Act *Y, int m, int M, int u, int *viol) {
  int R[32]; for (int v = 0; v < n; v++) R[v] = ((M >> v) & 1) ? (u >> v) & 1 : -1;
  for (int i = m - 1; i >= 0; i--) { Act *a = &Y[plan[i]];
    if (R[a->ev] != a->eb) { fprintf(stderr, "irrelevant step: not a shortest plan\n"); exit(1); }
    R[a->ev] = -1;
    if (R[a->pv] == a->pb) kind[i] = 1; else { kind[i] = 0; R[a->pv] = a->pb; } }
  static int tokAt[64], cnt[64 * 64], prevP[4096], lastDep[64 * 64]; static uint64_t below[4096][W], nov[W];
  int ntok = 0, nw = (m + 63) / 64, litlast[64], prevchg[64], lastv[32], minw = 99, nchg = 0; *viol = 0;
  for (int i = 0; i < 64 * 2 * n; i++) cnt[i] = -1;
  for (int l = 0; l < 2 * n; l++) { tokAt[l] = -1; litlast[l] = -1; prevchg[l] = -1; }
  for (int v = 0; v < n; v++) { lastv[v] = -1; if (R[v] >= 0) tokAt[2 * v + R[v]] = ntok++; }
  for (int q = 0; q < nw; q++) nov[q] = 0;
  for (int q = 0; q < 64 * 64; q++) lastDep[q] = -1;
  for (int i = 0; i < m; i++) { Act *a = &Y[plan[i]]; int lp = 2 * a->pv + a->pb, le = 2 * a->ev + a->eb, T;
    for (int q = 0; q < nw; q++) below[i][q] = 0; below[i][i / 64] |= 1ULL << (i % 64);
    int vs[2] = {a->pv, a->ev};
    prevP[i] = lastv[a->pv];
    for (int z = 0; z < 2; z++) { int v = vs[z];
      if (lastv[v] >= 0) for (int q = 0; q < nw; q++) below[i][q] |= below[lastv[v]][q]; lastv[v] = i; }
    if (kind[i] == 0) { T = tokAt[lp]; tokAt[lp] = -1; if (T < 0 || T >= 64) return -1;
      if (cnt[T * 2 * n + lp] < 0) nov[i / 64] |= 1ULL << (i % 64);
      cnt[T * 2 * n + lp] = le;
      if (lapstar) { int a = lastDep[T * 2 * n + lp];
        if (a >= 0) { int am = prevP[a], w = 0;   // LapStar window (a, i] of token T at lp
          for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[i][q] & ~(am >= 0 ? below[am][q] : 0ULL) & nov[q]);
          if (w < minw) minw = w; if (!w) (*viol)++; }
        lastDep[T * 2 * n + lp] = i; }
      if (litlast[lp] >= 0 && litlast[lp] != le) { nchg++;
        if (prevchg[lp] >= 0 && !lapstar) { int k1 = prevchg[lp], w = 0, km = prevP[k1];
          for (int q = 0; q < nw; q++)
            w += __builtin_popcountll(below[i][q] & ~(star ? (km >= 0 ? below[km][q] : 0ULL) : below[k1][q]) & nov[q]);
          if (w < minw) minw = w; if (!w) (*viol)++; }
        prevchg[lp] = i; }
      litlast[lp] = le; }
    else { T = ntok++; tokAt[lp] = ntok++; if (ntok >= 64) return -1; nov[i / 64] |= 1ULL << (i % 64); }
    tokAt[le] = T; }
  return 1000 * *viol + 10 * (20 - (minw < 20 ? minw : 20)) + nchg;
}

int bestM, bestG;
double ev(Act *Y, int my, int *masks, int show) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = 0; dist[0] = 0;
  while (h < t) { int u = queue[h++];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pb) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; par[v] = u; pact[v] = k; } } }
  int best = 0;
  for (int mi = 0; mi < K; mi++) { int M = masks[mi];
    for (int qi = 0; qi < t; qi++) bestof[queue[qi] & M] = -1;
    for (int qi = 0; qi < t; qi++) { int u = queue[qi]; if (bestof[u & M] < 0) bestof[u & M] = u; }  // BFS order: first is closest
    for (int qi = 0; qi < t; qi++) { int u = queue[qi]; if (bestof[u & M] != u || dist[u] < 4) continue;
      int m = 0, w = u; while (w != 0) { plan[m++] = pact[w]; w = par[w]; }
      for (int i = 0; i < m / 2; i++) { int x = plan[i]; plan[i] = plan[m - 1 - i]; plan[m - 1 - i] = x; }
      int viol, s = check(Y, m, M, u, &viol); if (s < 0) continue;
      if (viol && show) { static int shown = 0; if (shown++ < 5) {
          printf("PARTIAL-GOAL CAUSAL-PAST SEP+F VIOLATION mask="); for (int v = n - 1; v >= 0; v--) putchar('0' + ((M >> v) & 1));
          printf(" far="); for (int v = n - 1; v >= 0; v--) putchar('0' + ((u >> v) & 1));
          printf("\nactions:"); for (int q = 0; q < my; q++) printf(" %s%d->%s%d", Y[q].pb ? "" : "~", Y[q].pv, Y[q].eb ? "" : "~", Y[q].ev);
          printf("\n"); fflush(stdout); } }
      if (s > best) { best = s; bestM = M; bestG = u; } } }
  return best;
}

int main(int argc, char **argv) {
  star = getenv("STAR") != NULL; lapstar = getenv("LAPSTAR") != NULL;
  n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; N = 1 << n;
  if (argc > 4) K = atoi(argv[4]);
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N); pact = malloc(4 * N); bestof = malloc(4 * N);
  Act A[MAXA], B[MAXA], Best[MAXA]; int m = 2 * n, mb, mbest;
  int MA[MAXK], MB[MAXK], MBest[MAXK];
  for (int i = 0; i < K; i++) MA[i] = i == 0 ? N - 1 : (int)(rnd() % N);
  if (argc > 5) { m = 0; while (m < MAXA && scanf("%d %d %d %d", &A[m].pv, &A[m].pb, &A[m].ev, &A[m].eb) == 4) m++; }
  else for (int i = 0; i < m; i++) randAct(&A[i]);
  double sc = ev(A, m, MA, 1), best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; memcpy(MBest, MA, sizeof MA);
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 1.0 * pow(0.03, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(B, A, sizeof(Act) * m); mb = m; memcpy(MB, MA, sizeof MA); int r = rnd() % 5;
    if (r == 0 && mb < MAXA) randAct(&B[mb++]);
    else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
    else if (r == 4) { int k = 1 + rnd() % (K - 1); MB[k] ^= 1 << (rnd() % n); }
    else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else if (rnd() & 1) B[k].pb ^= 1; else B[k].eb ^= 1; }
    double s2 = ev(B, mb, MB, 1);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2; memcpy(MA, MB, sizeof MA);
      if (sc > best) { best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; memcpy(MBest, MA, sizeof MA); } }
    if (++it % 20000 == 0 && sc < best - 2) { memcpy(A, Best, sizeof(Act) * mbest); m = mbest; sc = best; memcpy(MA, MBest, sizeof MA); }
  }
  int s = ev(Best, mbest, MBest, 0);
  printf("n=%d best score=%d mask=", n, s); for (int v = n - 1; v >= 0; v--) putchar('0' + ((bestM >> v) & 1));
  printf(" far="); for (int v = n - 1; v >= 0; v--) putchar('0' + ((bestG >> v) & 1));
  printf("\nactions:"); for (int k = 0; k < mbest; k++) printf(" %s%d->%s%d", Best[k].pb ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
  printf("\n");
}
