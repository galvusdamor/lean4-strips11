// litsep.c (HANDOFF.md section 28): adversary for conjecture Sep (the hypothesis of the Lean
// theorem plan_bound_of_sep): between two literal-level choice changes out of the same literal,
// some token makes a token-level first departure.  Since 2026-10-27 this checks Sep+: splits
// count as novelty too, and the window (k1, k2] includes the second change.  No self-flips (env FLIPS=1 allows them).
// A violation is printed immediately with its instance.  Derived from litsp.c.
// Env FRESH2=1: a split refreshes both copies (the token that stays gets a new identity too).  Score: violations (huge), else
// 20 - (fewest witnesses in a window), plus literal-level changes.  Based on ccmax.c.
// Token identities: a move carries the token; at a split the token on p stays, a new one
// appears on e.  Usage: ./ccmax <n> <seconds> <seed> [s]   (s: seed actions "pv pb ev eb" on stdin)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXA 160
typedef struct { int pv, pb, ev, eb; } Act;
int n, N, allowflips = 0, fresh2 = 0; int *dist, *queue, *par, *pact;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) {
  a->pv = rnd() % n; a->pb = rnd() & 1;
  if (allowflips && rnd() % 10 == 0) { a->ev = a->pv; a->eb = !a->pb; return; }
  do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1;
}
int plan[4096], kind[4096];
double ev(Act *Y, int my, int *bestu, int *bestvis) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = 0; dist[0] = 0;
  while (h < t) { int u = queue[h++];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pb) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; par[v] = u; pact[v] = k; } } }
  int best = 0, mx = 0; *bestu = 0; *bestvis = 0;
  static int tokAt[64], lit_of_step_e[4096], lit_of_step_p[4096], cnt[64 * 64];
  for (int qi = 0; qi < t; qi++) { int u = queue[qi]; if (dist[u] > mx) mx = dist[u];
    if (dist[u] < 4) continue;
    // plan actions (forward order)
    int m = 0, w = u; while (w != 0) { plan[m++] = pact[w]; w = par[w]; }
    for (int i = 0; i < m / 2; i++) { int x = plan[i]; plan[i] = plan[m - 1 - i]; plan[m - 1 - i] = x; }
    // regression from the full goal u
    int R[32]; for (int v = 0; v < n; v++) R[v] = (u >> v) & 1;           // -1 = not pending
    for (int i = m - 1; i >= 0; i--) { Act *a = &Y[plan[i]];
      R[a->ev] = -1;
      if (R[a->pv] == a->pb) kind[i] = 1; else { kind[i] = 0; R[a->pv] = a->pb; } }
    // forward token simulation with identities
    int ntok = 0; for (int i = 0; i < 64 * 2 * n; i++) cnt[i] = -1;    // cnt[T][l] = last successor of T from l
    for (int l = 0; l < 2 * n; l++) tokAt[l] = -1;
    for (int v = 0; v < n; v++) if (R[v] >= 0) { int l = 2 * v + R[v]; tokAt[l] = ntok; ntok++; }
    int litlast[64], prevnew[64], prevchg[64], nfd = 0, viol = 0, minw = 99, nchg = 0; static int fdt[4096];
    for (int l = 0; l < 2 * n; l++) { litlast[l] = -1; prevnew[l] = -1; prevchg[l] = -1; }
    for (int i = 0; i < m; i++) { Act *a = &Y[plan[i]]; int lp = 2 * a->pv + a->pb, le = 2 * a->ev + a->eb, T;
      if (kind[i] == 0) { T = tokAt[lp]; tokAt[lp] = -1;
        if (T < 0 || T >= 64) return -1;
        if (cnt[T * 2 * n + lp] < 0) fdt[nfd++] = i;     // token-level first departure
        cnt[T * 2 * n + lp] = le;
        if (litlast[lp] < 0 || litlast[lp] != le) {      // literal-level new move
          if (litlast[lp] >= 0) { nchg++;
            if (prevchg[lp] >= 0) { int w = 0; for (int f = 0; f < nfd; f++) if (fdt[f] > prevchg[lp] && fdt[f] <= i) w++;
              if (w < minw) minw = w; if (!w) viol++; }
            prevchg[lp] = i; }
          prevnew[lp] = i; }
        litlast[lp] = le; }
      else { T = ntok++; if (fresh2) tokAt[lp] = ntok++; if (ntok >= 64) return -1; fdt[nfd++] = i; }
      tokAt[le] = T; }
    if (viol) { static int shown = 0; if (shown++ < 3) { printf("SEP+ VIOLATION far=");
        for (int v = n - 1; v >= 0; v--) putchar('0' + ((u >> v) & 1));
        printf("\nactions:"); for (int q = 0; q < my; q++) printf(" %s%d->%s%d", Y[q].pb ? "" : "~", Y[q].pv, Y[q].eb ? "" : "~", Y[q].ev);
        printf("\n"); fflush(stdout); } }
    int vis = 1000 * viol + 10 * (20 - (minw < 20 ? minw : 20)) + nchg;
    if (vis > best) { best = vis; *bestu = u; } }
  *bestvis = best;
  return best + mx / 1000.0;
}
int main(int argc, char **argv) {
  allowflips = getenv("FLIPS") != NULL; fresh2 = getenv("FRESH2") != NULL;
  n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; N = 1 << n;
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N); pact = malloc(4 * N);
  Act A[MAXA], B[MAXA], Best[MAXA]; int m = 2 * n, mb, mbest, bu, bv;
  if (argc > 4) { m = 0; while (m < MAXA && scanf("%d %d %d %d", &A[m].pv, &A[m].pb, &A[m].ev, &A[m].eb) == 4) m++; }
  else for (int i = 0; i < m; i++) randAct(&A[i]);
  double sc = ev(A, m, &bu, &bv), best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m;
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 1.0 * pow(0.03, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(B, A, sizeof(Act) * m); mb = m; int r = rnd() % 4;
    if (r == 0 && mb < MAXA) randAct(&B[mb++]);
    else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
    else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else if (rnd() & 1) B[k].pb ^= 1; else B[k].eb ^= 1; }
    double s2 = ev(B, mb, &bu, &bv);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2;
      if (sc > best) { best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; } }
    if (++it % 20000 == 0 && sc < best - 2) { memcpy(A, Best, sizeof(Act) * mbest); m = mbest; sc = best; }
  }
  ev(Best, mbest, &bu, &bv);
  printf("n=%d best Sep score=%d (1000*violations + 10*(20-min witnesses) + literal changes)  ecc=%d far=", n, bv, (int)round((best - (int)best) * 1000));
  for (int v = n - 1; v >= 0; v--) putchar('0' + ((bu >> v) & 1));
  printf("\nactions:"); for (int k = 0; k < mbest; k++) printf(" %s%d->%s%d", Best[k].pb ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
  printf("\n");
}
