// Annealing for many flips of one variable in a shortest STRIPS-1-1 plan (HANDOFF.md section 16).
// Start 0^n; for every reachable state the BFS-tree plan is a shortest plan; score = the largest
// number of flips of a single variable along any BFS-tree plan (tie-break: eccentricity).
// Usage: ./maxflip <n> <seconds> <seed>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXA 200
typedef struct { int pv, pb, ev, eb; } Act;
int n, N; int *dist, *queue, *par, *pvar; unsigned char *fl;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) {
  a->pv = rnd() % n; a->pb = rnd() & 1;
  if (rnd() % 10 == 0) { a->ev = a->pv; a->eb = !a->pb; return; }
  do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1;
}
double ev(Act *Y, int my, int *bt, int *bx) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, mx = 0, mf = 0; queue[t++] = 0; dist[0] = 0; memset(fl, 0, n); *bt = 0; *bx = 0;
  while (h < t) { int u = queue[h++];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pb) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; par[v] = u; pvar[v] = a->ev;
        memcpy(fl + (size_t)v * n, fl + (size_t)u * n, n); fl[(size_t)v * n + a->ev]++;
        if (fl[(size_t)v * n + a->ev] > mf) { mf = fl[(size_t)v * n + a->ev]; *bt = v; *bx = a->ev; }
        if (dist[v] > mx) mx = dist[v]; } } }
  return mf + mx / 1000.0;
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; N = 1 << n;
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N); pvar = malloc(4 * N); fl = malloc((size_t)N * n);
  Act A[MAXA], B[MAXA], Best[MAXA]; int m = 2 * n, mb, mbest, bt, bx;
  for (int i = 0; i < m; i++) randAct(&A[i]);
  double sc = ev(A, m, &bt, &bx), best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m;
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 1.0 * pow(0.03, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(B, A, sizeof(Act) * m); mb = m; int r = rnd() % 4;
    if (r == 0 && mb < MAXA) randAct(&B[mb++]);
    else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
    else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else if (rnd() & 1) B[k].pb ^= 1; else B[k].eb ^= 1; }
    double s2 = ev(B, mb, &bt, &bx);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2;
      if (sc > best) { best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; } }
    if (++it % 50000 == 0 && sc < best - 2) { memcpy(A, Best, sizeof(Act) * mbest); m = mbest; sc = best; }
  }
  ev(Best, mbest, &bt, &bx);
  printf("n=%d maxflips=%d (var %d) ecc=%d  2n=%d far=", n, (int)best, bx, (int)round((best - (int)best) * 1000), 2 * n);
  for (int v = n - 1; v >= 0; v--) putchar('0' + ((bt >> v) & 1));
  printf("\nactions:"); for (int k = 0; k < mbest; k++) printf(" %s%d->%s%d", Best[k].pb ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
  printf("\n");
}
