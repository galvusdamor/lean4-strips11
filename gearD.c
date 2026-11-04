// gear.c generalised to links spanning D levels (HANDOFF.md section 16).  Template literal
// (d, a, b): variable a of level j+d, d in 0..D, value b.  Template arcs are instantiated at
// levels j = 0..k-1, so the instance has (k+D)*r variables.  s_I: one template; goal: one
// template for levels < k and one for the top D levels (2 = no goal).
// Mode 0 maximises L(K); mode 1 the convexity L(K) - 2L(K-1) + L(K-2); mode 2 the excess
// L(K) - 1.5 L(K-1) (positive for growth ratios above 1.5).
// Usage: ./gearD <r> <D> <K> <seconds> <seed> [mode]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXA 64
typedef struct { int d1, a1, b1, d2, a2, b2; } TA;
int r, D, K, mode; TA T[MAXA], U[MAXA], Best[MAXA]; int m, mu, mbest;
int sI[8], gl[8], gt[8], sIu[8], glu[8], gtu[8], sIb[8], glb[8], gtb[8];
int *dist, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randTA(TA *t) {
  do { t->d1 = rnd() % (D + 1); t->a1 = rnd() % r; t->b1 = rnd() & 1;
       t->d2 = rnd() % (D + 1); t->a2 = rnd() % r; t->b2 = rnd() & 1;
  } while (t->d1 == t->d2 && t->a1 == t->a2 && t->b1 == t->b2);
}
int L(TA *Y, int my, int *s, int *g, int *gtop, int k) {
  int n = (k + D) * r, N = 1 << n, start = 0, gm = 0, gv = 0;
  for (int j = 0; j < k + D; j++) for (int a = 0; a < r; a++) {
    int v = j * r + a, gg = j < k ? g[a] : gtop[a];
    if (s[a]) start |= 1 << v;
    if (gg != 2) { gm |= 1 << v; if (gg) gv |= 1 << v; }
  }
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = start; dist[start] = 0;
  while (h < t) { int u = queue[h++];
    if ((u & gm) == gv) return dist[u];
    for (int i = 0; i < my; i++) for (int j = 0; j < k; j++) {
      int pv = (j + Y[i].d1) * r + Y[i].a1, ev = (j + Y[i].d2) * r + Y[i].a2;
      if (((u >> pv) & 1) != Y[i].b1) continue;
      int w = Y[i].b2 ? (u | (1 << ev)) : (u & ~(1 << ev));
      if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } }
  return -1;
}
double score(TA *Y, int my, int *s, int *g, int *gtop) {
  int a = L(Y, my, s, g, gtop, K);
  if (!mode || a < 0) return a;
  int b = L(Y, my, s, g, gtop, K - 1);
  if (b < 0) return -1000;
  if (mode == 2) return 10 * (a - 1.5 * b) + 0.1 * a;
  int c = L(Y, my, s, g, gtop, K - 2);
  if (c < 0) return -1000;
  return 100 * (a - 2 * b + c) + a;
}
int main(int argc, char **argv) {
  r = atoi(argv[1]); D = atoi(argv[2]); K = atoi(argv[3]); double secs = atof(argv[4]); X += atoi(argv[5]) * 7919ULL;
  mode = argc > 6 ? atoi(argv[6]) : 0;
  for (int i = 0; i < 50; i++) rnd();
  int Nmax = 1 << ((K + 1 + D) * r); dist = malloc(4 * Nmax); queue = malloc(4 * Nmax);
  clock_t c0 = clock(); double bestsc = -1e9;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    m = 2 * r * D; for (int i = 0; i < m; i++) randTA(&T[i]);
    for (int a = 0; a < r; a++) { sI[a] = rnd() & 1; gl[a] = rnd() % 3; gt[a] = rnd() % 3; }
    double sc = score(T, m, sI, gl, gt);
    for (long it = 0; it < 20000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = (mode ? 300.0 : 3.0) * (1.0 - it / 20000.0) + 0.05;
      memcpy(U, T, sizeof(TA) * m); mu = m;
      memcpy(sIu, sI, sizeof sI); memcpy(glu, gl, sizeof gl); memcpy(gtu, gt, sizeof gt);
      int q = rnd() % 6;
      if (q == 0 && mu < MAXA) randTA(&U[mu++]);
      else if (q == 1 && mu > 1) { int i = rnd() % mu; U[i] = U[--mu]; }
      else if (q == 2) randTA(&U[rnd() % mu]);
      else if (q == 3) sIu[rnd() % r] ^= 1;
      else if (q == 4) glu[rnd() % r] = rnd() % 3;
      else gtu[rnd() % r] = rnd() % 3;
      double s2 = score(U, mu, sIu, glu, gtu);
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) {
        memcpy(T, U, sizeof(TA) * mu); m = mu; sc = s2;
        memcpy(sI, sIu, sizeof sI); memcpy(gl, glu, sizeof gl); memcpy(gt, gtu, sizeof gt);
        if (sc > bestsc) { bestsc = sc; memcpy(Best, T, sizeof(TA) * m); mbest = m;
          memcpy(sIb, sI, sizeof sI); memcpy(glb, gl, sizeof gl); memcpy(gtb, gt, sizeof gt); } }
    }
  }
  printf("r=%d D=%d K=%d mode=%d arcs=%d  L(1..%d) =", r, D, K, mode, mbest, K + 1);
  for (int k = 1; k <= K + 1; k++) printf(" %d", L(Best, mbest, sIb, glb, gtb, k));
  printf("\n  sI="); for (int a = 0; a < r; a++) printf("%d", sIb[a]);
  printf(" goal="); for (int a = 0; a < r; a++) putchar("01-"[glb[a]]);
  printf(" top="); for (int a = 0; a < r; a++) putchar("01-"[gtb[a]]);
  printf("\n");
  for (int i = 0; i < mbest; i++) printf("  %s%c%d -> %s%c%d\n", Best[i].b1 ? "" : "~", '0' + Best[i].d1, Best[i].a1,
                                        Best[i].b2 ? "" : "~", '0' + Best[i].d2, Best[i].a2);
}
