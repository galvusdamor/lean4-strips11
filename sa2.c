// STRIPS-1-1, start 0^n, maximise eccentricity (longest shortest plan to a full goal state).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXA 256
typedef struct { int pv, pp, ev, eb; } Act;
int n, N; Act A[MAXA], B[MAXA], Best[MAXA]; int m, mb, mbest;
int *dist, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) { a->pv = rnd() % n; a->pp = rnd() & 1; do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1; }
long long ev(Act *Y, int my, int *far) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = 0; dist[0] = 0; long long sum = 0; int mx = 0;
  while (h < t) { int u = queue[h++]; sum += dist[u];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pp) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; if (dist[v] > mx) { mx = dist[v]; *far = v; } } } }
  return (long long)mx * 100000 + sum * 100000 / ((long long)N * 4 * n * n);
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; for (int i = 0; i < 50; i++) rnd();
  N = 1 << n; dist = malloc(4 * N); queue = malloc(4 * N);
  clock_t c0 = clock(); int far; long long bestsc = -1; 
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {   // restarts
    m = 2 * n; for (int i = 0; i < m; i++) randAct(&A[i]);
    long long sc = ev(A, m, &far);
    for (long it = 0; it < 200000; it++) {
      double T = 150000.0 * (1.0 - it / 200000.0) + 1;
      memcpy(B, A, sizeof(Act) * m); mb = m; int r = rnd() % 4;
      if (r == 0 && mb < MAXA) randAct(&B[mb++]);
      else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
      else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else { if (rnd() & 1) B[k].pp ^= 1; else B[k].eb ^= 1; } }
      long long s2 = ev(B, mb, &far);
      if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2;
        if (sc > bestsc) { bestsc = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; } }
    }
  }
  ev(Best, mbest, &far);
  printf("n=%d longest=%lld actions=%d far=", n, bestsc / 100000, mbest);
  for (int v = n - 1; v >= 0; v--) putchar('0' + ((far >> v) & 1)); printf("\n");
  for (int k = 0; k < mbest; k++) printf("  %s%d -> %s%d\n", Best[k].pp ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
}
