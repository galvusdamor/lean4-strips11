// Annealing for long shortest plans at fixed n, seeded with an action list (HANDOFF.md section 16).
// Score: eccentricity of 0^n (longest shortest plan to any reachable state), tie-broken by the
// summed distances.  Seed actions on stdin, one per line: "pv pb ev eb".
// Usage: ./eccs <n> <seconds> <seed> < seed_actions
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXA 200
typedef struct { int pv, pb, ev, eb; } Act;
int n, N; int *dist, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) {
  a->pv = rnd() % n; a->pb = rnd() & 1;
  if (rnd() % 10 == 0) { a->ev = a->pv; a->eb = !a->pb; return; }
  do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1;
}
double ev(Act *Y, int my, int *far) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, mx = 0; double sum = 0; queue[t++] = 0; dist[0] = 0; *far = 0;
  while (h < t) { int u = queue[h++]; sum += dist[u];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pb) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; if (dist[v] > mx) { mx = dist[v]; *far = v; } } } }
  return mx + sum / ((double)N * 4 * n * n);
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; N = 1 << n;
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N);
  Act A[MAXA], B[MAXA], Best[MAXA]; int m = 0, mb, mbest, far;
  while (m < MAXA && scanf("%d %d %d %d", &A[m].pv, &A[m].pb, &A[m].ev, &A[m].eb) == 4) m++;
  double sc = ev(A, m, &far), best = sc, init = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m;
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 1.5 * pow(0.02, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(B, A, sizeof(Act) * m); mb = m; int r = rnd() % 4;
    if (r == 0 && mb < MAXA) randAct(&B[mb++]);
    else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
    else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else if (rnd() & 1) B[k].pb ^= 1; else B[k].eb ^= 1; }
    double s2 = ev(B, mb, &far);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2;
      if (sc > best) { best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; } }
    if (++it % 100000 == 0 && sc < best - 3) { memcpy(A, Best, sizeof(Act) * mbest); m = mbest; sc = best; }
  }
  ev(Best, mbest, &far);
  printf("n=%d seed_len=%d best=%d actions=%d far=", n, (int)init, (int)best, mbest);
  for (int v = n - 1; v >= 0; v--) putchar('0' + ((far >> v) & 1));
  printf("\nactions:"); for (int k = 0; k < mbest; k++) printf(" %s%d->%s%d", Best[k].pb ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
  printf("\n");
}
