// Toggle systems with read-once conjunctive guards (HANDOFF.md section 16).  Bits 0..k-1; bit i
// may toggle iff all literals of its guard hold.  Read-once: every literal (j, v) occurs in at most
// one guard (fanout F: at most F guards).  Score: eccentricity of 0^k (longest shortest path to
// any state).  Simulated annealing over guard systems.
// Usage: ./readonce <k> <F> <seconds> <seed> [w]   (w: start from the window-2 chain)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
int k, F, N;
int need1[16], need0[16];            // guard of bit i: bitmasks of literals required 1 / 0
int *dist, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
int ecc(int *n1, int *n0, int *far) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, mx = 0; queue[t++] = 0; dist[0] = 0; *far = 0;
  while (h < t) { int u = queue[h++];
    for (int i = 0; i < k; i++) if ((u & n1[i]) == n1[i] && (u & n0[i]) == 0) {
      int w = u ^ (1 << i);
      if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; if (dist[w] > mx) { mx = dist[w]; *far = w; } } } }
  return mx;
}
int ok(int *n1, int *n0) {           // fanout constraint
  for (int j = 0; j < k; j++) { int c1 = 0, c0 = 0;
    for (int i = 0; i < k; i++) { c1 += (n1[i] >> j) & 1; c0 += (n0[i] >> j) & 1; }
    if (c1 > F || c0 > F) return 0; }
  for (int i = 0; i < k; i++) if (((n1[i] | n0[i]) >> i) & 1) return 0;
  return 1;
}
int main(int argc, char **argv) {
  k = atoi(argv[1]); F = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL; N = 1 << k;
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N);
  int a1[16], a0[16], b1[16], b0[16], B1[16], B0[16], far, best = -1;
  memset(a1, 0, sizeof a1); memset(a0, 0, sizeof a0);
  if (argc > 5) for (int i = 1; i < k; i++) { a1[i] |= 1 << (i - 1); if (i >= 2) a0[i] |= 1 << (i - 2); }
  int sc = ecc(a1, a0, &far); best = sc; memcpy(B1, a1, sizeof a1); memcpy(B0, a0, sizeof a0); clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 2.0 * pow(0.05, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(b1, a1, sizeof a1); memcpy(b0, a0, sizeof a0);
    int i = rnd() % k, j = rnd() % k, r = rnd() % 3;
    if (r == 0) b1[i] ^= 1 << j; else if (r == 1) b0[i] ^= 1 << j; else { b1[i] &= ~(1 << j); b0[i] &= ~(1 << j); }
    if (!ok(b1, b0)) continue;
    int s2 = ecc(b1, b0, &far);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(a1, b1, sizeof a1); memcpy(a0, b0, sizeof a0); sc = s2;
      if (sc > best) { best = sc; memcpy(B1, a1, sizeof a1); memcpy(B0, a0, sizeof a0); } }
    if (++it % 20000 == 0 && sc < best - 2) { memcpy(a1, B1, sizeof a1); memcpy(a0, B0, sizeof a0); sc = best; }
  }
  printf("k=%d F=%d best=%d  guards:", k, F, best);
  for (int i = 0; i < k; i++) { printf(" b%d[", i);
    for (int j = 0; j < k; j++) { if ((B1[i] >> j) & 1) printf("+%d", j); if ((B0[i] >> j) & 1) printf("-%d", j); } printf("]"); }
  printf("\n");
}
