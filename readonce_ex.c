// Exhaustive check of the read-once conjecture (HANDOFF.md section 16): over all toggle systems on
// k bits where every literal (j, v) is read by at most one other bit, the eccentricity of 0^k is at
// most k^2 - k + 1.  Each of the 2k literals picks a reader in {none} + (bits != j).
// Usage: ./readonce_ex <k> [worker W of P]   (split on the first two literals' choices)
#include <stdio.h>
#include <stdlib.h>
int k, N, W = 0, P = 1, combo = 0, n1[16], n0[16], reader[32], dist[1 << 12], queue[1 << 12], best = -1; long cnt = 0;
int ecc(void) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, mx = 0; queue[t++] = 0; dist[0] = 0;
  while (h < t) { int u = queue[h++];
    for (int i = 0; i < k; i++) if ((u & n1[i]) == n1[i] && (u & n0[i]) == 0) {
      int w = u ^ (1 << i); if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; if (dist[w] > mx) mx = dist[w]; } } }
  return mx;
}
void rec(int l) {
  if (l == 2 && combo++ % P != W) return;
  if (l == 2 * k) { cnt++; int e = ecc(); if (e > best) { best = e;
      printf("ecc %d:", e); for (int i = 0; i < k; i++) { printf(" b%d[", i);
        for (int j = 0; j < k; j++) { if ((n1[i] >> j) & 1) printf("+%d", j); if ((n0[i] >> j) & 1) printf("-%d", j); } printf("]"); }
      printf("\n"); fflush(stdout); } return; }
  int j = l / 2, v = l % 2;
  rec(l + 1);
  for (int i = 0; i < k; i++) if (i != j) {
    if (v) n1[i] |= 1 << j; else n0[i] |= 1 << j;
    rec(l + 1);
    if (v) n1[i] &= ~(1 << j); else n0[i] &= ~(1 << j); }
}
int main(int argc, char **argv) { k = atoi(argv[1]); N = 1 << k; if (argc > 3) { W = atoi(argv[2]); P = atoi(argv[3]); } rec(0);
  printf("k=%d systems=%ld max ecc=%d  (k^2-k+1 = %d)\n", k, cnt, best, k * k - k + 1); }
