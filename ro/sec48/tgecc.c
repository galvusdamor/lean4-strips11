// TG eccentricity over goals of a given size, from start state sI (sources: all P0 <= sI).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, A; int pv[400], pb[400], ev[400], eb[400];
int *dist, *q; int pow3[16];
int main(int argc, char **argv) {
  // input: n A ; then A lines "pv pb ev eb" ; then sI bitmask ; then c
  if (scanf("%d %d", &n, &A) != 2) return 1;
  for (int i = 0; i < A; i++) scanf("%d %d %d %d", &pv[i], &pb[i], &ev[i], &eb[i]);
  int sI; scanf("%d", &sI); int c; scanf("%d", &c);
  pow3[0] = 1; for (int i = 1; i <= n; i++) pow3[i] = pow3[i-1]*3;
  int N = pow3[n];
  dist = malloc(sizeof(int)*N); q = malloc(sizeof(int)*N);
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0;
  // decode/encode: digit i = 0 (var i false), 1 (unset), 2 (true)  [careful with convention]
  // we use: 0 = none, 1 = false, 2 = true
  for (int mask = 0; mask < (1 << n); mask++) {
    int code = 0;
    for (int v = 0; v < n; v++) { int d = ((mask>>v)&1) ? (((sI>>v)&1) ? 2 : 1) : 0; code += d*pow3[v]; }
    if (dist[code] < 0) { dist[code] = 0; q[t++] = code; }
  }
  int dig[16];
  while (h < t) {
    int code = q[h++];
    int x = code; for (int v = 0; v < n; v++) { dig[v] = x % 3; x /= 3; }
    for (int i = 0; i < A; i++) {
      int p = dig[pv[i]];
      int want = pb[i] ? 2 : 1;
      if (p != want) continue;
      // MOVE
      {
        int ncode = code;
        if (ev[i] == pv[i]) { ncode = code + ((eb[i]?2:1) - p)*pow3[ev[i]]; }
        else {
          int e = dig[ev[i]];
          if (e == 0) { ncode = code - p*pow3[pv[i]] + (eb[i]?2:1)*pow3[ev[i]]; }
        }
        if (ncode != code && dist[ncode] < 0) { dist[ncode] = dist[code]+1; q[t++] = ncode; }
      }
      // SPLIT
      if (ev[i] != pv[i] && dig[ev[i]] == 0) {
        int ncode = code + (eb[i]?2:1)*pow3[ev[i]];
        if (dist[ncode] < 0) { dist[ncode] = dist[code]+1; q[t++] = ncode; }
      }
    }
  }
  int *bestc = calloc(n+2, sizeof(int));
  for (int code = 0; code < N; code++) {
    if (dist[code] < 0) continue;
    int x = code, tok = 0; for (int v = 0; v < n; v++) { if (x%3) tok++; x /= 3; }
    if (dist[code] > bestc[tok]) bestc[tok] = dist[code];
  }
  printf("n=%d reachable=%d ecc:", n, t);
  int overall = 0;
  for (int ex = 0; ex <= n; ex++) { printf(" %d", bestc[ex]); if (bestc[ex] > overall) overall = bestc[ex]; }
  printf("   overall=%d\n", overall);
  if (c < 0) return 0;
  return 0;
}
