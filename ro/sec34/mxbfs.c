/* Generic MX BFS.  Input (stdin):
   k
   for each token: ns  then ns lines: "nsucc s1 s2 ..."   (state indices local)
   ntw  then ntw lines "t s u v"  (twin pairs)
   for each token: nstart  starts...
   Output: max finite distance from the start set, the argmax configuration, number reached.
   Configurations are mixed-radix encoded; visited array of int32 distances. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MK 40
#define MS 8
int k, ns[MK], nsu[MK][MS], su[MK][MS][MS], twt[MK][MS], tws[MK][MS], nst[MK], st[MK][MS];
uint64_t rad[MK + 1];
int main(void) {
  if (scanf("%d", &k) != 1) return 1;
  for (int t = 0; t < k; t++) {
    scanf("%d", &ns[t]);
    for (int s = 0; s < ns[t]; s++) { scanf("%d", &nsu[t][s]); for (int j = 0; j < nsu[t][s]; j++) scanf("%d", &su[t][s][j]); twt[t][s] = -1; }
  }
  int ntw; scanf("%d", &ntw);
  for (int i = 0; i < ntw; i++) { int t, s, u, v; scanf("%d %d %d %d", &t, &s, &u, &v); twt[t][s] = u; tws[t][s] = v; twt[u][v] = t; tws[u][v] = s; }
  for (int t = 0; t < k; t++) { scanf("%d", &nst[t]); for (int j = 0; j < nst[t]; j++) scanf("%d", &st[t][j]); }
  rad[0] = 1; for (int t = 0; t < k; t++) rad[t + 1] = rad[t] * ns[t];
  uint64_t N = rad[k];
  if (N > 400000000ULL) { fprintf(stderr, "too big %llu\n", (unsigned long long)N); return 2; }
  int16_t *dist = malloc(N * sizeof(int16_t)); memset(dist, 0xff, N * sizeof(int16_t));
  uint32_t *q = malloc(N * sizeof(uint32_t)); uint64_t qh = 0, qt = 0;
  int P[MK];
  /* enumerate start combos */
  int idx[MK]; memset(idx, 0, sizeof idx);
  for (;;) {
    int ok = 1; uint64_t c = 0;
    for (int t = 0; t < k; t++) { P[t] = st[t][idx[t]]; c += P[t] * rad[t]; }
    for (int t = 0; t < k && ok; t++) if (twt[t][P[t]] >= 0 && P[twt[t][P[t]]] == tws[t][P[t]]) ok = 0;
    if (ok && dist[c] < 0) { dist[c] = 0; q[qt++] = (uint32_t)c; }
    int t = 0; while (t < k && ++idx[t] == nst[t]) { idx[t] = 0; t++; }
    if (t == k) break;
  }
  int mx = 0; uint64_t arg = qt ? q[0] : 0;
  while (qh < qt) {
    uint64_t c = q[qh++]; uint64_t x = c;
    for (int t = 0; t < k; t++) { P[t] = x % ns[t]; x /= ns[t]; }
    int d = dist[c];
    if (d > mx) { mx = d; arg = c; }
    for (int t = 0; t < k; t++) for (int j = 0; j < nsu[t][P[t]]; j++) {
      int s2 = su[t][P[t]][j];
      if (twt[t][s2] >= 0 && P[twt[t][s2]] == tws[t][s2]) continue;
      uint64_t c2 = c + ((int64_t)s2 - P[t]) * rad[t];
      if (dist[c2] < 0) { dist[c2] = d + 1; q[qt++] = (uint32_t)c2; }
    }
  }
  printf("%d %llu", mx, (unsigned long long)qt);
  uint64_t x = arg; for (int t = 0; t < k; t++) { printf(" %d", (int)(x % ns[t])); x /= ns[t]; }
  printf("\n");
  return 0;
}
