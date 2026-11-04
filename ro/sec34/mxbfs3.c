/* MX BFS from exact start to exact goal; same input as mxbfs plus a goal line (k state indices). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MK 40
#define MS 8
int k, ns[MK], nsu[MK][MS], su[MK][MS][MS], twt[MK][MS], tws[MK][MS], nst[MK], st[MK][MS], gl[MK];
uint64_t rad[MK + 1];
int main(void) {
  scanf("%d", &k);
  for (int t = 0; t < k; t++) { scanf("%d", &ns[t]);
    for (int s = 0; s < ns[t]; s++) { scanf("%d", &nsu[t][s]); for (int j = 0; j < nsu[t][s]; j++) scanf("%d", &su[t][s][j]); twt[t][s] = -1; } }
  int ntw; scanf("%d", &ntw);
  for (int i = 0; i < ntw; i++) { int t, s, u, v; scanf("%d %d %d %d", &t, &s, &u, &v); twt[t][s] = u; tws[t][s] = v; twt[u][v] = t; tws[u][v] = s; }
  for (int t = 0; t < k; t++) { scanf("%d", &nst[t]); for (int j = 0; j < nst[t]; j++) scanf("%d", &st[t][j]); }
  for (int t = 0; t < k; t++) scanf("%d", &gl[t]);
  rad[0] = 1; for (int t = 0; t < k; t++) rad[t + 1] = rad[t] * ns[t];
  uint64_t N = rad[k], G = 0; for (int t = 0; t < k; t++) G += gl[t] * rad[t];
  int16_t *dist = malloc(N * 2); uint32_t *par = malloc(N * 4); memset(dist, 0xff, N * 2); uint32_t *q = malloc(N * 4); uint64_t qh = 0, qt = 0;
  int P[MK], idx[MK]; memset(idx, 0, sizeof idx);
  for (;;) { int ok = 1; uint64_t c = 0;
    for (int t = 0; t < k; t++) { P[t] = st[t][idx[t]]; c += P[t] * rad[t]; }
    for (int t = 0; t < k && ok; t++) if (twt[t][P[t]] >= 0 && P[twt[t][P[t]]] == tws[t][P[t]]) ok = 0;
    if (ok && dist[c] < 0) { dist[c] = 0; par[c] = 0xffffffffu; q[qt++] = c; }
    int t = 0; while (t < k && ++idx[t] == nst[t]) { idx[t] = 0; t++; } if (t == k) break; }
  while (qh < qt) { uint64_t c = q[qh++], x = c; if (c == G) { printf("%d\n", dist[c]); uint64_t v = c; while (v != 0xffffffffu) { uint64_t y = v; for (int t = 0; t < k; t++) { printf("%d ", (int)(y % ns[t])); y /= ns[t]; } printf("\n"); v = par[v]; } return 0; }
    for (int t = 0; t < k; t++) { P[t] = x % ns[t]; x /= ns[t]; }
    for (int t = 0; t < k; t++) for (int j = 0; j < nsu[t][P[t]]; j++) { int s2 = su[t][P[t]][j];
      if (twt[t][s2] >= 0 && P[twt[t][s2]] == tws[t][s2]) continue;
      uint64_t c2 = c + ((int64_t)s2 - P[t]) * rad[t]; if (dist[c2] < 0) { dist[c2] = dist[c] + 1; par[c2] = c; q[qt++] = c2; } } }
  printf("-1\n"); return 0;
}
