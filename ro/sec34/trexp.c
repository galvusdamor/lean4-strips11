/* Trace explorer: fixed walks, strict alternation with given first users.
 stdin: k ; S (global states) ; owner[S] ; twin[S] (-1 none) ;
 for each token: len w_0..w_{len-1} ; first[S] (first user token for the lock of state s, -1 if none/unused; only read for s<twin[s]) ;
 nq ; nq lines of k entries (state id or -1) = configurations to detect.
 out: endreachable hits(bitmask) nstates */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MK 16
#define MS 128
#define ML 64
int k, S, own[MS], tw[MS], len[MK], w[MK][ML], first[MS], nq, q[16][MK];
int cnt[MK][ML][MS / 1];  /* not used */
static unsigned char pc[MK][ML][MS]; /* prefix visit counts of state s by token t up to index i (inclusive) */
int main(void) {
  scanf("%d %d", &k, &S);
  for (int s = 0; s < S; s++) scanf("%d", &own[s]);
  for (int s = 0; s < S; s++) scanf("%d", &tw[s]);
  for (int t = 0; t < k; t++) { scanf("%d", &len[t]); for (int i = 0; i < len[t]; i++) scanf("%d", &w[t][i]); }
  for (int s = 0; s < S; s++) scanf("%d", &first[s]);
  scanf("%d", &nq); for (int j = 0; j < nq; j++) for (int t = 0; t < k; t++) scanf("%d", &q[j][t]);
  for (int t = 0; t < k; t++) for (int i = 0; i < len[t]; i++) for (int s = 0; s < S; s++)
    pc[t][i][s] = (i ? pc[t][i - 1][s] : 0) + (w[t][i] == s);
  uint64_t rad[MK + 1]; rad[0] = 1; for (int t = 0; t < k; t++) rad[t + 1] = rad[t] * len[t];
  uint64_t N = rad[k];
  uint8_t *vis = calloc((N + 7) / 8, 1); uint32_t *Q = malloc(N * sizeof(uint32_t));
  uint64_t h = 0, tl = 0; Q[tl++] = 0; vis[0] |= 1;
  int hits = 0, I[MK];
  while (h < tl) {
    uint64_t c = Q[h++], x = c;
    for (int t = 0; t < k; t++) { I[t] = x % len[t]; x /= len[t]; }
    for (int j = 0; j < nq; j++) { int ok = 1; for (int t = 0; t < k && ok; t++) if (q[j][t] >= 0 && w[t][I[t]] != q[j][t]) ok = 0; if (ok) hits |= 1 << j; }
    for (int t = 0; t < k; t++) {
      if (I[t] + 1 >= len[t]) continue;
      int s = w[t][I[t] + 1], o = tw[s];
      if (o >= 0) {
        int u = own[o];
        if (w[u][I[u]] == o) continue;
        int ct = pc[t][I[t]][s], cu = pc[u][I[u]][o];
        int lo = s < o ? s : o; int f = first[lo];
        /* t's turn iff (f==t && ct==cu) || (f==u && cu==ct+1) */
        if (!((f == t && ct == cu) || (f == u && cu == ct + 1))) continue;
      }
      uint64_t c2 = c + rad[t];
      if (!(vis[c2 >> 3] & (1 << (c2 & 7)))) { vis[c2 >> 3] |= 1 << (c2 & 7); Q[tl++] = c2; }
    }
  }
  uint64_t end = 0; for (int t = 0; t < k; t++) end += (uint64_t)(len[t] - 1) * rad[t];
  printf("%d %d %llu\n", (vis[end >> 3] >> (end & 7)) & 1, hits, (unsigned long long)tl);
  return 0;
}
