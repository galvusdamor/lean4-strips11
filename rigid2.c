// Rigid two-ring carousels (HANDOFF.md section 24), exhaustively.  N variables; ring A visits them
// in the order 0, 1, .., N-1, ring B in the order of a permutation pi (pi[0] = 0 w.l.o.g.).
// k A-tokens and k B-tokens on distinct variables; a configuration is *isolated* iff the A- and
// B-occupied variables alternate both in the A order and in the B order (two-ring isolation,
// all cells twinned).  A-tokens step along A, B-tokens along B, staying isolated.
// For every pi: all-pairs BFS over isolated configurations; prints the largest distance, in moves
// and in laps per token (distance / (2kN)), and the worst pi.
// Usage: ./rigid2 <N> <k>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N, k, pi[16], posB[16], nconf; int conf[200000][2]; // A mask, B mask
int alt(int A, int B, int *order) {   // occupied sets alternate along the cyclic order
  int last = -1, first = -1, cnt = 0;
  for (int i = 0; i < N; i++) { int v = order[i], c = (A >> v) & 1 ? 0 : (B >> v) & 1 ? 1 : -1;
    if (c < 0) continue; if (first < 0) first = c; else if (c == last) return 0; last = c; cnt++; }
  return cnt == 0 || first != last;
}
int idA[16];
int find(int A, int B) { int lo = 0, hi = nconf - 1;   // conf sorted by (A, B)
  while (lo <= hi) { int mid = (lo + hi) / 2; long key = (long)conf[mid][0] << 16 | conf[mid][1], q = (long)A << 16 | B;
    if (key == q) return mid; if (key < q) lo = mid + 1; else hi = mid - 1; } return -1; }
int *adj, *deg, *dist, *queue;
int main(int argc, char **argv) {
  N = atoi(argv[1]); k = atoi(argv[2]);
  for (int i = 0; i < N; i++) idA[i] = i;
  for (int i = 0; i < N; i++) pi[i] = i;
  long best = -1; int bestpi[16];
  adj = malloc(sizeof(int) * 200000 * 2 * 8); deg = malloc(sizeof(int) * 200000);
  dist = malloc(sizeof(int) * 200000); queue = malloc(sizeof(int) * 200000);
  long nperm = 0;
  while (1) {
    // pi[1..N-1] permutations in lexicographic order
    for (int i = 0; i < N; i++) posB[pi[i]] = i;
    nconf = 0;
    for (int A = 0; A < (1 << N); A++) if (__builtin_popcount(A) == k)
      for (int B = 0; B < (1 << N); B++) if (__builtin_popcount(B) == k && !(A & B))
        if (alt(A, B, idA) && alt(A, B, pi)) { conf[nconf][0] = A; conf[nconf][1] = B; nconf++; }
    for (int c = 0; c < nconf; c++) { int A = conf[c][0], B = conf[c][1]; deg[c] = 0;
      for (int v = 0; v < N; v++) {
        if ((A >> v) & 1) { int w = (v + 1) % N; if (!(((A | B) >> w) & 1)) { int d = find((A & ~(1 << v)) | (1 << w), B); if (d >= 0) adj[c * 16 + deg[c]++] = d; } }
        if ((B >> v) & 1) { int w = pi[(posB[v] + 1) % N]; if (!(((A | B) >> w) & 1)) { int d = find(A, (B & ~(1 << v)) | (1 << w)); if (d >= 0) adj[c * 16 + deg[c]++] = d; } } } }
    long mx = 0;
    for (int s = 0; s < nconf; s++) {
      for (int c = 0; c < nconf; c++) dist[c] = -1;
      int h = 0, t = 0; dist[s] = 0; queue[t++] = s;
      while (h < t) { int u = queue[h++]; if (dist[u] > mx) mx = dist[u];
        for (int e = 0; e < deg[u]; e++) { int w = adj[u * 16 + e]; if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } } }
    if (mx > best) { best = mx; memcpy(bestpi, pi, sizeof pi); }
    nperm++;
    int i = N - 2; while (i >= 1 && pi[i] > pi[i + 1]) i--;
    if (i < 1) break;
    int j = N - 1; while (pi[j] < pi[i]) j--;
    int tmp = pi[i]; pi[i] = pi[j]; pi[j] = tmp;
    for (int a = i + 1, b = N - 1; a < b; a++, b--) { tmp = pi[a]; pi[a] = pi[b]; pi[b] = tmp; }
  }
  printf("N=%d k=%d perms=%ld  max distance %ld = %.3f laps per token   worst B order:", N, k, nperm, best, best / (2.0 * k * N));
  for (int i = 0; i < N; i++) printf(" %d", bestpi[i]); printf("\n");
}
