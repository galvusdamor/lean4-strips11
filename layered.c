// Layered read-once toggle systems (HANDOFF.md section 16).  Bits (l, a), l = 0..d-1, a = 0..w-1.
// Bit (l, a) for l >= 1 has guard  b(l-1, a) = 1  and  b(l-1, a+o mod w) = 0  (offset o != 0); each
// literal is read exactly once.  Prints the eccentricity of 0^k.
// Usage: ./layered <w> <dmax> <o>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  int w = atoi(argv[1]), dmax = atoi(argv[2]), o = atoi(argv[3]);
  for (int d = 1; d <= dmax && w * d <= 24; d++) {
    int k = w * d, N = 1 << k, n1[32] = {0}, n0[32] = {0};
    for (int l = 1; l < d; l++) for (int a = 0; a < w; a++) {
      n1[l * w + a] |= 1 << ((l - 1) * w + a); n0[l * w + a] |= 1 << ((l - 1) * w + (a + o) % w); }
    int *dist = malloc(4 * N), *q = malloc(4 * N), h = 0, t = 0, mx = 0;
    for (int i = 0; i < N; i++) dist[i] = -1;
    q[t++] = 0; dist[0] = 0;
    while (h < t) { int u = q[h++];
      for (int i = 0; i < k; i++) if ((u & n1[i]) == n1[i] && (u & n0[i]) == 0) {
        int v = u ^ (1 << i); if (dist[v] < 0) { dist[v] = dist[u] + 1; q[t++] = v; if (dist[v] > mx) mx = dist[v]; } } }
    printf("w=%d d=%d k=%d ecc=%d\n", w, d, k, mx); fflush(stdout); free(dist); free(q);
  }
}
