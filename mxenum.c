// Exhaustive enumeration of translation-invariant MX templates on a fixed token digraph
// (HANDOFF.md section 16).  Every token is the undirected path 0 - 1 - ... - (m-1) (or the
// directed cycle with flag c).  A pairing (s, d, s') twins state s of token i with state s' of
// token i+d (d = 1..D); each template state is in at most one pairing.  Every token starts at
// state 0 except where a pairing's s_I side says otherwise (side bit per pairing: which of the two
// states is the s_I literal; the s_I literal is a start option).  Goal: top token at m-1, all
// others at 0.  Prints templates whose L(K) is largest and the sequence L(3..K).
// Usage: ./mxenum <m> <D> <K> [c]      (enumerate; c = directed cycles)
//        ./mxenum <m> <D> <K> p|c s:d:s':side ...   (evaluate one template, path or cycle)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int m, D, K, cyc;
int pd[8], ps[8], side[8], up[8];
int *dist, *queue, pw[12];
int L(int k) {
  int N = pw[k], partner[96], sI[96];
  for (int g = 0; g < k * m; g++) { partner[g] = -1; sI[g] = 0; }
  for (int i = 0; i < k; i++) for (int s = 0; s < m; s++) if (pd[s] && i + pd[s] < k) {
    int g = i * m + s, h = (i + pd[s]) * m + ps[s];
    partner[g] = h; partner[h] = g; sI[g] = side[s]; sI[h] = !side[s]; }
  for (int g = 0; g < k * m; g++) if (partner[g] < 0) sI[g] = g % m == 0;
  int goal = (m - 1) * pw[k - 1];
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, cnt[12], opt[12][8], idx[12] = {0};
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (sI[a * m + s]) opt[a][cnt[a]++] = s;
    if (!cnt[a]) return -1; }
  while (1) {
    int c = 0; for (int a = 0; a < k; a++) c += opt[a][idx[a]] * pw[a];
    if (dist[c] < 0) { dist[c] = 0; queue[t++] = c; }
    int a = 0; while (a < k && ++idx[a] == cnt[a]) idx[a++] = 0;
    if (a == k) break;
  }
  int pos[12];
  while (h < t) { int u = queue[h++];
    if (u == goal) return dist[u];
    for (int a = 0, x = u; a < k; a++, x /= m) pos[a] = x % m;
    for (int a = 0; a < k; a++) for (int dd = -1; dd <= 1; dd += 2) {
      int s2 = pos[a] + dd;
      if (cyc) { if (dd < 0) continue; s2 %= m; } else if (s2 < 0 || s2 >= m) continue;
      int p = partner[a * m + s2];
      if (p >= 0 && pos[p / m] == p % m) continue;
      int w = u + (s2 - pos[a]) * pw[a];
      if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } }
  return -1;
}
long cntT = 0; int best = -1;
void report() {
  cntT++;
  int a = L(K); if (a < 0) return;
  int b = L(K - 1); if (b < 0) return;
  int c = L(K - 2); if (c < 0) return;
  int conv = a - 2 * b + c;
  if (a > best || conv > 0) {
    if (a > best) best = a;
    printf("L(3..%d) =", K); for (int k = 3; k <= K; k++) printf(" %d", L(k));
    printf("  pairs:"); for (int s = 0; s < m; s++) if (pd[s]) printf(" %d-(+%d)%d%s", s, pd[s], ps[s], side[s] ? "*" : "");
    printf("\n"); fflush(stdout);
  }
}
void rec(int s) {   // decide the pairing role of template state s
  if (s == m) { report(); return; }
  if (up[s] >= 0) { rec(s + 1); return; }      // already the lower end... (s' of some pairing)
  rec(s + 1);                                   // unpaired
  for (int s2 = 0; s2 < m; s2++) if (s2 != s && up[s2] < 0 && !pd[s2]) {
    for (int d = 1; d <= D; d++) for (int sd = 0; sd < 2; sd++) {
      pd[s] = d; ps[s] = s2; side[s] = sd; up[s2] = s;
      rec(s + 1);
      pd[s] = 0; up[s2] = -1; } }
}
int main(int argc, char **argv) {
  m = atoi(argv[1]); D = atoi(argv[2]); K = atoi(argv[3]); cyc = argc > 4 && argv[4][0] == 'c';
  pw[0] = 1; for (int a = 1; a <= K; a++) pw[a] = pw[a - 1] * m;
  dist = malloc(4 * pw[K]); queue = malloc(4 * pw[K]);
  memset(pd, 0, sizeof pd); for (int s = 0; s < m; s++) up[s] = -1;
  if (argc > 5) {
    for (int i = 5; i < argc; i++) { int s, d, s2, sd; sscanf(argv[i], "%d:%d:%d:%d", &s, &d, &s2, &sd);
      pd[s] = d; ps[s] = s2; side[s] = sd; up[s2] = s; }
    printf("L(1..%d) =", K); for (int k = 1; k <= K; k++) { printf(" %d", L(k)); fflush(stdout); } printf("\n");
    return 0;
  }
  rec(0);
  fprintf(stderr, "templates: %ld, best L(K) = %d\n", cntT, best);
}
