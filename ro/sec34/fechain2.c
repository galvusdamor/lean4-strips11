// FE-MX adversary (HANDOFF §33): every token is a figure-eight on 4 states
// 0=P0 -> 1=P1 -> {2=c, 3=d} -> 0.  Anneal twin matching, s_I sides and goals to maximise the
// shortest run (BFS with start options).  Reports best length and max visits of a state.
// Usage: ./fesearch <k> <seconds> <seed>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define M 4
#define MAXK 11
int k, N; int pw[MAXK + 1];
int arcs[M][2] = {{1, -1}, {2, 3}, {0, -1}, {0, -1}};
typedef struct { int partner[MAXK * M]; int sI[MAXK * M]; int goal[MAXK]; } Inst;
int *dist, *par, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
int goalc;
int solve(Inst *I) {
  memset(dist, -1, sizeof(int) * N);
  int opt[MAXK][M], cnt[MAXK];
  for (int a = 0; a < k; a++) { cnt[a] = 0;
    for (int s = 0; s < M; s++) if (I->sI[a * M + s]) opt[a][cnt[a]++] = s;
    if (!cnt[a]) return -1; }
  int h = 0, t = 0, idx[MAXK] = {0};
  while (1) { int c = 0, ok = 1, pos[MAXK];
    for (int a = 0; a < k; a++) { pos[a] = opt[a][idx[a]]; c += pos[a] * pw[a]; }
    for (int a = 0; a < k && ok; a++) { int o = I->partner[a * M + pos[a]];
      if (o >= 0 && pos[o / M] == o % M) ok = 0; }
    if (ok && dist[c] < 0) { dist[c] = 0; par[c] = -1; queue[t++] = c; }
    int a = 0; while (a < k && ++idx[a] == cnt[a]) idx[a++] = 0;
    if (a == k) break; }
  goalc = 0; for (int a = 0; a < k; a++) goalc += I->goal[a] * pw[a];
  int pos[MAXK];
  while (h < t) { int u = queue[h++];
    if (u == goalc) return dist[u];
    for (int a = 0, x = u; a < k; a++, x /= M) pos[a] = x % M;
    for (int a = 0; a < k; a++) for (int j = 0; j < 2; j++) { int s2 = arcs[pos[a]][j]; if (s2 < 0) continue;
      int o = I->partner[a * M + s2]; if (o >= 0 && pos[o / M] == o % M) continue;
      int v = u + (s2 - pos[a]) * pw[a];
      if (dist[v] < 0) { dist[v] = dist[u] + 1; par[v] = u; queue[t++] = v; } } }
  return -1;
}
int maxvisits(Inst *I) {  // along the BFS run to goal
  int cnt[MAXK * M]; memset(cnt, 0, sizeof cnt); int v = goalc, best = 0;
  while (par[v] >= 0) { int u = par[v];
    for (int a = 0; a < k; a++) { int s = (v / pw[a]) % M, s0 = (u / pw[a]) % M;
      if (s != s0) { int c = ++cnt[a * M + s]; if (c > best) best = c; } }
    v = u; }
  return best;
}

int chainlen(Inst *I, int *rep) {  // longest vacancy chain along the BFS run to goal
  int path[4096], L = 0, v = goalc;
  while (v >= 0) { path[L++] = v; v = par[v]; }
  for (int i = 0; i < L / 2; i++) { int t = path[i]; path[i] = path[L - 1 - i]; path[L - 1 - i] = t; }
  int mt[4096], ma[4096], mb[4096], n = L - 1;
  for (int i = 0; i < n; i++) for (int a = 0; a < k; a++) {
    int s0 = (path[i] / pw[a]) % M, s1 = (path[i + 1] / pw[a]) % M;
    if (s0 != s1) { mt[i] = a; ma[i] = s0; mb[i] = s1; } }
  int cause[4096], haspred[4096];
  for (int i = 0; i < n; i++) { cause[i] = -1; haspred[i] = 0; }
  for (int i = 0; i < n; i++) {
    int ret = 0; for (int j = i + 1; j < n; j++) if (mt[j] == mt[i] && mb[j] == ma[i]) { ret = 1; break; }
    if (!ret) continue;
    int o = I->partner[mt[i] * M + ma[i]]; if (o < 0) continue;
    for (int j = i + 1; j < n; j++) if (mt[j] == o / M && mb[j] == o % M) { cause[i] = j; haspred[j] = 1; break; }
  }
  int best = 0; *rep = 0;
  for (int i = 0; i < n; i++) { if (haspred[i]) continue;
    int len = 0, seen[MAXK * M]; memset(seen, 0, sizeof seen);
    for (int j = i; j >= 0; j = cause[j]) { len++; int sl = mt[j] * M + ma[j]; if (seen[sl]) (*rep)++; seen[sl] = 1; }
    if (len > best) best = len; }
  return best;
}
void randomize(Inst *I) {
  int G = k * M; for (int g = 0; g < G; g++) I->partner[g] = -1;
  for (int g = 0; g < G; g++) { if (I->partner[g] >= 0 || rnd() % 5 == 0) continue;
    for (int tries = 0; tries < 20; tries++) { int h = rnd() % G;
      if (h / M != g / M && I->partner[h] < 0) { I->partner[g] = h; I->partner[h] = g; break; } } }
  for (int g = 0; g < G; g++) I->sI[g] = rnd() % 2;
  for (int a = 0; a < k; a++) I->goal[a] = rnd() % M;
}
void fix(Inst *I) {  // pairs: exactly one side in s_I
  for (int g = 0; g < k * M; g++) { int o = I->partner[g]; if (o > g) { if (I->sI[g] == I->sI[o]) I->sI[o] = !I->sI[g]; } }
}
void mutate(Inst *I) {
  int G = k * M, r = rnd() % 4;
  if (r == 0) { int g = rnd() % G, h = rnd() % G; if (g / M == h / M) return;
    int og = I->partner[g], oh = I->partner[h];
    if (og >= 0) I->partner[og] = -1; if (oh >= 0) I->partner[oh] = -1;
    I->partner[g] = h; I->partner[h] = g; }
  else if (r == 1) { int g = rnd() % G, o = I->partner[g]; if (o >= 0) { I->partner[o] = -1; I->partner[g] = -1; } }
  else if (r == 2) { int g = rnd() % G; I->sI[g] = !I->sI[g]; }
  else I->goal[rnd() % k] = rnd() % M;
}
int main(int argc, char **argv) {
  k = atoi(argv[1]); double secs = atof(argv[2]); X ^= atoi(argv[3]) * 2654435761ULL;
  pw[0] = 1; for (int i = 1; i <= k; i++) pw[i] = pw[i - 1] * M; N = pw[k];
  dist = malloc(sizeof(int) * N); par = malloc(sizeof(int) * N); queue = malloc(sizeof(int) * N);
  Inst cur, best, cand; int curv = -1, bestv = -1, bestvis = 0;
  clock_t t0 = clock(); double T = 3.0;
  while (curv < 0) { randomize(&cur); fix(&cur); curv = solve(&cur); } { int r; curv = 1000 * chainlen(&cur, &r) + curv; }
  best = cur; bestv = curv; bestvis = maxvisits(&cur);
  long it = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) { it++;
    cand = cur; int nm = 1 + rnd() % 3; for (int i = 0; i < nm; i++) mutate(&cand); fix(&cand);
    int v = solve(&cand); if (v < 0) continue; { int r; v = 1000 * chainlen(&cand, &r) + v; }
    double el = (double)(clock() - t0) / CLOCKS_PER_SEC; T = 3000.0 * (1 - el / secs) + 50;
    if (v >= curv || exp((v - curv) / T) > (rnd() % 10000) / 10000.0) { cur = cand; curv = v; }
    if (v > bestv) { best = cand; bestv = v; solve(&best); bestvis = maxvisits(&best); } }
  { solve(&best); int r; int c = chainlen(&best, &r); printf("longest chain %d repeated slots %d run %d\n", c, r, bestv % 1000); }
  printf("k %d best %d maxvisits %d iters %ld\n", k, bestv, bestvis, it);
    { solve(&best);
    for (int g = 0; g < k * M; g++) printf("%d%s", best.partner[g], g + 1 < k * M ? " " : "\n");
    for (int g = 0; g < k * M; g++) printf("%d%s", best.sI[g], g + 1 < k * M ? " " : "\n");
    for (int a = 0; a < k; a++) printf("%d%s", best.goal[a], a + 1 < k ? " " : "\n");
    int path[4096], L = 0, v = goalc; while (v >= 0) { path[L++] = v; v = par[v]; }
    for (int i = L - 1; i >= 0; i--) { for (int a = 0; a < k; a++) printf("%d", (path[i] / pw[a]) % M); printf("\n"); } }
  return 0;
}