// mxtarget.c (HANDOFF.md section 25): mxall.c with token 0 fixed to the 'dance' gadget s1* -> q -> {s0, s1, s2}, s0 -> q,
// goal s2 (states 0 = s1, 1 = q, 2 = s0, 3 = s2), and the score rewarding windows of (token 0, q) that lack a
// first departure of token 0 and/or of the partner of q.  Searches for a violation of the local lemma.
// Based on mxall.c: does the local choice-change lemma hold for *every* shortest MX
// run, or only for the BFS run?  Random instances (annealed for choice changes of random shortest
// runs); for each, sample many shortest runs with random tie-breaking and check the local lemma:
// between consecutive new moves of (t, q), t or the partner u of q makes a first departure.
// Usage: ./mxall <k> <m> <seconds> <seed> [samples]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXK 8
#define MAXM 8
#define G (MAXK * MAXM)
typedef struct { int arc[G][MAXM]; int partner[G], sI[G], goal[MAXK], home[MAXK]; } Inst;
int k, m, N, *dist, *queue, pw[MAXK + 1], samples = 50, single = 0;   // single: token 0 general, all others on the directed cycle 0 -> 1 -> .. -> m-1 -> 0
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void fix_sI(Inst *I) { for (int g = 0; g < k * m; g++) {
    if (I->partner[g] < 0) I->sI[g] = (g % m == I->home[g / m]);
    else if (I->sI[g] == I->sI[I->partner[g]]) I->sI[I->partner[g]] = !I->sI[g]; } }
int goal;
int solve(Inst *I) {   // forward BFS from all start options
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; goal = 0; for (int a = 0; a < k; a++) goal += I->goal[a] * pw[a];
  int cnt[MAXK], opt[MAXK][MAXM];
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (I->sI[a * m + s]) opt[a][cnt[a]++] = s; if (!cnt[a]) return -1; }
  int idx[MAXK] = {0};
  while (1) { int c = 0; for (int a = 0; a < k; a++) c += opt[a][idx[a]] * pw[a];
    if (dist[c] < 0) { dist[c] = 0; queue[t++] = c; }
    int a = 0; while (a < k && ++idx[a] == cnt[a]) idx[a++] = 0; if (a == k) break; }
  int pos[MAXK];
  while (h < t) { int u = queue[h++]; if (u == goal) return dist[u];
    for (int a = 0, x = u; a < k; a++, x /= m) pos[a] = x % m;
    for (int a = 0; a < k; a++) for (int s2 = 0; s2 < m; s2++) {
      if (!I->arc[a * m + pos[a]][s2]) continue; int p = I->partner[a * m + s2];
      if (p >= 0 && pos[p / m] == p % m) continue;
      int w = u + (s2 - pos[a]) * pw[a]; if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } }
  return -1;
}
int run[4096];
void samplerun(Inst *I, int len) {   // random predecessor with dist - 1, backwards from the goal
  int u = goal; run[len] = u;
  for (int i = len; i > 0; i--) { int pos[MAXK], c[64], nc = 0;
    for (int a = 0, x = u; a < k; a++, x /= m) pos[a] = x % m;
    for (int a = 0; a < k; a++) for (int s0 = 0; s0 < m; s0++) {   // predecessor: token a was on s0
      if (s0 == pos[a] || !I->arc[a * m + s0][pos[a]]) continue;
      int w = u + (s0 - pos[a]) * pw[a]; if (dist[w] != i - 1) continue;
      int p = I->partner[a * m + pos[a]]; if (p >= 0 && pos[p / m] == p % m) continue;   // entering pos[a] needs its twin free
      c[nc++] = w; }
    u = c[rnd() % nc]; run[i - 1] = u; }
}
long wins, tself, tpart, tnone; double tscore; int maxccseg, hist[16]; int showpart = 0, showself = 0;
void print(Inst *I); void printrun(int);
int check(Inst *I, int len, int *cc) {   // local lemma violations; *cc = choice changes
  static int lastsucc[G], prevnew[G], fdt[4096], fdg[4096]; int nfd = 0, bad = 0, seg = 0; *cc = 0;   // seg: choice changes since the last first departure (of anyone)
  for (int g = 0; g < k * m; g++) { lastsucc[g] = -1; prevnew[g] = -1; }
  for (int i = 1; i <= len; i++) for (int a = 0; a < k; a++) {
    int p = (run[i - 1] / pw[a]) % m, q = (run[i] / pw[a]) % m; if (p == q) continue;
    int g = a * m + p, isnew = 0;
    if (lastsucc[g] < 0) { isnew = 1; fdt[nfd] = i; fdg[nfd++] = g; hist[seg < 15 ? seg : 15]++; seg = 0; } else if (lastsucc[g] != q) { isnew = 1; (*cc)++; if (++seg > maxccseg) maxccseg = seg; }
    if (isnew) { if (prevnew[g] >= 0) { int self = 0, part = 0, any = 0, pq = I->partner[g];
        for (int f = 0; f < nfd; f++) if (fdt[f] > prevnew[g] && fdt[f] < i && fdg[f] != g) { any = 1;
          if (fdg[f] / m == a) self = 1; else if (pq >= 0 && fdg[f] / m == pq / m) part = 1; }
        wins++; if (self) { tself++; if (showself && tself <= showself) { printf("SELF window: token %d state %d, new moves at %d and %d\n", a, p, prevnew[g], i); print(I); printrun(len); } } else if (part) { tpart++; if (showpart && tpart <= showpart) { printf("PARTNER-ONLY window: token %d state %d, new moves at %d and %d (partner T%d.%d)\n", a, p, prevnew[g], i, pq / m, pq % m); print(I); printrun(len); } } else { tnone++; bad++; } }
      prevnew[g] = i; }
    lastsucc[g] = q; }
  return bad;
}
void fixt(Inst *I) { for (int s = 0; s < m; s++) for (int s2 = 0; s2 < m; s2++) I->arc[s][s2] = 0;
  I->arc[0][1] = I->arc[1][0] = I->arc[1][2] = I->arc[1][3] = I->arc[2][1] = 1; I->goal[0] = 3; I->home[0] = 0;
  if (I->partner[1] < 0 || I->partner[1] / m != 1) { int h = m + rnd() % m; int o = I->partner[1]; if (o >= 0) I->partner[o] = -1; o = I->partner[h]; if (o >= 0) I->partner[o] = -1;
    I->partner[1] = h; I->partner[h] = 1; I->sI[1] = 0; I->sI[h] = 1; } }
void mutate(Inst *I) {
  int r = rnd() % 6, g = rnd() % (k * m);
  if (r <= 1) { if (single) g = rnd() % m; int s2 = rnd() % m; if (s2 != g % m) I->arc[g][s2] ^= 1; }
  else if (r == 2) { int o = I->partner[g]; if (o >= 0) { I->partner[o] = -1; I->partner[g] = -1; }
    int h2 = rnd() % (k * m);
    if (h2 / m != g / m && rnd() % 4) { int o2 = I->partner[h2]; if (o2 >= 0) I->partner[o2] = -1;
      I->partner[g] = h2; I->partner[h2] = g; I->sI[g] = rnd() & 1; I->sI[h2] = !I->sI[g]; } }
  else if (r == 3) { if (I->partner[g] >= 0) I->sI[g] ^= 1; }
  else if (r == 4) I->goal[rnd() % k] = rnd() % m; else I->home[rnd() % k] = rnd() % m;
  fixt(I); fix_sI(I);
}
void randinst(Inst *I) { memset(I, 0, sizeof *I); for (int g = 0; g < G; g++) I->partner[g] = -1;
  for (int g = 0; g < k * m; g++) for (int s2 = 0; s2 < m; s2++) if (s2 != g % m && (single && g >= m ? s2 == (g % m + 1) % m : rnd() % 3 == 0)) I->arc[g][s2] = 1;
  for (int i = 0; i < k * m; i++) mutate(I);
  for (int a = 0; a < k; a++) { I->goal[a] = rnd() % m; I->home[a] = rnd() % m; } fixt(I); fix_sI(I); }
void print(Inst *I) { for (int a = 0; a < k; a++) { printf("  T%d: goal %d;", a, I->goal[a]);
    for (int s = 0; s < m; s++) { int g = a * m + s; printf(" [%d%s", s, I->sI[g] ? "*" : "");
      if (I->partner[g] >= 0) printf(" ~T%d.%d", I->partner[g] / m, I->partner[g] % m);
      printf(" ->"); for (int s2 = 0; s2 < m; s2++) if (I->arc[g][s2]) printf("%d", s2); printf("]"); } printf("\n"); } }
void printrun(int len) { for (int i = 0; i <= len; i++) { printf("   %3d:", i); for (int a = 0, x = run[i]; a < k; a++, x /= m) printf(" %d", x % m); printf("\n"); } }
long nviol;
double score(Inst *I) {   // max over sampled runs of choice changes; record violations
  int d = solve(I); if (d < 0) return -1e9; int best = 0; double bt = 0;
  for (int s = 0; s < samples; s++) { samplerun(I, d); int cc; tscore = 0; int v = check(I, d, &cc); if (tscore > bt) bt = tscore;
    if (v) { nviol++; if (nviol <= 3) { printf("VIOLATION run=%d\n", d); print(I); printrun(d); fflush(stdout); } return 1e6; }
    if (cc > best) best = cc; }
  return 10.0 * bt + best + d / 100.0;
}
int main(int argc, char **argv) {
  k = atoi(argv[1]); m = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL;
  if (argc > 5) samples = atoi(argv[5]); if (argc > 6) showpart = atoi(argv[6]); if (argc > 7) showself = atoi(argv[7]); if (argc > 8) single = atoi(argv[8]);
  for (int i = 0; i < 50; i++) rnd();
  pw[0] = 1; for (int a = 1; a <= k; a++) pw[a] = pw[a - 1] * m; N = pw[k];
  dist = malloc(4 * N); queue = malloc(4 * N);
  Inst A, B; double best = -1e9; long evals = 0; clock_t c0 = clock();
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    randinst(&A); double sc = score(&A);
    for (long it = 0; it < 20000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = 5.0 * (1.0 - it / 20000.0) + 0.1;
      B = A; mutate(&B); double s2 = score(&B); evals++;
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { A = B; sc = s2; if (sc > best) best = sc; } } }
  printf("choice changes between consecutive first departures (of anyone): max %d; histogram", maxccseg); for (int i = 0; i < 16; i++) printf(" %d", hist[i]); printf("\n");
  printf("k=%d m=%d evals=%ld windows=%ld self=%ld partner=%ld none=%ld violating=%ld best=%.1f\n", k, m, evals, wins, tself, tpart, tnone, nviol, best);
}
