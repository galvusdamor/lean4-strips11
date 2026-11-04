// mxchain.c (HANDOFF.md section 19): cycle-MX with twins only between consecutive tokens (a chain);
// annealing maximises the run length (objective 0) or the revolutions of the last token
// (objective 1, tests whether Theorem E's growth of revolutions along chains is attained).
// MX: private-track STRIPS-1-1 (Theorem C', HANDOFF.md section 12) as an abstract problem.
// k tokens, token t lives on its own digraph with m states (= literals of its component).
// partner[g] pairs states of different tokens (twin literals = one variable); unpaired states
// have their twin outside every track.  s_I: for a pair, side[] says which state is in s_I;
// an unpaired state is in s_I iff it is its token's home.  Token t starts anywhere in s_I ∩
// track_t, moves along arcs, and may not enter a state whose partner is occupied.  Shortest run
// to the goal tuple = shortest STRIPS plan (Theorem C').  Simulated annealing maximises it.
// Usage: ./mx <k> <m> <seconds> <seed>          anneal from random instances with k tokens
//        ./mx <K> <m> <seconds> <seed> grow     for k = 2..K: start from the best (k-1)-token
//                                                 instance plus a random token; seconds per k
//        ./mx <K> <m> <seconds> <seed> grow complete   same, all tokens' digraphs complete
//        ./mx <K> <m> <seconds> <seed> grow cycle      same, every token on a directed m-cycle
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXK 10
#define MAXM 9
#define G (MAXK * MAXM)
typedef struct { int arc[G][MAXM]; int partner[G], sI[G], goal[MAXK], home[MAXK]; } Inst;
int k, m, N, complete;   // complete: every token may move between any two of its states;
                         // complete == 2: every token lives on the directed cycle 0 -> 1 -> .. -> m-1 -> 0
int *dist, *queue, *par;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
int pw[MAXK + 1];
void fix_sI(Inst *I) {  // s_I literals: home if unpaired; for pairs keep the side flag consistent
  for (int g = 0; g < k * m; g++) {
    if (I->partner[g] < 0) I->sI[g] = (g % m == I->home[g / m]);
    else if (I->sI[g] == I->sI[I->partner[g]]) I->sI[I->partner[g]] = !I->sI[g];
  }
}
int goalcode;
int solve(Inst *I) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, goal = 0;
  for (int a = 0; a < k; a++) goal += I->goal[a] * pw[a];
  goalcode = goal;
  int cnt[MAXK], opt[MAXK][MAXM];
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (I->sI[a * m + s]) opt[a][cnt[a]++] = s;
    if (!cnt[a]) return -1; }
  int idx[MAXK] = {0};
  while (1) {
    int c = 0; for (int a = 0; a < k; a++) c += opt[a][idx[a]] * pw[a];
    if (dist[c] < 0) { dist[c] = 0; par[c] = -1; queue[t++] = c; }
    int a = 0; while (a < k && ++idx[a] == cnt[a]) idx[a++] = 0;
    if (a == k) break;
  }
  int pos[MAXK];
  while (h < t) { int u = queue[h++];
    if (u == goal) return dist[u];
    for (int a = 0, x = u; a < k; a++, x /= m) pos[a] = x % m;
    for (int a = 0; a < k; a++) for (int s2 = 0; s2 < m; s2++) {
      if (!I->arc[a * m + pos[a]][s2]) continue;
      int p = I->partner[a * m + s2];
      if (p >= 0 && pos[p / m] == p % m) continue;
      int w = u + (s2 - pos[a]) * pw[a];
      if (dist[w] < 0) { dist[w] = dist[u] + 1; par[w] = u; queue[t++] = w; } } }
  return -1;
}
// first/last analysis of the BFS run: returns violations; *mv = max visits of a (token,state);
// *slack = fewest witness events in a revisit interval (99 if no revisits)
int run[100000];
int analyse(int len, int *mv, int *slack) {
  int u = goalcode, L = len; run[L] = u; while (par[u] >= 0) { u = par[u]; run[--L] = u; }
  static int ent[MAXK * MAXM][256], ne[MAXK * MAXM];
  for (int g = 0; g < k * m; g++) ne[g] = 0;
  for (int i = 0; i <= len; i++) for (int a = 0; a < k; a++) {
    int sa = (run[i] / pw[a]) % m;
    if (i == 0 || (run[i - 1] / pw[a]) % m != sa) { int g = a * m + sa; if (ne[g] < 256) ent[g][ne[g]++] = i; } }
  static unsigned char ev[100000]; static int evg[100000][2];
  for (int i = 0; i <= len; i++) ev[i] = 0;
  for (int g = 0; g < k * m; g++) if (ne[g]) {
    int f = ent[g][0], l = ent[g][ne[g] - 1];
    if (ev[f] < 2) evg[f][ev[f]++] = g; if (l != f && ev[l] < 2) evg[l][ev[l]++] = g; }
  int bad = 0; *mv = 0; *slack = 99;
  for (int g = 0; g < k * m; g++) { if (ne[g] > *mv) *mv = ne[g];
    for (int r = 0; r + 1 < ne[g]; r++) { int c = 0;
      for (int i = ent[g][r] + 1; i < ent[g][r + 1]; i++) for (int e = 0; e < ev[i]; e++) if (evg[i][e] != g) c++;
      if (c < *slack) *slack = c; if (!c) bad++; } }
  return bad;
}
void mutate(Inst *I) {
  int r = rnd() % 6, g = rnd() % (k * m);
  if (r <= 1) { int s2 = rnd() % m; if (s2 != g % m && !complete) I->arc[g][s2] ^= 1; }
  else if (r == 2) {  // re-pair g with a random state of another token (or unpair)
    int o = I->partner[g]; if (o >= 0) { I->partner[o] = -1; I->partner[g] = -1; }
    int nb = g / m + ((rnd() & 1) ? 1 : -1); if (nb < 0 || nb >= k) return;
    int h2 = nb * m + rnd() % m;
    if (rnd() % 4) { int o2 = I->partner[h2]; if (o2 >= 0) I->partner[o2] = -1;
      I->partner[g] = h2; I->partner[h2] = g; I->sI[g] = rnd() & 1; I->sI[h2] = !I->sI[g]; } }
  else if (r == 3) { if (I->partner[g] >= 0) { I->sI[g] ^= 1; } }
  else if (r == 4) I->goal[rnd() % k] = rnd() % m;
  else I->home[rnd() % k] = rnd() % m;
  fix_sI(I);
}
void randinst(Inst *I) {
  memset(I, 0, sizeof *I);
  for (int g = 0; g < G; g++) I->partner[g] = -1;
  for (int g = 0; g < k * m; g++) for (int s2 = 0; s2 < m; s2++) if (s2 != g % m && (complete == 2 ? s2 == (g % m + 1) % m : complete || rnd() % 3 == 0)) I->arc[g][s2] = 1;
  for (int i = 0; i < k * m; i++) mutate(I);
  for (int a = 0; a < k; a++) { I->goal[a] = rnd() % m; I->home[a] = rnd() % m; }
  fix_sI(I);
}
void print(Inst *I) {
  for (int a = 0; a < k; a++) {
    printf("  T%d: goal %d;", a, I->goal[a]);
    for (int s = 0; s < m; s++) { int g = a * m + s;
      printf(" [%d%s", s, I->sI[g] ? "*" : "");
      if (I->partner[g] >= 0) printf(" ~T%d.%d", I->partner[g] / m, I->partner[g] % m);
      printf(" ->"); for (int s2 = 0; s2 < m; s2++) if (I->arc[g][s2]) printf("%d", s2); printf("]"); }
    printf("\n"); }
}
void addtoken(Inst *I) {  // token k-1 is new and harmless: unpaired, starts on its goal
  int a = k - 1;
  for (int s = 0; s < m; s++) { int g = a * m + s;
    if (I->partner[g] >= 0) I->partner[I->partner[g]] = -1;
    I->partner[g] = -1;
    for (int s2 = 0; s2 < m; s2++) I->arc[g][s2] = s2 != s && (complete == 2 ? s2 == (s + 1) % m : complete || rnd() % 2); }
  I->goal[a] = I->home[a] = rnd() % m;
  fix_sI(I);
}
int revs[MAXK]; int OBJ = 0;
double score(Inst *I, int *viol) {
  int d = solve(I); *viol = 0; if (d < 0) return -1;
  int mv, sl; *viol = analyse(d, &mv, &sl);
  int mr = 0;
  for (int a = 0; a < k; a++) { int mvs = 0; for (int i = 1; i <= d; i++) if ((run[i] / pw[a]) % m != (run[i - 1] / pw[a]) % m) mvs++;
    revs[a] = mvs / m; if (revs[a] > mr) mr = revs[a]; }
  if (OBJ == 1) return 20.0 * revs[k - 1] + 5.0 * mr + d / 10.0;
  return d + 3.0 * mr;
}
int main(int argc, char **argv) {
  // Usage: ./mxchain <k> <m> <seconds> <seed> [objective 0|1]
  OBJ = argc > 5 ? atoi(argv[5]) : 0;
  k = atoi(argv[1]); m = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL; complete = 2;
  for (int i = 0; i < 50; i++) rnd();
  pw[0] = 1; for (int a = 1; a <= k; a++) pw[a] = pw[a - 1] * m; N = pw[k];
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N);
  Inst A, B, Best; double best = -1e9; int v, totviol = 0; clock_t c0 = clock();
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    randinst(&A); double sc = score(&A, &v);
    for (long it = 0; it < 40000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = 4.0 * (1.0 - it / 40000.0) + 0.1;
      B = A; mutate(&B); double s2 = score(&B, &v); totviol += v > 0;
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { A = B; sc = s2;
        if (sc > best) { best = sc; Best = A; } } }
  }
  int d = solve(&Best); score(&Best, &v);
  printf("k=%d m=%d run=%d revolutions:", k, m, d); for (int a = 0; a < k; a++) printf(" %d", revs[a]);
  printf("  (first/last violations seen: %d)\n", totviol); print(&Best);
}
