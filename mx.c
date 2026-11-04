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
#define MAXM 6
#define G (MAXK * MAXM)
typedef struct { int arc[G][MAXM]; int partner[G], sI[G], goal[MAXK], home[MAXK]; } Inst;
int k, m, N, complete;   // complete: every token may move between any two of its states;
                         // complete == 2: every token lives on the directed cycle 0 -> 1 -> .. -> m-1 -> 0
int *dist, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
int pw[MAXK + 1];
void fix_sI(Inst *I) {  // s_I literals: home if unpaired; for pairs keep the side flag consistent
  for (int g = 0; g < k * m; g++) {
    if (I->partner[g] < 0) I->sI[g] = (g % m == I->home[g / m]);
    else if (I->sI[g] == I->sI[I->partner[g]]) I->sI[I->partner[g]] = !I->sI[g];
  }
}
int solve(Inst *I) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, goal = 0;
  for (int a = 0; a < k; a++) goal += I->goal[a] * pw[a];
  // multi-source: all combinations of s_I states, one per token
  int cnt[MAXK], opt[MAXK][MAXM];
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (I->sI[a * m + s]) opt[a][cnt[a]++] = s;
    if (!cnt[a]) return -1; }
  int idx[MAXK] = {0};
  while (1) {
    int c = 0; for (int a = 0; a < k; a++) c += opt[a][idx[a]] * pw[a];
    if (dist[c] < 0) { dist[c] = 0; queue[t++] = c; }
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
      if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } }
  return -1;
}
void mutate(Inst *I) {
  int r = rnd() % 6, g = rnd() % (k * m);
  if (r <= 1) { int s2 = rnd() % m; if (s2 != g % m && !complete) I->arc[g][s2] ^= 1; }
  else if (r == 2) {  // re-pair g with a random state of another token (or unpair)
    int o = I->partner[g]; if (o >= 0) { I->partner[o] = -1; I->partner[g] = -1; }
    int h2 = rnd() % (k * m);
    if (h2 / m != g / m && rnd() % 4) { int o2 = I->partner[h2]; if (o2 >= 0) I->partner[o2] = -1;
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
int anneal(Inst *start, Inst *Best, double secs, int from_random) {
  Inst A, B; int best = -2; clock_t c0 = clock();
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    if (from_random) randinst(&A); else A = *start;
    int sc = solve(&A);
    if (sc > best) { best = sc; *Best = A; }
    for (long it = 0; it < 30000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = 2.0 * (1.0 - it / 30000.0) + 0.05;
      B = A; mutate(&B); int s2 = solve(&B);
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { A = B; sc = s2;
        if (sc > best) { best = sc; *Best = A; } } }
  }
  return best;
}
int main(int argc, char **argv) {
  int K = atoi(argv[1]); m = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL;
  int grow = argc > 5 && !strcmp(argv[5], "grow");
  complete = argc > 6 ? (!strcmp(argv[6], "complete") ? 1 : !strcmp(argv[6], "cycle") ? 2 : 0) : 0;
  for (int i = 0; i < 50; i++) rnd();
  pw[0] = 1; for (int a = 1; a <= K; a++) pw[a] = pw[a - 1] * m;
  dist = malloc(4 * pw[K]); queue = malloc(4 * pw[K]);
  Inst Best, Prev;
  for (k = grow ? 2 : K; k <= K; k++) {
    N = pw[k];
    if (k > 2 && grow) { Inst S = Prev; addtoken(&S); Prev = S; }
    int best = anneal(&Prev, &Best, secs, !grow || k == 2);
    printf("k=%d m=%d  longest shortest run = %d\n", k, m, best);
    print(&Best); fflush(stdout);
    Prev = Best;
  }
}
