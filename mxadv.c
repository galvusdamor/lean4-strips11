// mxadv.c (HANDOFF.md section 19): adversary against the MX first/last lemma.  Based on mx.c.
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
int star = 0, txmode = 0;   // TX=1: every token starts at its home (no start options)
   // STAR=1: every pair joins token 0 (the centre) to a leaf, s_I side on the centre
void fix_sI(Inst *I) {  // s_I literals: home if unpaired; for pairs keep the side flag consistent
  if (star) for (int g = 0; g < k * m; g++) { int o = I->partner[g]; if (o < 0) continue;
    if (g / m != 0 && o / m != 0) { I->partner[g] = I->partner[o] = -1; continue; }
    I->sI[g] = (g / m == 0); }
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
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (txmode ? s == I->home[a] : I->sI[a * m + s]) opt[a][cnt[a]++] = s;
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
int choicechanges(int len) {   // number of departures to a different successor than the previous departure from that state
  static int lastsucc[MAXK * MAXM]; int c = 0;
  for (int g = 0; g < k * m; g++) lastsucc[g] = -1;
  for (int i = 1; i <= len; i++) for (int a = 0; a < k; a++) {
    int p = (run[i - 1] / pw[a]) % m, q = (run[i] / pw[a]) % m;
    if (p != q) { int g = a * m + p; if (lastsucc[g] >= 0 && lastsucc[g] != q) c++; lastsucc[g] = q; } }
  return c;
}
Inst *I_cur; long locstat[4], locdet[4];   // locdet: u departs q' first time / t FD / other u FD / -   // windows with: a witness of t itself; else of the partner of q; else of a token
                   // twinned with a state t visits in the window; else none of these
int cfdviol(int len, int *minw) {   // violations of the first-departure lemma for choice changes
  static int lastsucc[MAXK * MAXM], prevnew[MAXK * MAXM], fdt[100000]; int nfd = 0, bad = 0; *minw = 99;
  for (int g = 0; g < k * m; g++) { lastsucc[g] = -1; prevnew[g] = -1; }
  static int fdg[100000];
  for (int i = 1; i <= len; i++) for (int a = 0; a < k; a++) {
    int p = (run[i - 1] / pw[a]) % m, q = (run[i] / pw[a]) % m; if (p == q) continue;
    int g = a * m + p, isnew = 0;
    if (lastsucc[g] < 0) { isnew = 1; fdt[nfd] = i; fdg[nfd++] = g; }
    else if (lastsucc[g] != q) isnew = 1;
    if (isnew) {
      if (prevnew[g] >= 0) { int w = 0; for (int f = 0; f < nfd; f++) if (fdt[f] > prevnew[g] && fdt[f] < i && fdg[f] != g) w++;
        if (w < *minw) *minw = w; if (!w) bad++;
        else { int near[MAXK] = {0}, self = 0, part = 0, cont = 0, pq = I_cur->partner[g];
          for (int j = prevnew[g]; j <= i; j++) { int st = a * m + (run[j] / pw[a]) % m; if (I_cur->partner[st] >= 0) near[I_cur->partner[st] / m] = 1; }
          for (int f = 0; f < nfd; f++) if (fdt[f] > prevnew[g] && fdt[f] < i && fdg[f] != g) {
            int tok = fdg[f] / m; if (tok == a) self = 1; else if (pq >= 0 && tok == pq / m) part = (fdg[f] == pq) ? 2 : (part ? part : 1); else if (near[tok]) cont = 1; }
          locstat[self ? 0 : part ? 1 : cont ? 2 : 3]++; locdet[part == 2 ? 0 : self ? 1 : part ? 2 : 3]++; } }
      prevnew[g] = i; }
    lastsucc[g] = q; }
  return bad;
}
int abaviol(int len) {   // (state, successor) pairs used again after a different successor was used in between (A..B..A)
  static int used[MAXK * MAXM][MAXM], lastsucc[MAXK * MAXM]; int bad = 0;
  for (int g = 0; g < k * m; g++) { lastsucc[g] = -1; for (int s = 0; s < m; s++) used[g][s] = 0; }
  for (int i = 1; i <= len; i++) for (int a = 0; a < k; a++) {
    int p = (run[i - 1] / pw[a]) % m, q = (run[i] / pw[a]) % m; if (p == q) continue;
    int g = a * m + p;
    if (lastsucc[g] >= 0 && lastsucc[g] != q && used[g][q]) bad++;
    used[g][q] = 1; lastsucc[g] = q; }
  return bad;
}
int npgviol(int len) {   // pure gears: consecutive occupancies Z@p', t@p, Z@p' of a twin pair (p, p') where t was on p before
  static int occT[MAXK * MAXM][256], occS[MAXK * MAXM][256], no[MAXK * MAXM]; int bad = 0;
  for (int g = 0; g < k * m; g++) no[g] = 0;
  for (int i = 1; i <= len; i++) for (int a = 0; a < k; a++) {   // departures from paired states
    int p = (run[i - 1] / pw[a]) % m, sa = (run[i] / pw[a]) % m;
    if (p != sa) { int g = a * m + p, pg = I_cur->partner[g];
      if (pg < 0) continue; int v = g < pg ? g : pg; if (no[v] < 256) { occT[v][no[v]] = a; occS[v][no[v]++] = g; } } }
  int need = getenv("NPGOCC") ? atoi(getenv("NPGOCC")) : 4;   // occupancies of one pair that count as a pure gear
  for (int v = 0; v < k * m; v++) if (no[v] >= need) bad++;
  return bad;
}
int objective = 0;   // 0: visits/slack (first/last adversary), 1: choice changes (Theorem F adversary), 2: minimal slack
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
double score(Inst *I, int *viol) {
  I_cur = I; int d = solve(I); *viol = 0; if (d < 0) return -1e9;
  int mv, sl; *viol = analyse(d, &mv, &sl);
  if (objective == 1) return 100.0 * *viol + 10.0 * choicechanges(d) + d / 10.0;
  if (objective == 5) { int nv = npgviol(d); *viol = nv; return 1000.0 * nv + 10.0 * choicechanges(d) + d / 10.0; }
  if (objective == 4) { int av = abaviol(d); *viol = av; return 1000.0 * av + 10.0 * choicechanges(d) + d / 10.0; }
  if (objective == 3) { int mw; int cv = cfdviol(d, &mw); *viol = cv; return 1000.0 * cv + 10.0 * choicechanges(d) - 5.0 * (mw < 20 ? mw : 20) + d / 10.0; }
  if (objective == 2) return 1000.0 * *viol - 20.0 * (sl < 50 ? sl : 50) + 2.0 * mv + d / 10.0;   // minimise slack
  return 100.0 * *viol + 10.0 * mv + d / 10.0 - (sl < 5 ? sl : 5);
}
int main(int argc, char **argv) {
  // Usage: ./mxadv <k> <m> <seconds> <seed> [cycle|complete|general] [seed file|-] [choice|slack|cfd]
  star = getenv("STAR") && atoi(getenv("STAR")); txmode = getenv("TX") && atoi(getenv("TX"));
  k = atoi(argv[1]); m = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL;
  complete = argc > 5 ? (!strcmp(argv[5], "complete") ? 1 : !strcmp(argv[5], "cycle") ? 2 : 0) : 0;
  for (int i = 0; i < 50; i++) rnd();
  pw[0] = 1; for (int a = 1; a <= k; a++) pw[a] = pw[a - 1] * m; N = pw[k];
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N);
  Inst A, B, Best, Seed; double best = -1e9; int totviol = 0, v; long evals = 0; clock_t c0 = clock();
  objective = argc > 7 ? (!strcmp(argv[7], "choice") ? 1 : !strcmp(argv[7], "slack") ? 2 : !strcmp(argv[7], "cfd") ? 3 : !strcmp(argv[7], "aba") ? 4 : !strcmp(argv[7], "npg") ? 5 : 0) : 0;
  int seeded = argc > 6 && strcmp(argv[6], "-");   // seed instance file: lines "arc g s2" | "partner g h" | "sI g" | "goal a s"
  if (seeded) { memset(&Seed, 0, sizeof Seed); for (int g = 0; g < G; g++) Seed.partner[g] = -1;
    FILE *fp = fopen(argv[6], "r"); char w[16]; int a1, a2;
    while (fscanf(fp, "%15s %d %d", w, &a1, &a2) >= 2) {
      if (!strcmp(w, "arc")) Seed.arc[a1][a2] = 1; else if (!strcmp(w, "partner")) { Seed.partner[a1] = a2; Seed.partner[a2] = a1; }
      else if (!strcmp(w, "sI")) { Seed.sI[a1] = 1; if (Seed.partner[a1] < 0) Seed.home[a1 / m] = a1 % m; } else Seed.goal[a1] = a2; }
    fclose(fp); }
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    if (seeded) A = Seed; else randinst(&A); double sc = score(&A, &v);
    for (long it = 0; it < 40000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = 5.0 * (1.0 - it / 40000.0) + 0.1;
      B = A; mutate(&B); double s2 = score(&B, &v); evals++;
      if (v) { totviol++; if (totviol <= 3) { int d = solve(&B); printf("VIOLATION (%d intervals) run=%d\n", v, d); print(&B); fflush(stdout); } }
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { A = B; sc = s2;
        if (sc > best) { best = sc; Best = A; } } }
  }
  int d = solve(&Best), mv, sl; int bv = analyse(d, &mv, &sl);
  printf("cfd witness localisation: self %ld, partner of q %ld, direct contact %ld, other %ld\n", locstat[0], locstat[1], locstat[2], locstat[3]);
  printf("  detail: partner leaves twin(q) for the first time %ld; else t first departure %ld; else other partner first departure %ld; none %ld\n", locdet[0], locdet[1], locdet[2], locdet[3]);
  printf("k=%d m=%d mode=%d evals=%ld violating instances=%d  best: run=%d maxvisits=%d slack=%d viol=%d choicechanges=%d\n", k, m, complete, evals, totviol, d, mv, sl, bv, choicechanges(d));
  print(&Best);
}
