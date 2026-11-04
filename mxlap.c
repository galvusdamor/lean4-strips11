// mxlap.c (HANDOFF.md section 30): mxw plus slackmode 4 = causal LapStar in MX: for consecutive
// departures a < g of token t from state p, a first departure must lie in past(g) minus past(a-),
// a- = last event on p's variable before a (variables: twin pairs).  Env CYCLE=1: cycle-MX only
// (Theorem L-cyc, HANDOFF 30, predicts no violation, also with TX=1).  Score: 100*(20 - min LapStar
// witnesses) + ...; a run with 0 witnesses is printed as LAPSTAR-VIOLATION.
// Based on mxw.c (HANDOFF.md section 28): mxall plus slackmode 3, the MX form of conjecture W (windows between
// consecutive departures of t from q with different exits must contain a first departure).
// mxall.c (HANDOFF.md section 25): does the local choice-change lemma hold for *every* shortest MX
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
int k, m, N, *dist, *queue, pw[MAXK + 1], samples = 50, single = 0, depmode = 0;   // single: token 0 general, all others on the directed cycle 0 -> 1 -> .. -> m-1 -> 0
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void fix_sI(Inst *I) { for (int g = 0; g < k * m; g++) {
    if (I->partner[g] < 0) I->sI[g] = (g % m == I->home[g / m]);
    else if (I->sI[g] == I->sI[I->partner[g]]) I->sI[I->partner[g]] = !I->sI[g]; } }
int goal, txmode = 0, cyclemode = 0, funcmode = 0;   // funcmode (env FUNC=1): every state has exactly one out-arc (functional digraphs, no choices)
   // cyclemode (env CYCLE=1): every token on the directed cycle 0 -> 1 -> .. -> m-1 -> 0   // txmode (env TX=1): one start per token, i.e. pure TX without start options
int solve(Inst *I) {   // forward BFS from all start options
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; goal = 0; for (int a = 0; a < k; a++) goal += I->goal[a] * pw[a];
  int cnt[MAXK], opt[MAXK][MAXM];
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (I->sI[a * m + s]) opt[a][cnt[a]++] = s; if (!cnt[a]) return -1; if (txmode) cnt[a] = 1; }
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
long wins, tself, tpart, tnone; int maxccseg, hist[16], maxdep, objdep; long mw, mwT, mwU, mwO, mwN, mwUq, mwH1, mwH2; int showm, minslack, runslack, minw = 99, runw, nwwin, slackmode, runcl, runcg, mincl = 99, mincg = 99; int showpart = 0, showself = 0;
void print(Inst *I); void printrun(int);
int runlap, minlap = 99; long nlapwin, nlapviol;
static unsigned long long belowb[4100][66];
int lapcheck(Inst *I, int len) {   // causal LapStar on run[0..len]; returns min witnesses (99 if no window)
  static int vlast[G], ldep[G], fd[4100], seen[G], prevv[4100], lex[G]; static int lnc = -1, lown = 0, tokf[4100], ccf[4100]; if (lnc < 0) { lnc = getenv("LNC") != NULL; lown = getenv("LOWN") != NULL; }   // LOWN=1: a choice change in t's own walk a..g also counts (hypothesis L-own)   // LNC=1: a choice change also counts as witness (hypothesis L-nc)
  int nw = (len + 64) / 64, best = 99;
  for (int g = 0; g < k * m; g++) { vlast[g] = -1; ldep[g] = -1; seen[g] = 0; lex[g] = -1; }
  for (int i = 1; i <= len; i++) {
    int a = -1, p = 0, q = 0;
    for (int b = 0; b < k; b++) { int pp = (run[i - 1] / pw[b]) % m, qq = (run[i] / pw[b]) % m; if (pp != qq) { a = b; p = pp; q = qq; } }
    for (int w = 0; w < nw; w++) belowb[i][w] = 0; belowb[i][i / 64] |= 1ULL << (i % 64);
    int g = a * m + p, h = a * m + q;
    int v1 = I->partner[g] >= 0 && I->partner[g] < g ? I->partner[g] : g, v2 = I->partner[h] >= 0 && I->partner[h] < h ? I->partner[h] : h;
    prevv[i] = vlast[v1];
    int vs[2] = {v1, v2};
    for (int z = 0; z < 2; z++) { int v = vs[z]; if (z == 1 && v == v1) break;
      if (vlast[v] >= 0) for (int w = 0; w < nw; w++) belowb[i][w] |= belowb[vlast[v]][w]; vlast[v] = i; }
    tokf[i] = a; ccf[i] = seen[g] && lex[g] != q; fd[i] = !seen[g] || (lnc && lex[g] != q); seen[g] = 1; lex[g] = q;
    if (ldep[g] >= 0) { int a0 = ldep[g], am = prevv[a0], c = 0;
      for (int f = 1; f <= i; f++) if (fd[f] && ((belowb[i][f / 64] >> (f % 64)) & 1) && !(am >= 0 && ((belowb[am][f / 64] >> (f % 64)) & 1))) c++;
      if (lown) for (int f = a0; f <= i; f++) if (tokf[f] == a && ccf[f]) { c++; break; }
      nlapwin++; if (c < best) best = c;
      if (c == 0) { nlapviol++; if (nlapviol <= 3) { printf("LAPSTAR-VIOLATION token %d state %d departures %d, %d\n", a, p, a0, i); print(I); printrun(len); fflush(stdout); } } }
    ldep[g] = i; }
  return best;
}
int check(Inst *I, int len, int *cc) {   // local lemma violations; *cc = choice changes
  static int lastsucc[G], prevnew[G], fdt[4096], fdg[4096], dep[G]; int nfd = 0, bad = 0, seg = 0; *cc = 0;   // seg: choice changes since the last first departure (of anyone)
  for (int g = 0; g < k * m; g++) dep[g] = 0; int rundep = 0; runslack = 99; runw = 99; runcl = 99; runcg = 99; static int lastdep[G]; for (int g = 0; g < k * m; g++) lastdep[g] = -1;
  for (int g = 0; g < k * m; g++) { lastsucc[g] = -1; prevnew[g] = -1; }
  for (int i = 1; i <= len; i++) for (int a = 0; a < k; a++) {
    int p = (run[i - 1] / pw[a]) % m, q = (run[i] / pw[a]) % m; if (p == q) continue;
    int g = a * m + p, isnew = 0;
    if (lastsucc[g] < 0) { isnew = 1; fdt[nfd] = i; fdg[nfd++] = g; hist[seg < 15 ? seg : 15]++; seg = 0; for (int h = 0; h < k * m; h++) dep[h] = 0; }
    else {
      // conjecture M window: previous departure of (a, p) at lastdep[g], this one at i
      { int pq = I->partner[g], wt = 0, wu = 0, wo = 0, wuq = 0;
        for (int f = 0; f < nfd; f++) if (fdt[f] > lastdep[g] && fdt[f] < i) { int tok = fdg[f] / m;
          if (tok == a) wt = 1; else if (pq >= 0 && tok == pq / m) { wu = 1; if (fdg[f] == pq) wuq = 1; } else wo = 1; }
        // H1: some first departure in the window is made by t or by the owner of the twin of a state t visits in [d1, d2]
        { int nb[MAXK] = {0}; nb[a] = 1; for (int j = lastdep[g]; j <= i; j++) { int st = a * m + (run[j] / pw[a]) % m; if (I->partner[st] >= 0) nb[I->partner[st] / m] = 1; }
          int h1 = 0, h2 = 0; for (int f = 0; f < nfd; f++) if (fdt[f] > lastdep[g] && fdt[f] < i) { if (nb[fdg[f] / m]) h1 = 1; h2 = 1; }
          if (h1) mwH1++; else if (h2) { mwH2++; if (showm && mwH2 <= showm) { printf("H1-VIOLATION token %d state %d departures %d, %d\n", a, p, lastdep[g], i); print(I); printrun(len); } } }
        { int c = 0; for (int f = 0; f < nfd; f++) if (fdt[f] > lastdep[g] && fdt[f] < i) c++; if (c < runslack) runslack = c;
          if (c < minslack) { minslack = c; if (showm) { printf("NEW MIN SLACK %d: token %d state %d departures %d, %d\n", c, a, p, lastdep[g], i); print(I); printrun(len); fflush(stdout); } } }
        // conjecture W window: the previous departure from p had a different exit
        if (lastsucc[g] != q) { int c = 0; nwwin++; for (int f = 0; f < nfd; f++) if (fdt[f] > lastdep[g] && fdt[f] < i) c++;
          if (c < runw) runw = c;
          if (c < minw) { minw = c; if (showm) { printf("NEW MIN W SLACK %d: token %d state %d departures %d (exit %d), %d (exit %d)\n", c, a, p, lastdep[g], lastsucc[g], i, q); print(I); printrun(len); fflush(stdout); } } }
        mw++; if (wt) mwT++; else if (wu) { mwU++; if (wuq) mwUq++; } else if (wo) { mwO++; if (0) { printf("M-window witnessed only by a third token: token %d state %d departures %d, %d\n", a, p, lastdep[g], i); print(I); printrun(len); } } else mwN++; }
      if (++dep[g] > rundep) rundep = dep[g]; if (lastsucc[g] != q) { isnew = 1; (*cc)++; if (++seg > maxccseg) maxccseg = seg; } }
    if (isnew) { if (prevnew[g] >= 0) { int self = 0, part = 0, any = 0, pq = I->partner[g];
        for (int f = 0; f < nfd; f++) if (fdt[f] > prevnew[g] && fdt[f] < i && fdg[f] != g) { any = 1;
          if (fdg[f] / m == a) self = 1; else if (pq >= 0 && fdg[f] / m == pq / m) part = 1; }
        { int cl = 0, cg = 0;
          for (int f = 0; f < nfd; f++) if (fdt[f] > prevnew[g] && fdt[f] < i && fdg[f] != g) { cg++; if (fdg[f] / m == a || (pq >= 0 && fdg[f] / m == pq / m)) cl++; }
          if (cl < runcl) runcl = cl; if (cg < runcg) runcg = cg;
          if (cl < mincl) { mincl = cl; if (showm) { printf("NEW MIN LOCAL CFD SLACK %d (global %d): token %d state %d new moves %d, %d\n", cl, cg, a, p, prevnew[g], i); print(I); printrun(len); fflush(stdout); } }
          if (cg < mincg) mincg = cg; }
        wins++; if (self) { tself++; if (showself && tself <= showself) { printf("SELF window: token %d state %d, new moves at %d and %d\n", a, p, prevnew[g], i); print(I); printrun(len); } } else if (part) { tpart++; if (showpart && tpart <= showpart) { printf("PARTNER-ONLY window: token %d state %d, new moves at %d and %d (partner T%d.%d)\n", a, p, prevnew[g], i, pq / m, pq % m); print(I); printrun(len); } } else { tnone++; bad++; } }
      prevnew[g] = i; }
    lastsucc[g] = q; lastdep[g] = i; }
  if (rundep > maxdep) maxdep = rundep; objdep = rundep;
  return bad;
}
void mutate(Inst *I) {
  int r = rnd() % 6, g = rnd() % (k * m);
  if (r <= 1) { if (cyclemode) return mutate(I); if (funcmode) { if (single) g = rnd() % m; int s2 = rnd() % m; if (s2 != g % m) { for (int z = 0; z < m; z++) I->arc[g][z] = 0; I->arc[g][s2] = 1; } return; } if (single) g = rnd() % m; int s2 = rnd() % m; if (s2 != g % m) I->arc[g][s2] ^= 1; }
  else if (r == 2) { int o = I->partner[g]; if (o >= 0) { I->partner[o] = -1; I->partner[g] = -1; }
    int h2 = rnd() % (k * m);
    if (h2 / m != g / m && rnd() % 4) { int o2 = I->partner[h2]; if (o2 >= 0) I->partner[o2] = -1;
      I->partner[g] = h2; I->partner[h2] = g; I->sI[g] = rnd() & 1; I->sI[h2] = !I->sI[g]; } }
  else if (r == 3) { if (I->partner[g] >= 0) I->sI[g] ^= 1; }
  else if (r == 4) I->goal[rnd() % k] = rnd() % m; else I->home[rnd() % k] = rnd() % m;
  fix_sI(I);
}
void randinst(Inst *I) { memset(I, 0, sizeof *I); for (int g = 0; g < G; g++) I->partner[g] = -1;
  for (int g = 0; g < k * m; g++) for (int s2 = 0; s2 < m; s2++) if (s2 != g % m && ((cyclemode || (single && g >= m)) ? s2 == (g % m + 1) % m : rnd() % 3 == 0)) I->arc[g][s2] = 1;
  if (funcmode) for (int g = 0; g < k * m; g++) { for (int z = 0; z < m; z++) I->arc[g][z] = 0; int s2 = rnd() % (m - 1); I->arc[g][s2 >= g % m ? s2 + 1 : s2] = 1; }
  for (int i = 0; i < k * m; i++) mutate(I);
  for (int a = 0; a < k; a++) { I->goal[a] = rnd() % m; I->home[a] = rnd() % m; } fix_sI(I); }
void print(Inst *I) { for (int a = 0; a < k; a++) { printf("  T%d: goal %d;", a, I->goal[a]);
    for (int s = 0; s < m; s++) { int g = a * m + s; printf(" [%d%s", s, I->sI[g] ? "*" : "");
      if (I->partner[g] >= 0) printf(" ~T%d.%d", I->partner[g] / m, I->partner[g] % m);
      printf(" ->"); for (int s2 = 0; s2 < m; s2++) if (I->arc[g][s2]) printf("%d", s2); printf("]"); } printf("\n"); } }
void printrun(int len) { for (int i = 0; i <= len; i++) { printf("   %3d:", i); for (int a = 0, x = run[i]; a < k; a++, x /= m) printf(" %d", x % m); printf("\n"); } }
long nviol; int mxclose = 0, bestmx = -1;
double score(Inst *I) {   // max over sampled runs of choice changes; record violations
  int d = solve(I); if (d < 0) return -1e9; int best = 0, bd = 0, bsl = 99, bcl = 99, bw = 99;
  int blap = 99;
  for (int s = 0; s < samples; s++) { samplerun(I, d); int cc, v = check(I, d, &cc);
    if (slackmode == 4) { int l = lapcheck(I, d); if (l < blap) blap = l; if (l < minlap) { minlap = l; printf("NEW MIN LAPSTAR WITNESSES %d (run %d)\n", l, d); fflush(stdout); } if (l == 0) { if (!mxclose) return 1e6;
        // MXCLOSE=1 (with TX=1): prefer TX violations whose start-option (MX) length stays close
        txmode = 0; int dm = solve(I); txmode = 1;
        if (dm > bestmx) { bestmx = dm; printf("MXCLOSE: TX length %d, MX length %d\n", d, dm); print(I); printrun(d); fflush(stdout); }
        return 1e6 + 100.0 * dm - d; } continue; }
    if (v) { nviol++; if (nviol <= 3) { printf("VIOLATION run=%d\n", d); print(I); printrun(d); fflush(stdout); } return 1e6; }
    if (cc > best) best = cc; if (objdep > bd) bd = objdep; if (runslack < bsl) bsl = runslack; if (runcl < bcl) bcl = runcl; if (runw < bw) bw = runw; }
  if (slackmode == 4) return 100.0 * (20 - (blap < 20 ? blap : 20)) + d / 10.0;
  if (slackmode == 3) return 100.0 * (20 - (bw < 20 ? bw : 20)) + 10.0 * best + d / 100.0;
  if (slackmode == 2) return 100.0 * (20 - (bcl < 20 ? bcl : 20)) + 10.0 * best + d / 100.0;
  if (slackmode) return 100.0 * (20 - (bsl < 20 ? bsl : 20)) + d / 100.0;
  return depmode ? 10.0 * bd + d / 100.0 : 10.0 * best + d / 10.0;
}
int main(int argc, char **argv) {
  txmode = getenv("TX") != NULL; cyclemode = getenv("CYCLE") != NULL; mxclose = getenv("MXCLOSE") != NULL; funcmode = getenv("FUNC") != NULL;
  k = atoi(argv[1]); m = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL;
  if (argc > 5) samples = atoi(argv[5]); if (argc > 6) showpart = atoi(argv[6]); if (argc > 7) showself = atoi(argv[7]); if (argc > 8) single = atoi(argv[8]); if (argc > 9) depmode = atoi(argv[9]); if (argc > 10) showm = atoi(argv[10]); if (argc > 11) slackmode = atoi(argv[11]); minslack = 99;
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
  printf("min number of first departures inside an M window (slack): %d\n", minslack);
  printf("W windows (exit changes): %d, min first departures inside (W slack): %d\n", nwwin, minw);
  printf("choice-change windows: min first departures by t or partner (local slack) %d, by anyone (global slack) %d\n", mincl, mincg);
  printf("H1 (witness among t and twin-owners of t's window states): holds %ld, fails %ld\n", mwH1, mwH2);
  printf("M windows %ld: witness t itself %ld; else partner u %ld (u leaves tau(p) first time %ld); else third token only %ld; NONE %ld\n", mw, mwT, mwU, mwUq, mwO, mwN);
  printf("max departures of one (token, state) inside one first-departure-free interval (S2): %d\n", maxdep);
  printf("choice changes between consecutive first departures (of anyone): max %d; histogram", maxccseg); for (int i = 0; i < 16; i++) printf(" %d", hist[i]); printf("\n");
  printf("LapStar: windows %ld, min witnesses %d, violations %ld\n", nlapwin, minlap, nlapviol);
  printf("k=%d m=%d evals=%ld windows=%ld self=%ld partner=%ld none=%ld violating=%ld best=%.1f\n", k, m, evals, wins, tself, tpart, tnone, nviol, best);
}
