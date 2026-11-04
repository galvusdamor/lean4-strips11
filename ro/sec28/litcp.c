// litcp.c (HANDOFF.md section 28): adversary for causal-past Sep+.  Steps sharing a variable
// (of pre or eff) are dependent; the causal past of a step is the transitive closure.  For
// consecutive literal-level choice changes k1 < k2 out of the same literal, some novelty event
// (token-level first departure or split) must lie in the causal past of k2 but not in that of k1.
// This is invariant under re-interleaving, so the BFS plan represents its whole trace.  Score:
// 1000*violations + 10*(20 - min witnesses) + changes.  Violations are printed with the instance.
// Env FRESH2=1: refreshing splits (the copy that stays gets a new identity too).
// Env RANDPLAN=1: check a random shortest plan per target (new each evaluation) instead of the BFS
// plan, to probe the for-all-shortest form on other traces.
// Env CASED=1: only case-D windows count (k1's token leaves eff(k1) inside Delta by a repeat
// departure; HANDOFF 28a).
// Env REV=1: check conjecture R' instead (a token enters b by a literal-level change a and leaves b
// by a repeat departure d: novelty in past(d) minus past(a); HANDOFF 28b).
// Env YX=1 (with CASED=1): only case-D windows whose k2 is made by k1's token itself.
// Env V2=1: conjecture V2 for case D (k1, k2 by the same token X, X leaves eff(k1) by a repeat:
// novelty at c or in past(v2) minus past(c)).
// Env UW=1: Lemma UW (as UNPAID, but only when the token's walk back has no first departure).
// Env UNPAID=1: Lemma U (a departure followed by another departure of the same token from the same
// literal must be paid: novelty in past(a) minus past(a-); HANDOFF 29).
// Env LAPSTAR=1: LapStar (consecutive departures of one token from a literal; HANDOFF 29), and no literal windows.
// Env STAR=1: conjecture ConjD* (all windows; witness in past(k2) minus past(k1-); HANDOFF 29).
// Env CONJD=1 (with CASED=1): the identity-free ConjD of ConjD.lean (Delta touches var(eff k1)).
// Env VTOK=1: conjecture Vtok (as V2TOK, but the witness may lie anywhere in past(v2) minus past(a)).
// Env V2TOK=1: conjecture V2tok (token-level changes of one token, case D; HANDOFF 28c).
// Env YF=1 (with YN=1 CASED=1): conjecture YF (case D, k2 by Y != X: k2 is Y's first departure).
// Env YN=1 (with CASED=1): conjecture YN (case D, k2 by Y != X: Y's entry into p is a first departure).
// Usage: ./litcp <n> <seconds> <seed> [s]   (s: seed actions "pv pb ev eb" on stdin)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
#define W 64   // bitset words: plans up to 4096 steps
#define MAXA 160
typedef struct { int pv, pb, ev, eb; } Act;
int n, N, allowflips = 0, fresh2 = 0, randplan = 0, cased = 0, rev = 0, yx = 0, v2mode = 0, ynmode = 0, v2tok = 0, yfmode = 0, vtok = 0, conjd = 0, star = 0, lapstar = 0, unpaid = 0, uw = 0; int *dist, *queue, *par, *pact;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
void randAct(Act *a) {
  a->pv = rnd() % n; a->pb = rnd() & 1;
  if (allowflips && rnd() % 10 == 0) { a->ev = a->pv; a->eb = !a->pb; return; }
  do a->ev = rnd() % n; while (a->ev == a->pv); a->eb = rnd() & 1;
}
int plan[4096], kind[4096];
double ev(Act *Y, int my, int *bestu, int *bestvis) {
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = 0; dist[0] = 0;
  while (h < t) { int u = queue[h++];
    for (int k = 0; k < my; k++) { Act *a = &Y[k];
      if (((u >> a->pv) & 1) != a->pb) continue;
      int v = a->eb ? (u | (1 << a->ev)) : (u & ~(1 << a->ev));
      if (dist[v] < 0) { dist[v] = dist[u] + 1; queue[t++] = v; par[v] = u; pact[v] = k; } } }
  int best = 0, mx = 0; *bestu = 0; *bestvis = 0;
  static int tokAt[64], lit_of_step_e[4096], lit_of_step_p[4096], cnt[64 * 64], tokOf[4096], lastMv[128], isChg[4096], lastDep[128 * 64], prevP[4096];
  for (int qi = 0; qi < t; qi++) { int u = queue[qi]; if (dist[u] > mx) mx = dist[u];
    if (dist[u] < 4) continue;
    // plan actions (forward order)
    int m = 0, w = u; while (w != 0) { plan[m++] = pact[w]; w = par[w]; }
    for (int i = 0; i < m / 2; i++) { int x = plan[i]; plan[i] = plan[m - 1 - i]; plan[m - 1 - i] = x; }
    if (randplan) {   // a uniformly random predecessor at each BFS layer instead of the BFS parent
      int v = u;
      for (int i = m - 1; i >= 0; i--) { int cw[2 * MAXA], ck[2 * MAXA], nc = 0;
        for (int k = 0; k < my; k++) { Act *a = &Y[k];
          if (((v >> a->ev) & 1) != a->eb) continue;
          for (int bit = 0; bit < 2; bit++) { int w2 = (v & ~(1 << a->ev)) | (bit << a->ev);
            if (dist[w2] != dist[v] - 1 || ((w2 >> a->pv) & 1) != a->pb) continue;
            cw[nc] = w2; ck[nc++] = k; } }
        int r = rnd() % nc; plan[i] = ck[r]; v = cw[r]; } }
    // regression from the full goal u
    int R[32]; for (int v = 0; v < n; v++) R[v] = (u >> v) & 1;           // -1 = not pending
    for (int i = m - 1; i >= 0; i--) { Act *a = &Y[plan[i]];
      R[a->ev] = -1;
      if (R[a->pv] == a->pb) kind[i] = 1; else { kind[i] = 0; R[a->pv] = a->pb; } }
    // forward token simulation with identities
    int ntok = 0; for (int i = 0; i < 64 * 2 * n; i++) cnt[i] = -1;    // cnt[T][l] = last successor of T from l
    for (int l = 0; l < 2 * n; l++) tokAt[l] = -1;
    for (int q = 0; q < 128; q++) lastMv[q] = -1;
    for (int q = 0; q < 128 * 64; q++) lastDep[q] = -1;
    for (int v = 0; v < n; v++) if (R[v] >= 0) { int l = 2 * v + R[v]; tokAt[l] = ntok; ntok++; }
    int litlast[64], prevchg[64], lastv[32], nfd = 0, viol = 0, minw = 99, nchg = 0, nw = (m + 63) / 64;
    static uint64_t below[4096][W], nov[W];
    for (int q = 0; q < nw; q++) nov[q] = 0; for (int v = 0; v < n; v++) lastv[v] = -1;
    for (int l = 0; l < 2 * n; l++) { litlast[l] = -1; prevchg[l] = -1; }
    for (int i = 0; i < m; i++) { Act *a = &Y[plan[i]]; int lp = 2 * a->pv + a->pb, le = 2 * a->ev + a->eb, T;
      for (int q = 0; q < nw; q++) below[i][q] = 0; below[i][i / 64] |= 1ULL << (i % 64);
      prevP[i] = lastv[a->pv];   // the last event on var(pre) before step i
      { int vs[2] = {a->pv, a->ev}; for (int z = 0; z < 2; z++) { int v = vs[z]; if (z == 1 && v == vs[0]) break;
          if (lastv[v] >= 0) for (int q = 0; q < nw; q++) below[i][q] |= below[lastv[v]][q]; lastv[v] = i; } }
      if (kind[i] == 0) { T = tokAt[lp]; tokAt[lp] = -1;
        if (T < 0 || T >= 64) return -1;
        int fresh = cnt[T * 2 * n + lp] < 0;
        if (fresh) { nfd++; nov[i / 64] |= 1ULL << (i % 64); }   // first departure
        cnt[T * 2 * n + lp] = le;
        isChg[i] = litlast[lp] >= 0 && litlast[lp] != le;
        if (lapstar) { int a = lastDep[T * 2 * n + lp];
          if (a >= 0) {   // LapStar: consecutive departures a < i of T from lp; witness in past(i) minus past(a-)
            int am = prevP[a], w = 0;
            int top = unpaid ? a : i;   // Lemma U: the witness must already lie below a
            int walkfd = 0;             // Lemma UW: only counts if T's walk from a to i has no first departure
            if (uw) for (int j = a + 1; j < i && !walkfd; j++)
              if (kind[j] == 0 && tokOf[j] == T && ((nov[j / 64] >> (j % 64)) & 1)) walkfd = 1;
            if (!walkfd) {
            for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[top][q] & ~(am >= 0 ? below[am][q] : 0ULL) & nov[q]);
            if (w < minw) minw = w; if (!w) viol++; } }
          lastDep[T * 2 * n + lp] = i; }
        if (v2tok) { int a = lastDep[T * 2 * n + lp];
          if (a >= 0 && lit_of_step_e[a] != le) {     // token-level change of T at lp
            int b = lit_of_step_e[a], dd = -1, c = -1, v2 = -1, w = 0, pv = lp / 2, ev = le / 2;
            for (int j = a + 1; j < i && dd < 0; j++)
              if (kind[j] == 0 && tokOf[j] == T && 2 * Y[plan[j]].pv + Y[plan[j]].pb == b) dd = j;
            if (dd >= 0 && !((nov[dd / 64] >> (dd % 64)) & 1)) {   // case D: T leaves b by a repeat
              for (int j = a + 1; j < i && c < 0; j++) if (Y[plan[j]].pv == pv || Y[plan[j]].ev == pv) c = j;
              for (int j = i - 1; j >= 0 && v2 < 0; j--) if (Y[plan[j]].pv == ev || Y[plan[j]].ev == ev) v2 = j;
              if (c >= 0 && v2 >= 0) {
                if (vtok) { for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[v2][q] & ~below[a][q] & nov[q]); }
                else if ((nov[c / 64] >> (c % 64)) & 1) w = 1;
                else for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[v2][q] & ~below[c][q] & nov[q]);
                if (w < minw) minw = w; if (!w) viol++; } } }
          lastDep[T * 2 * n + lp] = i; }
        if (rev && !fresh && lastMv[T] >= 0 && isChg[lastMv[T]] && lit_of_step_e[lastMv[T]] == lp) {
          // conjecture R': T entered lp by a literal-level change a and now leaves by a repeat departure
          int a = lastMv[T], w = 0;
          for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[i][q] & ~below[a][q] & nov[q]);
          if (w < minw) minw = w; if (!w) viol++; }
        lastMv[T] = i;
        if (litlast[lp] >= 0 && litlast[lp] != le) {     // literal-level choice change
          nchg++;
          if (prevchg[lp] >= 0 && v2mode) { int k1 = prevchg[lp];
            int dd = -1;            // X's first departure from b = eff(k1) after k1 (case D: a repeat)
            for (int j = k1 + 1; j < i && dd < 0; j++)
              if (kind[j] == 0 && tokOf[j] == tokOf[k1] && 2 * Y[plan[j]].pv + Y[plan[j]].pb == lit_of_step_e[k1]) dd = j;
            if (tokOf[k1] == T && dd >= 0 && !((nov[dd / 64] >> (dd % 64)) & 1)) {   // conjecture V2 (case D): c = first var(p) event after k1,
              int pv = lp / 2, ev = le / 2, c = -1, v2 = -1, w = 0;   // v2 = last var(e2) event before i
              for (int j = k1 + 1; j < i && c < 0; j++) if (Y[plan[j]].pv == pv || Y[plan[j]].ev == pv) c = j;
              for (int j = i - 1; j >= 0 && v2 < 0; j--) if (Y[plan[j]].pv == ev || Y[plan[j]].ev == ev) v2 = j;
              if (c >= 0 && v2 >= 0) {
                if ((nov[c / 64] >> (c % 64)) & 1) w = 1;
                else for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[v2][q] & ~below[c][q] & nov[q]);
                if (w < minw) minw = w; if (!w) viol++; } } }
          if (prevchg[lp] >= 0 && !rev && !v2mode && !v2tok && !lapstar) { int k1 = prevchg[lp], w = 0, isD = 1;
            if (cased) {   // case D: k1's token leaves eff(k1) inside Delta
              isD = 0;
              for (int j = k1 + 1; j < i && !isD; j++)
                if (((below[i][j / 64] >> (j % 64)) & 1) && !((below[k1][j / 64] >> (j % 64)) & 1) && kind[j] == 0 &&
                    tokOf[j] == tokOf[k1] && 2 * Y[plan[j]].pv + Y[plan[j]].pb == lit_of_step_e[k1] &&
                    !((nov[j / 64] >> (j % 64)) & 1)) isD = 1;
              if (conjd) {   // ConjD (identity-free): some Delta step strictly between touches var(eff k1)
                int bv = lit_of_step_e[k1] / 2; isD = 0;
                for (int j = k1 + 1; j < i && !isD; j++)
                  if (((below[i][j / 64] >> (j % 64)) & 1) && (Y[plan[j]].pv == bv || Y[plan[j]].ev == bv)) isD = 1; }
              if (yx && tokOf[k1] != T) isD = 0;   // step-aside and return: k2 made by X
              if (ynmode && isD && tokOf[k1] != T) {   // conjecture YN: Y's entry into p is novel
                int y = -1;
                for (int j = i - 1; j > k1 && y < 0; j--)   // the event that put Y's identity on p
                  if (lit_of_step_e[j] == lp || (kind[j] == 1 && 2 * Y[plan[j]].pv + Y[plan[j]].pb == lp)) y = j;
                int w = (y >= 0 && ((nov[y / 64] >> (y % 64)) & 1)) ? 1 : 0;
                if (yfmode) w = fresh;   // conjecture YF: k2 is Y's first departure from p
                if (w < minw) minw = w; if (!w) viol++;
                isD = 0; }
              else if (ynmode) isD = 0; }
            if (isD && star) {   // ConjD*: witness in past(k2) minus past(k1-), k1- = last var(p) event before k1
              int km = prevP[k1];
              for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[i][q] & ~(km >= 0 ? below[km][q] : 0ULL) & nov[q]);
              if (w < minw) minw = w; if (!w) viol++; }
            else if (isD) {
            for (int q = 0; q < nw; q++) w += __builtin_popcountll(below[i][q] & ~below[k1][q] & nov[q]);
            if (w < minw) minw = w; if (!w) viol++; } }
          prevchg[lp] = i; }
        litlast[lp] = le; }
      else { T = ntok++; if (fresh2) tokAt[lp] = ntok++; if (ntok >= 64) return -1; nov[i / 64] |= 1ULL << (i % 64); }
      tokAt[le] = T; tokOf[i] = T; lit_of_step_e[i] = le; }
    if (viol) { static int shown = 0; if (shown++ < 5) { printf("CAUSAL-PAST SEP+ VIOLATION far=");
        for (int v = n - 1; v >= 0; v--) putchar('0' + ((u >> v) & 1));
        printf("\nactions:"); for (int q = 0; q < my; q++) printf(" %s%d->%s%d", Y[q].pb ? "" : "~", Y[q].pv, Y[q].eb ? "" : "~", Y[q].ev);
        printf("\n"); fflush(stdout); } }
    int vis = 1000 * viol + 10 * (20 - (minw < 20 ? minw : 20)) + nchg;
    if (vis > best) { best = vis; *bestu = u; } }
  *bestvis = best;
  return best + mx / 1000.0;
}
int main(int argc, char **argv) {
  allowflips = getenv("FLIPS") != NULL; fresh2 = getenv("FRESH2") != NULL; randplan = getenv("RANDPLAN") != NULL; cased = getenv("CASED") != NULL; rev = getenv("REV") != NULL; yx = getenv("YX") != NULL; v2mode = getenv("V2") != NULL; ynmode = getenv("YN") != NULL; v2tok = getenv("V2TOK") != NULL || getenv("VTOK") != NULL; vtok = getenv("VTOK") != NULL; conjd = getenv("CONJD") != NULL; star = getenv("STAR") != NULL; lapstar = getenv("LAPSTAR") != NULL || getenv("UNPAID") != NULL || getenv("UW") != NULL; unpaid = getenv("UNPAID") != NULL || getenv("UW") != NULL; uw = getenv("UW") != NULL; yfmode = getenv("YF") != NULL;
  n = atoi(argv[1]); double secs = atof(argv[2]); X += atoi(argv[3]) * 7919ULL; N = 1 << n;
  for (int i = 0; i < 50; i++) rnd();
  dist = malloc(4 * N); queue = malloc(4 * N); par = malloc(4 * N); pact = malloc(4 * N);
  Act A[MAXA], B[MAXA], Best[MAXA]; int m = 2 * n, mb, mbest, bu, bv;
  if (argc > 4) { m = 0; while (m < MAXA && scanf("%d %d %d %d", &A[m].pv, &A[m].pb, &A[m].ev, &A[m].eb) == 4) m++; }
  else for (int i = 0; i < m; i++) randAct(&A[i]);
  double sc = ev(A, m, &bu, &bv), best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m;
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    double T = 1.0 * pow(0.03, ((clock() - c0) / (secs * CLOCKS_PER_SEC)));
    memcpy(B, A, sizeof(Act) * m); mb = m; int r = rnd() % 4;
    if (r == 0 && mb < MAXA) randAct(&B[mb++]);
    else if (r == 1 && mb > 1) { int k = rnd() % mb; B[k] = B[--mb]; }
    else { int k = rnd() % mb; if (rnd() & 1) randAct(&B[k]); else if (rnd() & 1) B[k].pb ^= 1; else B[k].eb ^= 1; }
    double s2 = ev(B, mb, &bu, &bv);
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { memcpy(A, B, sizeof(Act) * mb); m = mb; sc = s2;
      if (sc > best) { best = sc; memcpy(Best, A, sizeof(Act) * m); mbest = m; } }
    if (++it % 20000 == 0 && sc < best - 2) { memcpy(A, Best, sizeof(Act) * mbest); m = mbest; sc = best; }
  }
  ev(Best, mbest, &bu, &bv);
  printf("n=%d best score=%d (1000*violations + 10*(20-min witnesses) + changes)  ecc=%d far=", n, bv, (int)round((best - (int)best) * 1000));
  for (int v = n - 1; v >= 0; v--) putchar('0' + ((bu >> v) & 1));
  printf("\nactions:"); for (int k = 0; k < mbest; k++) printf(" %s%d->%s%d", Best[k].pb ? "" : "~", Best[k].pv, Best[k].eb ? "" : "~", Best[k].ev);
  printf("\n");
}
