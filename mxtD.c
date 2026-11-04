// mxtD.c: mxt.c with twins to levels i+1..i+D (HANDOFF.md section 16).
// Translation-invariant MX families (HANDOFF.md section 13).  Every token i = 0..k-1 has the
// same digraph on m template states.  A template pairing (s, d, s') twins state s of token i
// with state s' of token i+d (d = 1, 2) for all i; pairings that leave 0..k-1 are dropped, the
// state is then unpaired.  Each template state is used by at most one pairing (as s or s').
// s_I: per pairing a side bit; unpaired states are in s_I iff they are the token's home.
// Goals: template goal for all tokens, separate goals for the top token and the bottom token.
// Simulated annealing maximises L(K) (mode 0) or L(K) - L(K-1) with L(K-1) >= 0 (mode 1);
// L(2..K+1) is printed.  Usage: ./mxtD <m> <K> <seconds> <seed> [mode] [max offset D, default 2]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXK 9
#define MAXM 8
int DMAX = 2;
typedef struct { int arc[MAXM][MAXM]; int pd[MAXM], ps[MAXM], up[MAXM], side[MAXM];
                 int home, goal, gtop, gbot; } Tpl;   // pd[s]: d>0 pairs s with state ps[s] of i+d
int m, mode;
int *dist, *queue, pw[MAXK + 2];
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
int L(Tpl *T, int k) {
  int N = pw[k], partner[MAXK * MAXM], sI[MAXK * MAXM];
  for (int g = 0; g < k * m; g++) partner[g] = -1;
  for (int i = 0; i < k; i++) for (int s = 0; s < m; s++) if (T->pd[s] && i + T->pd[s] < k) {
    int g = i * m + s, h = (i + T->pd[s]) * m + T->ps[s];
    partner[g] = h; partner[h] = g; sI[g] = T->side[s]; sI[h] = !T->side[s]; }
  for (int g = 0; g < k * m; g++) if (partner[g] < 0) sI[g] = g % m == T->home;
  int goal = 0;
  for (int i = 0; i < k; i++) goal += (i == k - 1 ? T->gtop : i == 0 ? T->gbot : T->goal) * pw[i];
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, cnt[MAXK], opt[MAXK][MAXM], idx[MAXK] = {0};
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (sI[a * m + s]) opt[a][cnt[a]++] = s;
    if (!cnt[a]) return -1; }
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
      if (!T->arc[pos[a]][s2]) continue;
      int p = partner[a * m + s2];
      if (p >= 0 && pos[p / m] == p % m) continue;
      int w = u + (s2 - pos[a]) * pw[a];
      if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } }
  return -1;
}
void unpair(Tpl *T, int s) {  // remove the pairing that uses template state s
  if (T->pd[s]) { T->up[T->ps[s]] = -1; T->pd[s] = 0; }
  else if (T->up[s] >= 0) { T->pd[T->up[s]] = 0; T->up[s] = -1; }
}
void mutate(Tpl *T) {
  int r = rnd() % 7, s = rnd() % m;
  if (r <= 1) { int s2 = rnd() % m; if (s2 != s) T->arc[s][s2] ^= 1; }
  else if (r == 2) { int s2 = rnd() % m; if (s2 == s) return; unpair(T, s); unpair(T, s2);
    if (rnd() % 4) { T->pd[s] = 1 + rnd() % DMAX; T->ps[s] = s2; T->up[s2] = s; T->side[s] = rnd() & 1; } }
  else if (r == 3) T->side[s] ^= 1;
  else if (r == 4) T->goal = rnd() % m;
  else if (r == 5) { if (rnd() & 1) T->gtop = rnd() % m; else T->gbot = rnd() % m; }
  else T->home = rnd() % m;
}
int K;
int score(Tpl *T) {
  int a = L(T, K);
  if (!mode || a < 0) return a;
  int b = L(T, K - 1);
  return b < 0 ? -1 : 10 * (a - b) + a / 10;
}
int main(int argc, char **argv) {
  m = atoi(argv[1]); K = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL;
  mode = argc > 5 ? atoi(argv[5]) : 0; DMAX = argc > 6 ? atoi(argv[6]) : 2;
  for (int i = 0; i < 50; i++) rnd();
  pw[0] = 1; for (int a = 1; a <= K + 1; a++) pw[a] = pw[a - 1] * m;
  dist = malloc(4 * pw[K + 1]); queue = malloc(4 * pw[K + 1]);
  Tpl A, B, Best; int best = -2; clock_t c0 = clock();
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    memset(&A, 0, sizeof A); for (int s = 0; s < m; s++) A.up[s] = -1;
    for (int i = 0; i < 4 * m; i++) mutate(&A);
    int sc = score(&A); if (sc > best) { best = sc; Best = A; }
    for (long it = 0; it < 20000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = (mode ? 20.0 : 2.0) * (1.0 - it / 20000.0) + 0.05;
      B = A; mutate(&B); int s2 = score(&B);
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { A = B; sc = s2;
        if (sc > best) { best = sc; Best = A; } } }
  }
  printf("m=%d K=%d mode=%d  L(2..%d) =", m, K, mode, K + 1);
  for (int k = 2; k <= K + 1; k++) printf(" %d", L(&Best, k));
  printf("\n  home %d goal %d top %d bottom %d\n", Best.home, Best.goal, Best.gtop, Best.gbot);
  for (int s = 0; s < m; s++) { printf("  %d ->", s); for (int s2 = 0; s2 < m; s2++) if (Best.arc[s][s2]) printf(" %d", s2);
    if (Best.pd[s]) printf("   twin of state %d of token i+%d (s_I side: %s)", Best.ps[s], Best.pd[s], Best.side[s] ? "here" : "there");
    printf("\n"); }
}
