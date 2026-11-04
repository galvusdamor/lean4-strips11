// Period-p translation-invariant MX families (HANDOFF.md section 24): token i uses template
// i mod p (p = 1..3), so hub tokens and cycle tokens can alternate (doubling chains, section 24).
// Template pairing (c, s, d, s'): state s of every type-c token i is twinned with state s' of
// token i + d (type (c + d) mod p); pairings leaving 0..k-1 are dropped.  Each (type, state) is
// used by at most one pairing.  s_I: per pairing a side bit; unpaired states are in s_I iff they
// are the token's home.  Goals: per type, separate goals for the top and the bottom token.
// Annealing maximises  L(K)            (mode 0)
//                      L(K) - L(K - p) (mode 1, growth per period)
//                      second difference over periods (mode 2, convexity)
//                      choice changes of the BFS run for K tokens, cfd violations x 1000 (mode 3)
// Usage: ./mxp <p> <m> <K> <seconds> <seed> [mode]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXK 10
#define MAXM 7
#define MAXP 3
typedef struct { int arc[MAXP][MAXM][MAXM]; int pd[MAXP][MAXM], ps[MAXP][MAXM], side[MAXP][MAXM], in[MAXP][MAXM];
                 int home[MAXP], goal[MAXP], gtop, gbot; } Tpl;
int p, m, mode, K;
int *dist, *queue, *par, pw[MAXK + 2], goalc, runK;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
int L(Tpl *T, int k) {
  if (k < 2) return 0;
  int N = pw[k], partner[MAXK * MAXM], sI[MAXK * MAXM];
  for (int g = 0; g < k * m; g++) partner[g] = -1;
  for (int i = 0; i < k; i++) for (int s = 0; s < m; s++) { int c = i % p, d = T->pd[c][s];
    if (d && i + d < k) { int g = i * m + s, h = (i + d) * m + T->ps[c][s];
      partner[g] = h; partner[h] = g; sI[g] = T->side[c][s]; sI[h] = !T->side[c][s]; } }
  for (int g = 0; g < k * m; g++) if (partner[g] < 0) sI[g] = g % m == T->home[(g / m) % p];
  int goal = 0;
  for (int i = 0; i < k; i++) goal += (i == k - 1 ? T->gtop : i == 0 ? T->gbot : T->goal[i % p]) * pw[i];
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0, cnt[MAXK], opt[MAXK][MAXM], idx[MAXK] = {0};
  for (int a = 0; a < k; a++) { cnt[a] = 0; for (int s = 0; s < m; s++) if (sI[a * m + s]) opt[a][cnt[a]++] = s;
    if (!cnt[a]) return -1; }
  while (1) {
    int c = 0; for (int a = 0; a < k; a++) c += opt[a][idx[a]] * pw[a];
    if (dist[c] < 0) { dist[c] = 0; par[c] = -1; queue[t++] = c; }
    int a = 0; while (a < k && ++idx[a] == cnt[a]) idx[a++] = 0;
    if (a == k) break;
  }
  int pos[MAXK];
  goalc = goal; runK = k;
  while (h < t) { int u = queue[h++];
    if (u == goal) return dist[u];
    for (int a = 0, x = u; a < k; a++, x /= m) pos[a] = x % m;
    for (int a = 0; a < k; a++) for (int s2 = 0; s2 < m; s2++) {
      if (!T->arc[a % p][pos[a]][s2]) continue;
      int q = partner[a * m + s2];
      if (q >= 0 && pos[q / m] == q % m) continue;
      int w = u + (s2 - pos[a]) * pw[a];
      if (dist[w] < 0) { dist[w] = dist[u] + 1; par[w] = u; queue[t++] = w; } } }
  return -1;
}
// choice changes and violations of the choice-change lemma (cfd) in the BFS run of the last L()
int ccrun[100000];
int cfd(int len, int *cc) {
  int u = goalc, i = len; ccrun[i] = u; while (par[u] >= 0) { u = par[u]; ccrun[--i] = u; }
  static int last[MAXK * MAXM], prevnew[MAXK * MAXM], fdt[100000], fdg[100000]; int nfd = 0, bad = 0; *cc = 0;
  for (int g = 0; g < runK * m; g++) { last[g] = -1; prevnew[g] = -1; }
  for (int i = 1; i <= len; i++) for (int a = 0; a < runK; a++) {
    int p = (ccrun[i - 1] / pw[a]) % m, q = (ccrun[i] / pw[a]) % m; if (p == q) continue;
    int g = a * m + p, isnew = 0;
    if (last[g] < 0) { isnew = 1; fdt[nfd] = i; fdg[nfd++] = g; } else if (last[g] != q) { isnew = 1; (*cc)++; }
    if (isnew) { if (prevnew[g] >= 0) { int w = 0; for (int f = 0; f < nfd; f++) if (fdt[f] > prevnew[g] && fdt[f] < i && fdg[f] != g) w++;
        if (!w) bad++; }
      prevnew[g] = i; }
    last[g] = q; }
  return bad;
}
void unpair(Tpl *T, int c, int s) {  // remove the pairing that uses (type c, state s)
  if (T->pd[c][s]) { int c2 = (c + T->pd[c][s]) % p; T->in[c2][T->ps[c][s]] = -1; T->pd[c][s] = 0; }
  if (T->in[c][s] >= 0) { int src = T->in[c][s]; T->pd[src / MAXM][src % MAXM] = 0; T->in[c][s] = -1; }
}
void mutate(Tpl *T) {
  int r = rnd() % 7, c = rnd() % p, s = rnd() % m;
  if (r <= 1) { int s2 = rnd() % m; if (s2 != s) T->arc[c][s][s2] ^= 1; }
  else if (r == 2) { int d = 1 + rnd() % 3, c2 = (c + d) % p, s2 = rnd() % m;
    if (c2 == c && s2 == s) return;
    unpair(T, c, s); unpair(T, c2, s2);
    if (rnd() % 4) { T->pd[c][s] = d; T->ps[c][s] = s2; T->in[c2][s2] = c * MAXM + s; T->side[c][s] = rnd() & 1; } }
  else if (r == 3) T->side[c][s] ^= 1;
  else if (r == 4) T->goal[c] = rnd() % m;
  else if (r == 5) { if (rnd() & 1) T->gtop = rnd() % m; else T->gbot = rnd() % m; }
  else T->home[c] = rnd() % m;
}
double score(Tpl *T) {
  int a = L(T, K);
  if (mode == 3) { if (a < 0) return -1; int cc, v = cfd(a, &cc); if (v) printf("CFD VIOLATION\n");
    return 1000.0 * v + 10.0 * cc + a / 10.0; }
  if (!mode || a < 0) return a;
  int b = L(T, K - p);
  if (b < 0) return -1;
  if (mode == 1) return 10.0 * (a - b) + a / 10.0;
  int c = L(T, K - 2 * p);
  if (c < 0) return -1;
  return 10.0 * ((a - b) - (b - c)) + (a - b) + a / 100.0;
}
void show(Tpl *T) {
  printf("  L(2..%d) =", K + 1); for (int k = 2; k <= K + 1; k++) printf(" %d", L(T, k));
  { int a = L(T, K), cc = 0, v = a >= 0 ? cfd(a, &cc) : -1; printf("\n  K=%d: choice changes %d, cfd violations %d", K, cc, v); }
  printf("\n  top goal %d bottom goal %d\n", T->gtop, T->gbot);
  for (int c = 0; c < p; c++) { printf("  type %d: home %d goal %d\n", c, T->home[c], T->goal[c]);
    for (int s = 0; s < m; s++) { printf("    %d ->", s); for (int s2 = 0; s2 < m; s2++) if (T->arc[c][s][s2]) printf(" %d", s2);
      if (T->pd[c][s]) printf("   twin of state %d of token i+%d (s_I side: %s)", T->ps[c][s], T->pd[c][s], T->side[c][s] ? "here" : "there");
      printf("\n"); } }
}
int main(int argc, char **argv) {
  p = atoi(argv[1]); m = atoi(argv[2]); K = atoi(argv[3]); double secs = atof(argv[4]); X += atoi(argv[5]) * 7919ULL;
  mode = argc > 6 ? atoi(argv[6]) : 0;
  for (int i = 0; i < 50; i++) rnd();
  pw[0] = 1; for (int a = 1; a <= K + 1; a++) pw[a] = pw[a - 1] * m;
  dist = malloc(4L * pw[K + 1]); queue = malloc(4L * pw[K + 1]); par = malloc(4L * pw[K + 1]);
  Tpl A, B, Best; double best = -2; clock_t c0 = clock();
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    memset(&A, 0, sizeof A); for (int c = 0; c < MAXP; c++) for (int s = 0; s < MAXM; s++) A.in[c][s] = -1;
    for (int i = 0; i < 4 * m * p; i++) mutate(&A);
    double sc = score(&A); if (sc > best) { best = sc; Best = A; }
    for (long it = 0; it < 20000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double temp = (mode ? 20.0 : 2.0) * (1.0 - it / 20000.0) + 0.05;
      B = A; mutate(&B); double s2 = score(&B);
      if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { A = B; sc = s2;
        if (sc > best) { best = sc; Best = A; } } }
  }
  printf("p=%d m=%d K=%d mode=%d score=%.2f\n", p, m, K, mode, best);
  show(&Best);
}
