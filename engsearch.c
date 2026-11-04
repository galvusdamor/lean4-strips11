// Engine search (HANDOFF.md section 16).  Hub: m variables with random actions (genome), plus two
// entry actions  e+ -> c1  and  e- -> ~c1  from hub literals into a two-lane track c1..cL
// (arcs ci -> ci+1, ~ci -> ~ci+1).  Goal: a hub goal template (0/1/don't care) and the track
// alternating with + at cL.  Start 0^n.  Score D = f(L2) - f(L1) with L2 = L1 + 2 (cost of one
// more +/- emission pair); both must be solvable.
// Usage: ./engsearch <m> <L1> <seconds> <seed>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MAXA 64
typedef struct { int pv, pb, ev, eb; } Act;
int m, L1; int *dist, *queue;
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
typedef struct { Act a[MAXA]; int na; int ep, epb, em, emb; int g[8]; } Eng;
void randAct(Act *a) {
  a->pv = rnd() % m; a->pb = rnd() & 1;
  if (rnd() % 10 == 0) { a->ev = a->pv; a->eb = !a->pb; return; }
  do a->ev = rnd() % m; while (a->ev == a->pv); a->eb = rnd() & 1;
}
int f(Eng *E, int L) {
  int n = m + L, N = 1 << n, gm = 0, gv = 0;
  for (int v = 0; v < m; v++) if (E->g[v] != 2) { gm |= 1 << v; if (E->g[v]) gv |= 1 << v; }
  for (int i = 1; i <= L; i++) { int v = m + i - 1; gm |= 1 << v; if ((L - i) % 2 == 0) gv |= 1 << v; }
  for (int i = 0; i < N; i++) dist[i] = -1;
  int h = 0, t = 0; queue[t++] = 0; dist[0] = 0;
  while (h < t) { int u = queue[h++];
    if ((u & gm) == gv) return dist[u];
    for (int k = 0; k < E->na + 2 + 2 * (L - 1); k++) {
      int pv, pb, ev, eb;
      if (k < E->na) { pv = E->a[k].pv; pb = E->a[k].pb; ev = E->a[k].ev; eb = E->a[k].eb; }
      else if (k == E->na) { pv = E->ep; pb = E->epb; ev = m; eb = 1; }
      else if (k == E->na + 1) { pv = E->em; pb = E->emb; ev = m; eb = 0; }
      else { int j = k - E->na - 2; int i = j / 2; pv = m + i; ev = m + i + 1; pb = eb = j & 1; }
      if (((u >> pv) & 1) != pb) continue;
      int w = eb ? (u | (1 << ev)) : (u & ~(1 << ev));
      if (dist[w] < 0) { dist[w] = dist[u] + 1; queue[t++] = w; } } }
  return -1;
}
int score(Eng *E) { int a = f(E, L1); if (a < 0) return -1; int b = f(E, L1 + 2); if (b < 0) return -1; return b - a; }
void mutate(Eng *E) {
  int r = rnd() % 6;
  if (r == 0 && E->na < MAXA) randAct(&E->a[E->na++]);
  else if (r == 1 && E->na > 1) { int k = rnd() % E->na; E->a[k] = E->a[--E->na]; }
  else if (r == 2) randAct(&E->a[rnd() % E->na]);
  else if (r == 3) { if (rnd() & 1) { E->ep = rnd() % m; E->epb = rnd() & 1; } else { E->em = rnd() % m; E->emb = rnd() & 1; } }
  else if (r == 4) E->g[rnd() % m] = rnd() % 3;
  else { int k = rnd() % E->na; if (rnd() & 1) E->a[k].pb ^= 1; else E->a[k].eb ^= 1; }
}
int main(int argc, char **argv) {
  m = atoi(argv[1]); L1 = atoi(argv[2]); double secs = atof(argv[3]); X += atoi(argv[4]) * 7919ULL;
  for (int i = 0; i < 50; i++) rnd();
  int N = 1 << (m + L1 + 4); dist = malloc(4 * N); queue = malloc(4 * N);
  Eng A, B, Best; int best = -2; clock_t c0 = clock();
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    A.na = 2 * m; for (int i = 0; i < A.na; i++) randAct(&A.a[i]);
    A.ep = rnd() % m; A.epb = rnd() & 1; A.em = rnd() % m; A.emb = rnd() & 1;
    for (int v = 0; v < m; v++) A.g[v] = rnd() % 3;
    int sc = score(&A);
    for (long it = 0; it < 30000 && (clock() - c0) < secs * CLOCKS_PER_SEC; it++) {
      double T = 3.0 * (1.0 - it / 30000.0) + 0.05;
      B = A; mutate(&B); int s2 = score(&B);
      if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { A = B; sc = s2;
        if (sc > best) { best = sc; Best = A; } } }
  }
  printf("m=%d L1=%d D=%d  f(L) for L=1..%d:", m, L1, best, L1 + 4);
  for (int L = 1; L <= L1 + 4; L++) printf(" %d", f(&Best, L));
  printf("\n  e+=%s%d e-=%s%d goal=", Best.epb ? "" : "~", Best.ep, Best.emb ? "" : "~", Best.em);
  for (int v = 0; v < m; v++) putchar("01-"[Best.g[v]]);
  printf("\n  hub:"); for (int k = 0; k < Best.na; k++) printf(" %s%d->%s%d", Best.a[k].pb ? "" : "~", Best.a[k].pv, Best.a[k].eb ? "" : "~", Best.a[k].ev);
  printf("\n");
}
