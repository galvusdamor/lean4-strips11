// lapfree.c (HANDOFF.md section 25): do isolated carousels ever *need* a lap?  Carousel model of
// carousel.c (R rings of length L, ring r holds K[r] tokens, twins = matching across rings, a
// position holds one token, twins not both occupied), restricted to isolated configurations.
// From a start S: (1) anonymous BFS distance d(T) to every reachable configuration T; (2) BFS over
// *labelled* configurations in which no token may re-enter its own start cell (so every token
// moves < 1 lap); d0(T) = min over labellings.  Reports gap = max_T d0(T) - d(T) (infinite if T is
// only reachable with a lap).  Annealing over twins and start maximises the gap (then ecc).
// With CAP = c (argument "cap<c>"): tokens may re-enter their start cell up to c times (c laps);
// the score is then the least c in 0..3 that preserves all distances (4 if none does).
// Usage: ./lapfree <R> <L> <k_1..k_R> <seconds> <seed> [noiso] [cap]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned long long u64;
int R, L, K[8], NP, NT, iso = 1; int twin[64]; u64 start;
static u64 X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
#define HB 22
typedef struct { u64 *k; int *v; int *used; int nused; } H;
void hinit(H *h) { h->k = malloc(sizeof(u64) << HB); h->v = malloc(sizeof(int) << HB); h->used = malloc(sizeof(int) << HB); h->nused = 0; for (int i = 0; i < 1 << HB; i++) h->k[i] = ~0ULL; }
void hclear(H *h) { for (int i = 0; i < h->nused; i++) h->k[h->used[i]] = ~0ULL; h->nused = 0; }
int hget(H *h, u64 key) { u64 i = (key * 0x9E3779B97F4A7C15ULL) >> (64 - HB); while (h->k[i] != ~0ULL) { if (h->k[i] == key) return h->v[i]; i = (i + 1) & ((1 << HB) - 1); } return -1; }
int hput(H *h, u64 key, int v) { u64 i = (key * 0x9E3779B97F4A7C15ULL) >> (64 - HB); while (h->k[i] != ~0ULL) { if (h->k[i] == key) { if (v < h->v[i]) h->v[i] = v; return 0; } i = (i + 1) & ((1 << HB) - 1); }
  if (h->nused >= (1 << HB) * 3 / 4) return -1; h->k[i] = key; h->v[i] = v; h->used[h->nused++] = i; return 1; }
H full, lab, best0;
int isoviol(u64 s) { int bad = 0;
  for (int r = 0; r < R; r++) { int first = -1;
    for (int i = 0; i < L; i++) if ((s >> (r * L + i)) & 1) { first = i; break; }
    if (first < 0) continue; int shield = 0, cnt = 0;
    for (int j = 1; j <= L; j++) { int i = (first + j) % L, p = r * L + i;
      if ((s >> p) & 1) { cnt++; if (!shield && !(cnt == 1 && i == first)) bad++; shield = 0; }
      else if (twin[p] >= 0 && ((s >> twin[p]) & 1)) shield = 1; } }
  return bad; }
int ok(u64 s) { return !iso || !isoviol(s); }
int valid(u64 s) { for (int p = 0; p < NP; p++) if (((s >> p) & 1) && twin[p] >= 0 && ((s >> twin[p]) & 1)) return 0; return 1; }
u64 *Q; int overflow;
int ecc;
int fullbfs(u64 s) { hclear(&full); int h = 0, t = 0, mx = 0; Q[t++] = s; hput(&full, s, 0);
  while (h < t) { u64 u = Q[h++]; int du = hget(&full, u); if (du > mx) mx = du;
    for (int p = 0; p < NP; p++) if ((u >> p) & 1) { int q = (p / L) * L + (p % L + 1) % L;
      if ((u >> q) & 1) continue; if (twin[q] >= 0 && ((u >> twin[q]) & 1)) continue;
      u64 w = (u & ~(1ULL << p)) | (1ULL << q); if (!ok(w)) continue;
      int r = hput(&full, w, du + 1); if (r < 0) { overflow = 1; return mx; } if (r > 0) Q[t++] = w; } }
  return mx; }
int spos[16];
int CAP = 0, lapsof[16];
u64 enc(int *pos) { u64 c = 0; for (int i = 0; i < NT; i++) c |= (u64)(pos[i] | lapsof[i] << 6) << (8 * i); return c; }
int cap;
int labbfs(u64 s) {   // labelled, each token re-enters its start cell at most cap times; min distance per anonymous set
  hclear(&lab); hclear(&best0); int n = 0; for (int p = 0; p < NP; p++) if ((s >> p) & 1) spos[n++] = p;
  for (int i = 0; i < NT; i++) lapsof[i] = 0;
  int h = 0, t = 0; Q[t++] = enc(spos); hput(&lab, Q[0], 0);
  while (h < t) { u64 c = Q[h++]; int dc = hget(&lab, c); int pos[16]; u64 set = 0;
    for (int i = 0; i < NT; i++) { pos[i] = (c >> (8 * i)) & 63; lapsof[i] = (c >> (8 * i + 6)) & 3; set |= 1ULL << pos[i]; }
    hput(&best0, set, dc);
    for (int i = 0; i < NT; i++) { int p = pos[i], q = (p / L) * L + (p % L + 1) % L;
      if ((q == spos[i] && lapsof[i] >= cap) || ((set >> q) & 1)) continue; if (twin[q] >= 0 && ((set >> twin[q]) & 1)) continue;
      u64 w = (set & ~(1ULL << p)) | (1ULL << q); if (!ok(w)) continue;
      int ol = lapsof[i]; if (q == spos[i]) lapsof[i]++;
      pos[i] = q; u64 c2 = enc(pos); pos[i] = p; lapsof[i] = ol;
      int r = hput(&lab, c2, dc + 1); if (r < 0) { overflow = 1; return 0; } if (r > 0) Q[t++] = c2; } }
  return 0; }
int gapT; u64 worstT;
double score(u64 s) {
  if (!valid(s)) return -1000; if (iso) { int v = isoviol(s); if (v) return -10.0 * v; }
  overflow = 0; ecc = fullbfs(s); if (overflow) return -1;
  int gap = 0; worstT = 0;
  for (cap = 0; cap <= (CAP ? 3 : 0); cap++) { labbfs(s); if (overflow) return -1; gap = 0;
    for (int i = 0; i < full.nused; i++) { u64 T = full.k[full.used[i]]; int d = full.v[full.used[i]], d0 = hget(&best0, T);
      int g = d0 < 0 ? 1000 : d0 - d; if (g > gap) { gap = g; worstT = T; } }
    if (!gap) break; }
  if (CAP) { gapT = cap; return 100.0 * cap + ecc; }
  gapT = gap; return 100.0 * gap + ecc;
}
u64 randconf() { for (int tries = 0; tries < 1000; tries++) { u64 s = 0;
    for (int r = 0; r < R; r++) { int c = 0; while (c < K[r]) { int i = rnd() % L; if (!((s >> (r * L + i)) & 1)) { s |= 1ULL << (r * L + i); c++; } } }
    if (valid(s)) return s; } return 0; }
void show(u64 s) { for (int r = 0; r < R; r++) { printf("   ring %d:", r); for (int i = 0; i < L; i++) { int p = r * L + i;
      printf(" %c", (s >> p) & 1 ? 'X' : '.'); if (twin[p] >= 0) printf("%d.%d", twin[p] / L, twin[p] % L); else printf("   "); } printf("\n"); } }
int main(int argc, char **argv) {
  R = atoi(argv[1]); L = atoi(argv[2]); NT = 0; for (int r = 0; r < R; r++) { K[r] = atoi(argv[3 + r]); NT += K[r]; }
  double secs = atof(argv[3 + R]); X += atoi(argv[4 + R]) * 7919ULL; NP = R * L;
  for (int a = 5 + R; a < argc; a++) { if (!strcmp(argv[a], "noiso")) iso = 0; if (!strcmp(argv[a], "cap")) CAP = 1; }
  for (int i = 0; i < 50; i++) rnd();
  hinit(&full); hinit(&lab); hinit(&best0); Q = malloc(sizeof(u64) << HB);
  for (int p = 0; p < NP; p++) twin[p] = -1;
  for (int i = 0; i < NP; i++) { int a = rnd() % NP, b = rnd() % NP; if (a / L != b / L && twin[a] < 0 && twin[b] < 0) { twin[a] = b; twin[b] = a; } }
  start = randconf(); double sc = start ? score(start) : -1000, best = sc; int bt[64], bgap = gapT, becc = ecc; u64 bs = start, bT = worstT; memcpy(bt, twin, sizeof twin);
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    int ot[64]; memcpy(ot, twin, sizeof twin); u64 os = start; int rr = rnd() % 3;
    if (rr == 0) { int a = rnd() % NP, b = rnd() % NP; if (twin[a] >= 0) { twin[twin[a]] = -1; twin[a] = -1; } if (twin[b] >= 0) { twin[twin[b]] = -1; twin[b] = -1; }
      if (a / L != b / L && rnd() % 5) { twin[a] = b; twin[b] = a; } }
    else { int r = rnd() % R, i = rnd() % L, j = rnd() % L; int p = r * L + i, q = r * L + j;
      if (((start >> p) & 1) && !((start >> q) & 1)) start = (start & ~(1ULL << p)) | (1ULL << q); }
    double s2 = score(start); it++;
    double temp = 3.0 * (1.0 - (double)(clock() - c0) / (secs * CLOCKS_PER_SEC)) + 0.05;
    if (s2 >= sc || exp((s2 - sc) / temp) * 1e6 > rnd() % 1000000) { sc = s2; if (sc > best) { best = sc; memcpy(bt, twin, sizeof twin); bs = start; bgap = gapT; becc = ecc; bT = worstT; } }
    else { memcpy(twin, ot, sizeof twin); start = os; } }
  printf("R=%d L=%d K=", R, L); for (int r = 0; r < R; r++) printf("%d ", K[r]);
  printf("iso=%d cap=%d evals=%ld  best: gap=%d ecc=%d (laps/token %.2f)\n", iso, CAP, it, bgap, becc, becc / (double)(NT * L));
  memcpy(twin, bt, sizeof twin); printf("  start:\n"); show(bs); if (bgap) { printf("  worst target:\n"); show(bT); }
}
