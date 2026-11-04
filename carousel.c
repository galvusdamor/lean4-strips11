// Carousel TX (HANDOFF.md section 23, obstruction II): R directed rings of length L, ring r holds
// k_r anonymous tokens that move forward one position at a time; a position may hold one token;
// twin pairs (a matching on all positions, across or within rings) may not both be occupied.
// Fixed start configuration; score = eccentricity (longest shortest path to any reachable
// configuration with the same token counts), reported as laps per token: ecc / (sum_r k_r * L).
// Annealing over the twin matching and the start configuration.
// With a final argument "iso" only *isolated* configurations are allowed (HANDOFF.md section 24):
// between any two consecutive tokens of a ring lies a position whose twin is occupied.  By the
// clone lemma this holds for every token that moved more than 2n times since its last split.
// With "isofull" (HANDOFF.md section 25): distances are those of the FULL configuration graph, but only
// targets reachable by a shortest path through isolated configurations count.  This is the exact
// constraint on a carousel piece of a shortest TG run (shortest overall, isolated throughout).
// With "isofull conv" the score is the largest number of convoys on a BFS-tree isolated shortest path.
// Usage: ./carousel <R> <L> <k_1..k_R> <seconds> <seed> [iso|isofull [conv]]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned long long u64;
int R, L, K[8], NP; int twin[64]; u64 start;
static u64 X = 88172645463325252ULL;
static unsigned rnd() { X ^= X << 13; X ^= X >> 7; X ^= X << 17; return (unsigned)X; }
// hash set of configurations -> distance
#define HB 24
u64 *hk; int *hv; int hsize = 1 << HB;
int hget(u64 k) { u64 h = (k * 0x9E3779B97F4A7C15ULL) >> (64 - HB); while (hk[h] != ~0ULL) { if (hk[h] == k) return hv[h]; h = (h + 1) & (hsize - 1); } return -1; }
void hput(u64 k, int v) { u64 h = (k * 0x9E3779B97F4A7C15ULL) >> (64 - HB); while (hk[h] != ~0ULL) h = (h + 1) & (hsize - 1); hk[h] = k; hv[h] = v; }
u64 *queue; int *used; int nused; int iso;
int isoviol(u64 s);
int isolated(u64 s) { return iso != 1 || !isoviol(s); }
int isoviol(u64 s) {   // number of ring gaps without a shield
  int bad = 0;
  for (int r = 0; r < R; r++) {
    int first = -1;
    for (int i = 0; i < L; i++) if ((s >> (r * L + i)) & 1) { first = i; break; }
    if (first < 0) continue;
    int shield = 0, cnt = 0;   // walk once around from the first token; check every gap
    for (int j = 1; j <= L; j++) { int i = (first + j) % L, p = r * L + i;
      if ((s >> p) & 1) { cnt++; if (!shield && !(cnt == 1 && i == first)) bad++; shield = 0; }
      else if (twin[p] >= 0 && ((s >> twin[p]) & 1)) shield = 1; }
  }
  return bad;
}
int *qd; unsigned char *good; u64 *lastside; int *conv; int convmode, maxconv;
int ecc(u64 s, long *nstates) {   // hv = queue index; qd = distance
  for (int i = 0; i < nused; i++) hk[used[i]] = ~0ULL;   // reset only touched slots
  nused = 0;
  int h = 0, t = 0, mx = 0; queue[t] = s; qd[t] = 0;
  { u64 hh = (s * 0x9E3779B97F4A7C15ULL) >> (64 - HB); while (hk[hh] != ~0ULL) hh = (hh + 1) & (hsize - 1); hk[hh] = s; hv[hh] = t; used[nused++] = hh; } t++;
  while (h < t) { u64 u = queue[h]; int du = qd[h++]; if (du > mx) mx = du;
    for (int p = 0; p < NP; p++) if ((u >> p) & 1) {
      int r = p / L, q = r * L + (p % L + 1) % L;
      if ((u >> q) & 1) continue;
      u64 w = (u & ~(1ULL << p)) | (1ULL << q);
      int tw = twin[q]; if (tw >= 0 && tw != p && ((w >> tw) & 1)) continue;
      if (!isolated(w)) continue;
      if (hget(w) < 0) { u64 hh = (w * 0x9E3779B97F4A7C15ULL) >> (64 - HB); while (hk[hh] != ~0ULL) hh = (hh + 1) & (hsize - 1);
        if (t >= (1 << 23)) { *nstates = t; return mx; }
        hk[hh] = w; hv[hh] = t; used[nused++] = hh; queue[t] = w; qd[t++] = du + 1; } } }
  *nstates = t;
  if (iso != 2) return mx;
  // isofull: farthest configuration reachable by a shortest path of the FULL graph through isolated configurations only
  for (int i = 0; i < t; i++) good[i] = 0; good[0] = 1; mx = 0; maxconv = 0; lastside[0] = 0; conv[0] = 0;
  for (int i = 0; i < t; i++) if (good[i]) { u64 u = queue[i]; if (qd[i] > mx) mx = qd[i]; if (conv[i] > maxconv) maxconv = conv[i];
    for (int p = 0; p < NP; p++) if ((u >> p) & 1) {
      int r = p / L, q = r * L + (p % L + 1) % L;
      if ((u >> q) & 1) continue;
      u64 w = (u & ~(1ULL << p)) | (1ULL << q);
      int tw = twin[q]; if (tw >= 0 && tw != p && ((w >> tw) & 1)) continue;
      int j = hget(w); if (j >= 0 && qd[j] == qd[i] + 1 && !good[j] && !isoviol(w)) { good[j] = 1;
        // convoy bookkeeping along the BFS-tree path: 2 bits per variable (indexed by its lower cell)
        u64 ls = lastside[i]; int cv = conv[i];
        if (twin[q] >= 0) { int lo = q < twin[q] ? q : twin[q], side = q < twin[q] ? 1 : 2; int vi = 0; for (int z = 0; z < lo; z++) if (twin[z] > z) vi++;
          int old = (ls >> (2 * vi)) & 3; if (old == side) cv++; ls = (ls & ~(3ULL << (2 * vi))) | ((u64)side << (2 * vi)); }
        lastside[j] = ls; conv[j] = cv; } } }
  return convmode ? maxconv : mx;
}
int valid(u64 s) { for (int p = 0; p < NP; p++) if (((s >> p) & 1) && twin[p] >= 0 && ((s >> twin[p]) & 1)) return 0; return 1; }
double score(u64 s, long *ns) {   // eccentricity; non-isolated starts get minus their unshielded gaps
  if (!valid(s)) return -1000;
  if (iso) { int v = isoviol(s); if (v) return -10.0 * v; }
  return ecc(s, ns);
}
u64 randconf() { for (int tries = 0; tries < 1000; tries++) { u64 s = 0;
    for (int r = 0; r < R; r++) { int c = 0; while (c < K[r]) { int i = rnd() % L; if (!((s >> (r * L + i)) & 1)) { s |= 1ULL << (r * L + i); c++; } } }
    if (valid(s)) return s; } return 0; }
int main(int argc, char **argv) {
  R = atoi(argv[1]); L = atoi(argv[2]); for (int r = 0; r < R; r++) K[r] = atoi(argv[3 + r]);
  double secs = atof(argv[3 + R]); X += atoi(argv[4 + R]) * 7919ULL; NP = R * L;
  iso = argc > 5 + R ? (!strcmp(argv[5 + R], "iso") ? 1 : !strcmp(argv[5 + R], "isofull") ? 2 : 0) : 0;
  qd = malloc(sizeof(int) << 23); good = malloc(1 << 23); lastside = malloc(sizeof(u64) << 23); conv = malloc(sizeof(int) << 23);
  convmode = argc > 6 + R && !strcmp(argv[6 + R], "conv");
  for (int i = 0; i < 50; i++) rnd();
  hk = malloc(sizeof(u64) * hsize); hv = malloc(sizeof(int) * hsize); for (int i = 0; i < hsize; i++) hk[i] = ~0ULL;
  queue = malloc(sizeof(u64) << 23); used = malloc(sizeof(int) << 23); nused = 0;
  int tot = 0; for (int r = 0; r < R; r++) tot += K[r] * L;
  for (int p = 0; p < NP; p++) twin[p] = -1;
  for (int i = 0; i < NP; i++) { int a = rnd() % NP, b = rnd() % NP; if (a / L != b / L && twin[a] < 0 && twin[b] < 0) { twin[a] = b; twin[b] = a; } }
  start = randconf(); long ns; double sc = start ? score(start, &ns) : -1000, best = sc; int bt[64]; u64 bs = start; memcpy(bt, twin, sizeof twin);
  clock_t c0 = clock(); long it = 0;
  while ((clock() - c0) < secs * CLOCKS_PER_SEC) {
    int ot[64]; memcpy(ot, twin, sizeof twin); u64 os = start; int rr = rnd() % 3;
    if (rr == 0) { int a = rnd() % NP, b = rnd() % NP; if (twin[a] >= 0) { twin[twin[a]] = -1; twin[a] = -1; } if (twin[b] >= 0) { twin[twin[b]] = -1; twin[b] = -1; }
      if (a / L != b / L && rnd() % 5) { twin[a] = b; twin[b] = a; } }
    else { int p = rnd() % NP; if ((start >> p) & 1) { int r = p / L, q = r * L + rnd() % L; if (!((start >> q) & 1)) start = (start & ~(1ULL << p)) | (1ULL << q); } }
    double s2 = score(start, &ns);
    double T = 3.0 * (1 - (clock() - c0) / (secs * CLOCKS_PER_SEC)) + 0.05;
    if (s2 >= sc || exp((s2 - sc) / T) * 1e6 > rnd() % 1000000) { sc = s2; if (sc > best) { best = sc; memcpy(bt, twin, sizeof twin); bs = start; } }
    else { memcpy(twin, ot, sizeof twin); start = os; }
    it++;
  }
  printf("R=%d L=%d k=", R, L); for (int r = 0; r < R; r++) printf("%d%s", K[r], r + 1 < R ? "," : "");
  printf("%s  best ecc=%d  laps/token=%.2f  (iterations %ld)\n", iso == 2 ? " isofull" : iso ? " iso" : "", (int)best, best / tot, it);
  printf("  twins:"); for (int p = 0; p < NP; p++) if (bt[p] > p) printf(" %c%d-%c%d", 'A' + p / L, p % L, 'A' + bt[p] / L, bt[p] % L);
  printf("\n  start:"); for (int p = 0; p < NP; p++) if ((bs >> p) & 1) printf(" %c%d", 'A' + p / L, p % L); printf("\n");
}
