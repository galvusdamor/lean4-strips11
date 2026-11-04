/* Priority-guided DFS schedulability for fixed walks; states are byte arrays (k <= 40, walk len <= 255). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MK 40
#define ML 256
int k, S, own[512], tw[512], len[MK], w[MK][ML]; double pr[MK][ML];
#define HB 22
uint64_t HM = (1ULL << HB) - 1, cnt = 0; uint8_t *keys; uint8_t *used;
static uint64_t hsh(const uint8_t *x) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < k; i++) { h ^= x[i]; h *= 1099511628211ULL; } return h; }
static int insert(const uint8_t *x) { uint64_t h = hsh(x) & HM; while (used[h]) { if (!memcmp(keys + h * MK, x, k)) return 0; h = (h + 1) & HM; } used[h] = 1; memcpy(keys + h * MK, x, k); cnt++; return 1; }
int main(void) {
  scanf("%d %d", &k, &S);
  for (int s = 0; s < S; s++) scanf("%d", &own[s]);
  for (int s = 0; s < S; s++) scanf("%d", &tw[s]);
  for (int t = 0; t < k; t++) { scanf("%d", &len[t]); for (int i = 0; i < len[t]; i++) scanf("%d", &w[t][i]); }
  for (int t = 0; t < k; t++) for (int i = 0; i < len[t]; i++) scanf("%lf", &pr[t][i]);
  keys = malloc((size_t)MK << HB); used = calloc(1ULL << HB, 1);
  uint8_t *stk = malloc((size_t)MK << HB); uint64_t sp = 0;
  uint8_t x[MK]; memset(x, 0, sizeof x); insert(x); memcpy(stk, x, k); sp = 1;
  while (sp) {
    sp--; memcpy(x, stk + sp * MK, k);
    int pos[MK], done = 1;
    for (int t = 0; t < k; t++) { pos[t] = w[t][x[t]]; if (x[t] + 1 < len[t]) done = 0; }
    if (done) { printf("1 %llu\n", (unsigned long long)cnt); return 0; }
    int cand[MK], nc = 0;
    for (int t = 0; t < k; t++) { if (x[t] + 1 >= len[t]) continue; int s = w[t][x[t] + 1], o = tw[s];
      if (o >= 0 && pos[own[o]] == o) continue; cand[nc++] = t; }
    for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) { int ta = cand[a], tb = cand[b];
      if (pr[ta][x[ta] + 1] < pr[tb][x[tb] + 1]) { cand[a] = tb; cand[b] = ta; } }
    for (int a = 0; a < nc; a++) { int t = cand[a]; x[t]++;
      if (insert(x)) { if (cnt > HM / 2) { printf("? %llu\n", (unsigned long long)cnt); return 0; } memcpy(stk + sp * MK, x, k); sp++; }
      x[t]--; }
  }
  printf("0 %llu\n", (unsigned long long)cnt); return 0;
}
