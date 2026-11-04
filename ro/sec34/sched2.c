/* Schedulability of fixed walks under MX rules (no alternation constraint).
 stdin: k S ; owner[S] ; twin[S] ; for each token: len w... ; out: 1/0 and states explored.
 DFS with a hash set of visited index tuples (5 bits per token, up to 25 tokens in 128 bits). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define MK 25
int k, S, own[256], tw[256], len[MK], w[MK][32]; double pr[MK][32];
#define HB 23
u128 *H; uint8_t *used; uint64_t HM = (1ULL << HB) - 1, cnt = 0;
static uint64_t hsh(u128 x) { uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64); a ^= b * 0x9E3779B97F4A7C15ULL; a ^= a >> 29; a *= 0xBF58476D1CE4E5B9ULL; a ^= a >> 32; return a; }
static int insert(u128 x) { uint64_t h = hsh(x) & HM; while (used[h]) { if (H[h] == x) return 0; h = (h + 1) & HM; } used[h] = 1; H[h] = x; cnt++; return 1; }
static int idx(u128 x, int t) { return (int)((x >> (5 * t)) & 31); }
u128 *stk; uint64_t sp = 0;
int main(void) {
  scanf("%d %d", &k, &S);
  for (int s = 0; s < S; s++) scanf("%d", &own[s]);
  for (int s = 0; s < S; s++) scanf("%d", &tw[s]);
  for (int t = 0; t < k; t++) { scanf("%d", &len[t]); for (int i = 0; i < len[t]; i++) scanf("%d", &w[t][i]); }
  for (int t = 0; t < k; t++) for (int i = 0; i < len[t]; i++) scanf("%lf", &pr[t][i]);
  H = malloc(sizeof(u128) << HB); used = calloc(1ULL << HB, 1); stk = malloc(sizeof(u128) * (1ULL << HB));
  u128 st = 0; insert(st); stk[sp++] = st;
  while (sp) {
    u128 x = stk[--sp]; int pos[MK]; int done = 1;
    for (int t = 0; t < k; t++) { int i = idx(x, t); pos[t] = w[t][i]; if (i + 1 < len[t]) done = 0; }
    if (done) { printf("1 %llu\n", (unsigned long long)cnt); return 0; }
    int cand[MK], nc = 0;
    for (int t = 0; t < k; t++) { int i = idx(x, t); if (i + 1 >= len[t]) continue;
      int s = w[t][i + 1], o = tw[s];
      if (o >= 0 && pos[own[o]] == o) continue; cand[nc++] = t; }
    /* push in decreasing priority so the smallest priority is popped first */
    for (int a = 0; a < nc; a++) for (int b = a + 1; b < nc; b++) { int ta = cand[a], tb = cand[b];
      if (pr[ta][idx(x, ta) + 1] < pr[tb][idx(x, tb) + 1]) { cand[a] = tb; cand[b] = ta; } }
    for (int a = 0; a < nc; a++) { int t = cand[a]; u128 y = x + ((u128)1 << (5 * t));
      if (insert(y)) { if (cnt > HM / 2) { printf("? %llu\n", (unsigned long long)cnt); return 0; } stk[sp++] = y; } }
  }
  printf("0 %llu\n", (unsigned long long)cnt); return 0;
}
