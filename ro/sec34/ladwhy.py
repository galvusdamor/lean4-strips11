"""For a live ladder run: for every consecutive lap (token X, state h), test the support paths
(A) arr(s1) ~> dep(rho) and (B) arr(rho) ~> dep(s2) in the trace minus the lap, and compare with
actual deletability (rescheduled)."""
import sys, random, subprocess
K = int(sys.argv[1]); seed = int(sys.argv[2])
sys.argv = [sys.argv[0], str(K), str(seed), '0']
exec(open('ladder.py').read().split('found = None')[0])
exec(open('ladlm.py').read().split('def deletable')[0].split("from mutual import instance")[1])
from collections import Counter
for tries in range(5000):
    P = params_random(); W = walks_of(P); mv = simulate(W, P['prio'])
    if mv: break
N = len(mv); print('run length', N)
pred = [[] for _ in range(N)]
last = {}; lastdep = {}
for i, (t, a, b) in enumerate(mv):
    if t in last: pred[i].append(last[t])
    if (t, b) in lockof and lockof[(t, b)] in lastdep: pred[i].append(lastdep[lockof[(t, b)]])
    if (t, a) in lockof: lastdep[lockof[(t, a)]] = i
    last[t] = i
succ = [[] for _ in range(N)]
for i in range(N):
    for p in pred[i]: succ[p].append(i)
def reach(src, dst, banned):
    if src in banned: return False
    seen = {src}; st = [src]
    while st:
        x = st.pop()
        if x == dst: return True
        for y in succ[x]:
            if y not in seen and y not in banned and y <= dst: seen.add(y); st.append(y)
    return False
stays = []
for t in range(k):
    L = []; arr = -1
    for i, (tt, a, b) in enumerate(mv):
        if tt == t: L.append((a, arr, i)); arr = i
    L.append((W[t][-1], arr, N)); stays.append(L)
times = [[-1] for _ in range(k)]
for i, (t, a, b) in enumerate(mv): times[t].append(i)
WW = [list(zip(W[t], times[t])) for t in range(k)]
stat = Counter()
for t in range(k):
    S = stays[t]
    for i in range(len(S)):
        j = next((j for j in range(i + 1, len(S)) if S[j][0] == S[i][0]), None)
        if j is None: continue
        h = S[i][0]; o = twin.get((t, h))
        rhos = [s for s in stays[o[0]] if s[0] == o[1] and s[1] > S[i][2] and s[2] < S[j][1]] if o else []
        lap = {x for x in range(S[i][2], S[j][1] + 1) if mv[x][0] == t}
        if len(rhos) != 1: A = B = 'n%d' % len(rhos)
        else:
            rho = rhos[0]
            A = 'A' if (S[i][1] >= 0 and reach(S[i][1], rho[2], lap)) else '-'
            B = 'B' if (S[j][2] < N and reach(rho[1], S[j][2], lap)) else '-'
        W2 = list(WW); W2[t] = WW[t][:i + 1] + WW[t][j + 1:]
        d = schedulable(W2)
        stat[(toks[t][0][0] if toks[t][0][0] in 'XYB' else 'c', A, B, 'del' if d else 'keep')] += 1
for key, v in sorted(stat.items()): print(key, v)
