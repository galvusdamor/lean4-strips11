"""Search ladder runs that are lap-minimal (no single-token rescheduled lap deletion), i.e. potential
counterexamples to Conjecture LM.  Objective: number of deletable consecutive laps (minimise)."""
import sys, random, copy, subprocess
K = int(sys.argv[1]); seed = int(sys.argv[2]); iters = int(sys.argv[3])
sys.argv = [sys.argv[0], str(K), str(seed), '0']
src = open('ladder.py').read().split('found = None')[0]
exec(src)
from mutual import instance
gid = {}
for t, (nm, sts, a) in enumerate(toks):
    for st in sts: gid[(t, st)] = len(gid)
Sg = len(gid); ownr = [0] * Sg; twg = [-1] * Sg
for (t, st), g in gid.items():
    ownr[g] = t; o = twin.get((t, st))
    if o: twg[g] = gid[o]
def schedulable(W):
    inp = ['%d %d' % (k, Sg), ' '.join(map(str, ownr)), ' '.join(map(str, twg))]
    for t in range(k): inp.append(' '.join([str(len(W[t]))] + [str(gid[(t, x)]) for x, _ in W[t]]))
    for t in range(k): inp.append(' '.join('%.1f' % tm for _, tm in W[t]))
    out = subprocess.run(['./sched3'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
    return out[0] == '1'
def deletable(W, mv, limit=10**9):
    times = [[-1] for _ in range(k)]
    for i, (t, a, b) in enumerate(mv): times[t].append(i)
    WW = [list(zip(W[t], times[t])) for t in range(k)]
    cnt = 0
    for t in range(k):
        w = WW[t]
        for i in range(len(w)):
            j = next((j for j in range(i + 1, len(w)) if w[j][0] == w[i][0]), None)
            if j is None: continue
            W2 = list(WW); W2[t] = w[:i + 1] + w[j + 1:]
            if schedulable(W2):
                cnt += 1
                if cnt >= limit: return cnt
    return cnt
def evaluate(P):
    W = walks_of(P); mv = simulate(W, P['prio'])
    if mv is None: return 10**9, None, None
    return deletable(W, mv, limit=60), W, mv
best = (10**9, None)
P = params_random(); sc, W, mv = evaluate(P)
for it in range(iters):
    Q = mutate(P)
    if rng.random() < 0.3: Q = mutate(Q)
    s2, W2, mv2 = evaluate(Q)
    if s2 <= sc or rng.random() < 0.05 and s2 < 10**9: P, sc, W, mv = Q, s2, W2, mv2
    if sc < best[0]:
        best = (sc, (W, mv)); print('iter', it, 'deletable laps', sc, 'run length', len(mv) if mv else None, flush=True)
    if sc == 0: break
if best[0] == 0:
    W, mv = best[1]
    start = {(t, W[t][0]) for t in range(k)}
    inp = instance(toks, tw, start) + ' '.join(str(toks[t][1].index(W[t][-1])) for t in range(k)) + '\n'
    print('LAP-MINIMAL run length', len(mv), 'BFS shortest', subprocess.run(['./mxbfs2'], input=inp, capture_output=True, text=True).stdout.strip() if K <= 2 else 'n/a')
    for t in range(k): print(toks[t][0], ' '.join(W[t]))
