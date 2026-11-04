"""Reroute-and-delete experiment on the fully twisted K=3 run, with priority-guided exact
schedulability (priorities = original move times)."""
import sys, subprocess
K_ = int(sys.argv[1]); seed_ = sys.argv[2]
sys.argv = [sys.argv[0], str(K_), seed_, '300']
exec(open('chainls.py').read().split('target = 2 * (K - 1)')[0])
target = 2 * (K - 1)
while True:
    P = params_random(); sc, mv, walks = score(P)
    for it in range(400):
        Q = mutate(P); s2, mv2, w2 = score(Q)
        if s2 >= sc: P, sc, mv, walks = Q, s2, mv2, w2
        if sc == target: break
    if sc == target: break
k = len(walks)
times = [[-1] for _ in range(k)]
for i, (t, a, b) in enumerate(mv): times[t].append(i)
W = [list(zip(walks[t], times[t])) for t in range(k)]
gid = {}
for t, (n, sts, a) in enumerate(toks):
    for st in sts: gid[(t, st)] = len(gid)
Sg = len(gid); ownr = [0] * Sg; twg = [-1] * Sg
for (t, st), g in gid.items():
    ownr[g] = t
    o = twin.get((t, st))
    if o: twg[g] = gid[o]
def schedulable(W):
    inp = ['%d %d' % (k, Sg), ' '.join(map(str, ownr)), ' '.join(map(str, twg))]
    for t in range(k): inp.append(' '.join([str(len(W[t]))] + [str(gid[(t, x)]) for x, _ in W[t]]))
    for t in range(k): inp.append(' '.join('%.1f' % tm for _, tm in W[t]))
    out = subprocess.run(['./sched3'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
    return out[0] == '1'
def total(W): return sum(len(w) - 1 for w in W)
print('start length', total(W), 'schedulable', schedulable(W), flush=True)
doublers = [t for t in range(k) if 'X' in toks[t][0] or 'T' in toks[t][0]]
def try_delete(W):
    for t in range(k):
        w = W[t]
        for i in range(len(w)):
            for j in range(len(w) - 1, i, -1):
                if w[i][0] != w[j][0]: continue
                W2 = list(W); W2[t] = w[:i + 1] + w[j + 1:]
                if schedulable(W2): return W2, (toks[t][0], j - i)
    return None, None
log = []
while True:
    W2, info = try_delete(W)
    if W2: W = W2; print('delete', info, '->', total(W), flush=True); continue
    done = False
    for t in doublers:
        w = W[t]
        for i in range(1, len(w) - 1):
            if w[i][0] in ('e', 'f'):
                W2 = list(W); W2[t] = w[:i] + [('f' if w[i][0] == 'e' else 'e', w[i][1])] + w[i + 1:]
                if schedulable(W2):
                    W3, info = try_delete(W2)
                    if W3: W = W3; print('flip', toks[t][0], i, '+ delete', info, '->', total(W), flush=True); done = True; break
        if done: break
    if not done: break
print('final length', total(W))
for t in range(k): print('%-7s' % toks[t][0], ' '.join(x for x, _ in W[t]))
