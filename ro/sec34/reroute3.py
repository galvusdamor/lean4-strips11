"""Reroute-and-delete experiment on the fully twisted K=3 run, with priority-guided exact
schedulability (priorities = original move times)."""
import sys, subprocess
sys.argv = [sys.argv[0], '25000', '21']
exec(open('chaintw2.py').read().split('trials = int(sys.argv[1])')[0])
for it in range(25000):
    walks = make(); mv = simulate(walks)
    if mv is None: continue
    ok = True
    for side in 'LR':
        for j in (1, 2):
            U = tid[side + ['X', 'T1', 'T2'][j - 1]]; L = tid[side + ['T1', 'T2', 'B'][j - 1]]
            c = tid[side + 'c%de0' % j]; d = tid[side + 'c%df0' % j]
            Qp = [(U, 'e'), (c, 'a'), (L, 'p2'), (d, 'b')]; Qm = [(U, 'f'), (d, 'a'), (L, 'p'), (c, 'b')]
            if ring_cut(mv, walks, Qp) or ring_cut(mv, walks, Qm): ok = False; break
        if not ok: break
    if ok: break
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
    out = subprocess.run(['./sched2'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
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
