"""Starting from the fully twisted K=3 run (length 130), repeatedly (a) delete single-token laps
whose removal keeps some schedule valid, (b) flip one lobe choice of a doubler if the new walks
are schedulable.  Schedulability: randomized greedy interleaving (MX rule only)."""
import sys, random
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
R = random.Random(5)
k = len(walks)
gid = {}
for t, (n, sts, a) in enumerate(toks):
    for st in sts: gid[(t, st)] = len(gid)
Sg = len(gid); ownr = [0] * Sg; twg = [-1] * Sg
for (t, st), g in gid.items():
    ownr[g] = t
    o = twin.get((t, st))
    if o: twg[g] = gid[o]
import subprocess
def schedulable(W, tries=None):
    inp = ['%d %d' % (k, Sg), ' '.join(map(str, ownr)), ' '.join(map(str, twg))]
    for t in range(k): inp.append(' '.join([str(len(W[t]))] + [str(gid[(t, x)]) for x in W[t]]))
    out = subprocess.run(['./sched'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
    print("sched", out, flush=True); return out[0] == "1"
def total(W): return sum(len(w) - 1 for w in W)
W = [list(w) for w in walks]
assert schedulable(W)
print('start length', total(W))
doublers = [t for t in range(k) if 'X' in toks[t][0] or 'T' in toks[t][0]]
changed = True
while changed:
    changed = False
    # (a) lap deletions: remove w[i+1..j] where w[i] == w[j]
    for t in range(k):
        w = W[t]
        for i in range(len(w)):
            for j in range(len(w) - 1, i, -1):
                if w[i] != w[j]: continue
                W2 = list(W); W2[t] = w[:i + 1] + w[j + 1:]
                if schedulable(W2):
                    W = W2; changed = True; print('delete', toks[t][0], 'laps', j - i, '->', total(W), flush=True); break
            if changed: break
        if changed: break
    if changed: continue
    # (b) lobe flips
    for t in doublers:
        w = W[t]
        for i in range(1, len(w) - 1):
            if w[i] in ('e', 'f'):
                W2 = list(W); W2[t] = w[:i] + ['f' if w[i] == 'e' else 'e'] + w[i + 1:]
                if W2[t] == w: continue
                if schedulable(W2):
                    # accept only if it enables a deletion
                    W3 = None
                    for tt in range(k):
                        ww = W2[tt]
                        for a in range(len(ww)):
                            for b in range(len(ww) - 1, a, -1):
                                if ww[a] == ww[b]:
                                    W4 = list(W2); W4[tt] = ww[:a + 1] + ww[b + 1:]
                                    if schedulable(W4, 20): W3 = W4; break
                            if W3: break
                        if W3: break
                    if W3:
                        W = W3; changed = True; print('flip', toks[t][0], 'pos', i, '+ delete ->', total(W), flush=True); break
        if changed: break
print('final length', total(W))
for t in range(k): print(toks[t][0], ' '.join(W[t]))
