"""How local is the Phi-improvement of a ConjD violator?  (HANDOFF.md section 29)
For a violating shortest plan pi with window (k1, k2], sample shortest plans that share the first j
steps of pi (random shortest completions), for several j, and report the minimum Phi found.  If
lower Phi is reachable with the prefix up to k1 fixed, the improvement is local after k1.
Usage (from the project dir): python3 ro/sec28/prefixphi.py "<actions>" <far> [K]"""
import sys, random
sys.path.insert(0, '.')
from collections import deque
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
K = int(sys.argv[3]) if len(sys.argv) > 3 else 400
dist, par = bfs(n, acts)
def apply(s, k):
    pv, pb, ev, eb = acts[k]
    if (s >> pv) & 1 != pb: return None
    return s | (1 << ev) if eb else s & ~(1 << ev)
# distance to u (reverse BFS over the explicit state graph)
states = list(dist.keys()); succ = {s: [] for s in states}
for s in states:
    for k in range(len(acts)):
        t = apply(s, k)
        if t is not None and t in dist: succ[s].append((k, t))
rd = {u: 0}; q = deque([u]); pred = {}
for s in states:
    for k, t in succ[s]: pred.setdefault(t, []).append(s)
while q:
    t = q.popleft()
    for s in pred.get(t, []):
        if s not in rd: rd[s] = rd[t] + 1; q.append(s)
def phi(pl):
    P0, steps = regress(n, acts, pl, u); size = len(P0); f = 0
    for kind, p, e in steps:
        f += size
        if kind == 'split': size += 1
    return f
def violation(pl):
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = set(i for i in range(m) if steps[i][0] == 'split' or tk[i][1])
    litlast = {}; prevchg = {}
    for i, (kind, p, e) in enumerate(steps):
        if kind != 'move': continue
        if p in litlast and litlast[p] != e:
            if p in prevchg:
                k1, k2 = prevchg[p], i; b = steps[k1][2]
                D = [j for j in range(m) if (below[k2] >> j) & 1 and not (below[k1] >> j) & 1]
                if any(b[0] in (steps[j][1][0], steps[j][2][0]) for j in D if k1 < j < k2) and not any(j in nov for j in D):
                    return (k1, k2)
            prevchg[p] = i
        litlast[p] = e
    return None
rng = random.Random(5)
viol = None
for pl in sample_shortest(n, acts, dist, u, 20000, rng):
    w = violation(pl)
    if w: viol = (pl, w); break
pl, (k1, k2) = viol; L = len(pl); s = 0; pref_states = [0]
for k in pl: s = apply(s, k); pref_states.append(s)
print('violator: Phi', phi(pl), 'length', L, 'window', (k1, k2))
JS = sorted(set([0, k1 // 2, k1, k1 + 1, (k1 + k2) // 2, k2, k2 + 1, L])) if '--all' not in sys.argv else list(range(0, k1 + 2))
for j in JS:
    best = None
    for _ in range(K):
        cur = pref_states[j]; comp = []
        while cur != u:
            opts = [(k, t) for k, t in succ[cur] if rd.get(t, 10**9) == rd[cur] - 1]
            k, t = rng.choice(opts); comp.append(k); cur = t
        cand = pl[:j] + comp
        if len(cand) != L: continue
        f = phi(cand)
        if best is None or f < best[0]: best = (f, violation(cand) is not None)
    print('  prefix of length %2d fixed: min Phi of %d completions = %s (violates: %s)   step %s' % (j, K, best[0], best[1],
          ('%s %s->%s' % (('split' if regress(n, acts, pl, u)[1][j][0] == 'split' else 'move'), lit(regress(n, acts, pl, u)[1][j][1]), lit(regress(n, acts, pl, u)[1][j][2]))) if j < L else ''))
if '--all' in sys.argv:
    P0, steps = regress(n, acts, pl, u); tk = tokens(P0, steps)
    print('violator P0:', ' '.join(lit(x) for x in P0))
    for i, (kd, a, b) in enumerate(steps):
        print('   %2d %-5s tok %2d %4s -> %-4s' % (i, kd, tk[i][0], lit(a), lit(b)))

if '--best' in sys.argv:
    j = int(sys.argv[sys.argv.index('--best') + 1]); best = None
    for _ in range(3 * K):
        cur = pref_states[j]; comp = []
        while cur != u:
            opts = [(k, t) for k, t in succ[cur] if rd.get(t, 10**9) == rd[cur] - 1]
            k, t = rng.choice(opts); comp.append(k); cur = t
        cand = pl[:j] + comp
        f = phi(cand)
        if best is None or f < best[0]: best = (f, cand)
    f, cand = best
    P0, steps = regress(n, acts, cand, u); tk = tokens(P0, steps)
    print('best completion from prefix %d: Phi %d, violation %s, P0 %s' % (j, f, violation(cand), ' '.join(lit(x) for x in P0)))
    for i, (kd, a, b) in enumerate(steps):
        print('   %2d %-5s tok %2d %4s -> %-4s %s' % (i, kd, tk[i][0], lit(a), lit(b), 'NOV' if kd == 'split' or tk[i][1] else ''))
