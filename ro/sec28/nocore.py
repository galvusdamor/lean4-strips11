"""Conjecture NoCore (HANDOFF.md section 30, Lean Core.lean): a Phi-minimal shortest solution has no
*core window*, i.e. no consecutive departures a < g of one token from one literal such that no step
of past(g) between a and g (inclusive) is novel (split or first departure).  Such windows are exactly
what the Lean reduction `lapStarLast_of_core` leaves to `LapCore`.
Counts core windows in the minimum-Phi samples and in all samples.
Usage (from the project dir): python3 ro/sec28/nocore.py "<actions>" <far> [N] [--any | --norel]"""
import sys, random
sys.path.insert(0, '.')
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens
from csep import causal
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts)
into = {}
for pv, pb, ev, eb in acts: into.setdefault((ev, eb), set()).add((pv, pb))

def relocatable(P0, steps):
    """Splits that can be relocated as in reloc.py (split relocation, HANDOFF section 30)."""
    tk = tokens(P0, steps); m = len(steps)
    at = {l: ('i', l) for l in P0}; conf = []; born = {}
    for i, (kind, p, e) in enumerate(steps):
        conf.append(dict(at))
        if kind == 'split':
            T = tk[i][0]; at[e] = T; born[T] = ('new', i, e)
            S = T + 1; at[p] = S; born[S] = ('stay', i, p)
        else:
            T = at.pop(p); at[e] = T
    out = []
    for T, (how, s, w) in born.items():
        c1 = next((j for j in range(s + 1, m) if steps[j][0] == 'move' and tk[j][0] == T), None)
        if c1 is None: continue
        C = conf[c1]
        if any(z in C and C[z] != T for z in into.get(steps[c1][2], ())): out.append((how, s, c1))
    return out

def resources(P0, steps):
    """Re-sourcings: a split s: w1 -> xh while another occupied z has z -> xh; returns the number of
    core windows after each re-sourcing (same configurations, same length, same Phi)."""
    at = set(P0); out = []
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'split':
            for z in into.get(e, ()):
                if z != p and z in at:
                    st2 = steps[:i] + [('split', z, e)] + steps[i + 1:]
                    out.append(len(cores(P0, st2)[1]))
            at.add(e)
        else:
            at.discard(p); at.add(e)
    return out

runs = []
for pl in sample_shortest(n, acts, dist, u, N, random.Random(191)):
    P0, steps = regress(n, acts, pl, u); size = len(P0); phi = 0
    for kind, p, e in steps:
        phi += size
        if kind == 'split': size += 1
    runs.append((phi, P0, steps))
mn = min(r[0] for r in runs)

def cores(P0, steps):
    tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [steps[i][0] == 'split' or tk[i][1] for i in range(m)]
    last = {}; wins = 0; core = []
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        key = (tk[g][0], x)
        if key in last:
            a = last[key]; wins += 1
            if not any(nov[j] and (below[g] >> j) & 1 for j in range(a, g + 1)):
                core.append((a, g))
        last[key] = g
    return wins, core

tot = {'min': [0, 0, 0], 'all': [0, 0, 0]}   # plans, windows, core windows
cr = [0, 0]   # plans with a core window: with / without a relocatable split
rs = [0, 0, 0]   # non-relocatable core plans: some re-sourcing reaches 0 core windows / only fewer / none fewer
example = None
for phi, P0, steps in runs:
    w, c = cores(P0, steps)
    if c:
        if relocatable(P0, steps): cr[0] += 1
        else:
            cr[1] += 1; after = resources(P0, steps)
            rs[0 if 0 in after else 1 if any(x < len(c) for x in after) else 2] += 1
    for k in (['min', 'all'] if phi == mn else ['all']):
        tot[k][0] += 1; tot[k][1] += w; tot[k][2] += len(c)
    want = phi == mn or '--any' in sys.argv or ('--norel' in sys.argv and not relocatable(P0, steps))
    if c and example is None and want: example = (phi, P0, steps, c)
print('  Phi-min (plans, windows, core):', tot['min'], '| all:', tot['all'],
      '| core plans with / without relocatable split:', cr,
      '| non-relocatable: re-sourcing to 0 / fewer / none:', rs)
if example:
    phi, P0, steps, c = example
    tk = tokens(P0, steps); below = causal(steps)
    print('  core example: phi', phi, '(min', str(mn) + ') P0', P0, 'windows', c)
    a, g = c[0]
    for i, s in enumerate(steps):
        tag = ('PAST ' if (below[g] >> i) & 1 else '     ') + ('NOV ' if s[0] == 'split' or tk[i][1] else '    ')
        print('   %2d %s tok %d %s' % (i, tag, tk[i][0], s))
