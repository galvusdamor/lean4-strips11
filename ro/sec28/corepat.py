"""Pattern of core windows (HANDOFF.md section 30, NoCore).  For a core window (a, g) of token t at x,
list the visits to the twin literal xh (= x with the other sign) from Z's previous visit up to Z's
crossing in the window, the visitors in between (W), how each W was born, and where Z is when W
enters xh.  Z = the token that enters xh first after a (the crossing).
Usage (from the project dir): python3 ro/sec28/corepat.py "<actions>" <far> [N]"""
import sys
from collections import Counter
sys.argv = sys.argv[:3] + [sys.argv[3] if len(sys.argv) > 3 else '1500']
src = open('ro/sec28/nocore.py').read().split("tot = {'min'")[0]
exec(src)

def visits(P0, steps, tk, lit_):
    """(token, arrival step or -1, departure step or None) for every stay on lit_."""
    at = {l: ('i', l) for l in P0}; out = []; cur = None
    if lit_ in at: cur = [at[lit_], -1, None]
    names = {l: i for i, l in enumerate(P0)}
    for i, (kind, p, e) in enumerate(steps):
        if p == lit_ and kind == 'move' and cur: cur[2] = i; out.append(tuple(cur)); cur = None
        if p == lit_ and kind == 'split' and cur: cur[2] = i; out.append(tuple(cur)); cur = [tk[i][0] + 1, i, None]
        if e == lit_: cur = [tk[i][0], i, None]
    if cur: out.append(tuple(cur))
    return out

stats = Counter(); shown = 0
for phi, P0, steps in runs:
    w, c = cores(P0, steps)
    if not c: continue
    tk = tokens(P0, steps)
    # positions of every token over time
    pos = []; at = {l: i for i, l in enumerate(P0)}
    for i, (kind, p, e) in enumerate(steps):
        pos.append({T: l for l, T in at.items()})
        T = tk[i][0]
        if kind == 'split': at[e] = T; at[p] = T + 1
        else: at.pop(p); at[e] = T
    for a, g in c:
        x = steps[a][1]; xh = (x[0], 1 - x[1]); t = tk[g][0]
        V = visits(P0, steps, tk, xh)
        inwin = [v for v in V if a < v[1] < g]
        if not inwin: stats['no xh visit in window'] += 1; continue
        Z, cz, _ = inwin[0]
        prev = [v for v in V if v[1] < cz and v[0] == Z]
        if not prev: stats['Z: no previous visit'] += 1; continue
        q0 = prev[-1][1]
        between = [v for v in V if q0 < v[1] < cz]
        stats['visitors between Z passes: %d' % len(between)] += 1
        z = steps[cz][1]
        for (W, we, wd) in between:
            born = 'split onto xh' if steps[we][0] == 'split' else ('first move of W' if tk[we][1] else 'old W')
            stats['W ' + born] += 1
            zpos = pos[we].get(Z)
            stats['Z at W entry: ' + ('on z' if zpos == z else 'elsewhere')] += 1
        if shown < 2 and between:
            shown += 1
            print('  window', (a, g), 't', t, 'x', x, 'Z', Z, 'z', z, 'xh visits', V)
print(' ', dict(sorted(stats.items())))
