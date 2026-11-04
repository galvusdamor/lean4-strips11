"""G1 check (HANDOFF.md section 30): for every lap window (a, g) of every sampled shortest plan, Z = the
first token entering xh (twin of x) inside the window; count windows where no other token visits xh
between Z's previous visit and Z's crossing (pure gear Z, t, Z, t on var(x)), split by core/non-core.
Usage (from the project dir): python3 ro/sec28/gearcheck.py "<actions>" <far> [N]"""
import sys
from collections import Counter
sys.argv = sys.argv[:3] + [sys.argv[3] if len(sys.argv) > 3 else '1500']
src = open('ro/sec28/nocore.py').read().split("tot = {'min'")[0]
exec(src)
st = Counter()
for phi, P0, steps in runs:
    tk = tokens(P0, steps); below = causal(steps); m = len(steps)
    nov = [steps[i][0] == 'split' or tk[i][1] for i in range(m)]
    occ = []; at = {l: i for i, l in enumerate(P0)}   # occupant-arrivals: (time, literal, token)
    for i, (kind, p, e) in enumerate(steps):
        T = tk[i][0]
        if kind == 'split': at[e] = T; at[p] = T + 1
        else: at.pop(p); at[e] = T
        occ.append((i, e, T))
    occs = []; at2 = {l: i for i, l in enumerate(P0)}
    for i, (kind, p, e) in enumerate(steps):
        occs.append(dict(at2)); T = tk[i][0]
        if kind == 'split': at2[e] = T; at2[p] = T + 1
        else: at2.pop(p); at2[e] = T
    occ_at = lambda j, l: occs[j].get(l)
    last = {}
    for g, (kind, x, e) in enumerate(steps):
        if kind != 'move': continue
        key = (tk[g][0], x)
        if key in last:
            a = last[key]; xh = (x[0], 1 - x[1])
            core = not any(nov[j] and (below[g] >> j) & 1 for j in range(a, g + 1))
            if nov[a]: last[key] = g; continue
            ent = [(i, T) for (i, l, T) in occ if l == xh]
            inwin = [(i, T) for (i, T) in ent if a < i < g]
            if inwin:
                cz, Z = inwin[0]
                prev = [i for (i, T) in ent if i < cz and T == Z]
                if prev:
                    between = [T for (i, T) in ent if prev[-1] < i < cz]
                    st[('core' if core else 'noncore') + (' gear' if not between else ' visitor')] += 1
                    if not between and not core:
                        # who pays: novel steps of past(g) in [a, g]
                        kinds = set()
                        for j in range(a, g + 1):
                            if nov[j] and (below[g] >> j) & 1:
                                who = tk[j][0] if steps[j][0] == 'move' else None
                                parentZ = steps[j][0] == 'split' and occ_at(j, steps[j][1]) == Z
                                kinds.add('Z FD' if who == Z else 't FD' if who == tk[g][0] else
                                          'split by Z' if parentZ else 'split other' if steps[j][0] == 'split' else 'other FD')
                        for k in kinds: st['  gear paid by ' + k] += 1
                else: st[('core' if core else 'noncore') + ' Z fresh at xh'] += 1
        last[key] = g
print(' ', dict(sorted(st.items())))
