import sys, os, json, random
sys.path.insert(0, os.path.dirname(__file__)); sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'sec50'))
from lib import build, enum_plans, sample_plan
from tasks import all_tasks
from pay import analyse, longest_path
from collections import Counter
maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 12
LIM = 20000; NS = 2000
rows = []
for name, n, acts, goal in all_tasks(maxn):
    if name.startswith('engTask'): continue
    G = build(n, acts, goal)
    if G['nplans'] <= LIM: plans = enum_plans(G); mode = 'exhaustive'
    else:
        rng = random.Random(1); plans = list({sample_plan(G, rng) for _ in range(NS)}); mode = 'sample%d' % len(plans)
    R = dict(nplans=len(plans), collisions=0, nB=0, nnotB=0, idxhist=Counter(), noidx2=[], mutual=0, cyclic=0,
             maxLP=0, maxwalk=0, maxB_tok=0, ratio_tot=0, ratio_loc=0, heavy_pairs=0, heavy_payer_of_heavy=0,
             dmax_tok=0, dsame=Counter(), dtot=0, heaviest_payers=Counter(), heavy_edges_to_heavy=0, nonA_noB=0,
             heaviest_walk=0, max_B_over_var=0)
    for p in plans:
        r = analyse(n, acts, p, goal); k = r['k']; wl = r['walklen']
        for key in ('collisions', 'nB', 'nnotB', 'nonA_noB'): R[key] += r[key]
        R['idxhist'].update(r['idxhist']); R['dsame'].update(r['dsame'])
        if len(R['noidx2']) < 3: R['noidx2'] += [(list(p),) + x for x in r['noidx2'][:3 - len(R['noidx2'])]]
        E = set(r['edges'])
        R['mutual'] += any((w, z) in E for (z, w) in E)
        lp, cyc = longest_path(k, E); R['maxLP'] = max(R['maxLP'], lp); R['cyclic'] += cyc
        R['maxwalk'] = max(R['maxwalk'], max(wl))
        heavy = {t for t in range(k) if wl[t] >= 2 * n}
        R['heavy_pairs'] += any((z in heavy and w in heavy) for (z, w) in E)
        R['heavy_edges_to_heavy'] += sum(c for (z, w), c in r['edges'].items() if z in heavy and w in heavy)
        if r['lapsB']: R['maxB_tok'] = max(R['maxB_tok'], max(r['lapsB'].values()))
        # ratios: B-laps(z) / (#(w,v) first visits available), total and local to z's lap-variables
        for z in range(k):
            if not r['lapsB'][z]: continue
            tot = sum(r['nvars'][w] for w in range(k) if w != z)
            R['ratio_tot'] = max(R['ratio_tot'], r['lapsB'][z] / tot)
        # local: distinct (w,v) pairs among payers for z's laps v
        # (computed through edges: number of B-laps of z vs distinct charged occupancies is 1:1 by injectivity)
        hz = max(range(k), key=lambda t: wl[t])
        if wl[hz] > R['heaviest_walk']: R['heaviest_walk'] = wl[hz]
        for (z, w), c in r['edges'].items():
            if z == hz: R['heaviest_payers'][wl[w]] += c
        if r['dlaps']: R['dmax_tok'] = max(R['dmax_tok'], max(r['dlaps'].values()))
        R['dtot'] += sum(r['dlaps'].values())
        R['max_B_over_var'] = max(R['max_B_over_var'], max(r['lapsvars'].values(), default=0))
    row = dict(name=name, n=n, mode=mode, **{k: (dict(sorted(v.items())) if isinstance(v, Counter) else v) for k, v in R.items()})
    row['dsame'] = {str(a): b for a, b in R['dsame'].items()}
    rows.append(row); print(json.dumps({k: v for k, v in row.items() if k != 'noidx2'}), flush=True)
json.dump(rows, open(os.path.join(os.path.dirname(__file__), 'out.json'), 'w'), indent=1, default=str)
