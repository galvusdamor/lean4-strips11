import sys, os, json, random
sys.path.insert(0, os.path.dirname(__file__)); sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'sec50'))
from lib import build, enum_plans, sample_plan
from tasks import all_tasks
from tok import analyse_plan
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
    R = []; hist = Counter(); typ = Counter(); dcases = []; samelit = Counter()
    for p in plans:
        r = analyse_plan(n, acts, p, goal); R.append(r)
        hist.update(r['vis_hist'])
        for t, v, ty, same in r['laps']:
            typ[ty] += 1; samelit[same] += 1
            if ty == (False, False, False) and len(dcases) < 3: dcases.append((list(p), t, v))
    f = lambda key: (min(r[key] for r in R), max(r[key] for r in R))
    row = dict(name=name, n=n, L=G['L'], nplans=G['nplans'], mode=mode, k=f('k'), nsplit=f('nsplit'), maxwalk=f('maxwalk'),
               nmoves=f('nmoves'), maxvis=f('maxvis'), nonA_tok=f('maxnonA_tok'), nonA_tv=f('maxnonA_tv'),
               vis_hist=dict(sorted(hist.items())), laptypes={'A%d B%d C%d' % ty: c for ty, c in sorted(typ.items())},
               samelit={str(k): v for k, v in samelit.items()}, dcases=dcases)
    rows.append(row); print(json.dumps(row), flush=True)
json.dump(rows, open(os.path.join(os.path.dirname(__file__), 'out.json'), 'w'), indent=1)
