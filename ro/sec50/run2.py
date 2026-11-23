"""Task 2: random + hill-climbed small NoSelf tasks; min Sw over shortest plans; ratios."""
import sys, os, json, random
sys.path.insert(0, os.path.dirname(__file__))
from lib import build, enum_plans, sample_plan, metrics, cyclic_vars
OUT = os.path.dirname(os.path.abspath(__file__))
def all_acts(n):
    return [(u,pb,v,eb) for u in range(n) for v in range(n) if u!=v for pb in (0,1) for eb in (0,1)]
def evaluate(n, acts, goal, rng, cap=3000, nsamp=1500):
    G = build(n, acts, goal)
    if G is None or G['L'] == 0: return None
    plans = enum_plans(G, cap) if G['nplans'] <= cap else list({sample_plan(G, rng) for _ in range(nsamp)})
    cyc = cyclic_vars(n, acts)
    ms = [metrics(n, acts, p, cyc) for p in plans]
    return dict(L=G['L'], Swmin=min(m['Sw'] for m in ms), Swmax=max(m['Sw'] for m in ms),
                exh=G['nplans'] <= cap, nplans=G['nplans'])
def farthest_total(n, acts, rng):
    # distances from 0^n; pick a farthest state, random partial-goal variant
    from collections import deque
    N=1<<n; d=[-1]*N; d[0]=0; q=deque([0])
    while q:
        s=q.popleft()
        for pv,pb,ev,eb in acts:
            if ((s>>pv)&1)==pb:
                t=(s|(1<<ev)) if eb else (s&~(1<<ev))
                if d[t]<0: d[t]=d[s]+1; q.append(t)
    e=max(d); cand=[s for s in range(N) if d[s]==e]; s=rng.choice(cand)
    return {v:(s>>v)&1 for v in range(n)}
def score(n, ev): return ev['L']/((ev['Swmin']+1)*n)
def run(n, ntasks, nclimb, seed):
    rng = random.Random(seed); A = all_acts(n); best = {}
    stats = dict(n=n, tasks=0, solvable=0, maxL=0)
    top = None
    def consider(acts, goal, ev):
        nonlocal top
        stats['tasks'] += 0
        r1 = ev['L']/((ev['Swmin']+1)*n); r2 = ev['L']/((ev['Swmin']+1)*n*n)
        if top is None or r1 > top[0]:
            top = (r1, r2, ev, acts, goal)
        stats['maxL'] = max(stats['maxL'], ev['L'])
    pool = []
    for _ in range(ntasks):
        k = rng.randint(n, min(len(A), 3*n+4))
        acts = rng.sample(A, k)
        stats['tasks'] += 1
        goal = farthest_total(n, acts, rng)
        if rng.random() < 0.3:
            for v in list(goal):
                if rng.random() < 0.4 and len(goal) > 1: del goal[v]
        ev = evaluate(n, acts, goal, rng)
        if ev is None: continue
        stats['solvable'] += 1; consider(acts, goal, ev); pool.append((ev['L'], acts, goal, ev))
    # hill climb from the best-by-L seeds on r1 (acts add/remove/swap, goal = farthest recomputed)
    pool.sort(key=lambda x: -x[0]); seeds = pool[:20]
    for L0, acts, goal, ev in seeds:
        cur = (score(n, ev), acts, goal, ev)
        for _ in range(nclimb):
            a2 = list(cur[1]); m = rng.random()
            if m < 0.4 and len(a2) < len(A): a2.append(rng.choice([x for x in A if x not in a2]))
            elif m < 0.7 and len(a2) > 2: a2.pop(rng.randrange(len(a2)))
            else: a2[rng.randrange(len(a2))] = rng.choice([x for x in A if x not in a2])
            g2 = farthest_total(n, a2, rng)
            e2 = evaluate(n, a2, g2, rng)
            if e2 is None: continue
            consider(a2, g2, e2)
            if score(n, e2) >= cur[0]: cur = (score(n, e2), a2, g2, e2)
    return stats, top
if __name__ == '__main__':
    res = {}
    cfg = {3: (20000, 300), 4: (8000, 400), 5: (3000, 400), 6: (1500, 300)}
    for n, (nt, nc) in cfg.items():
        st, top = run(n, nt, nc, seed=n)
        r1, r2, ev, acts, goal = top
        print(n, st, 'max L/((Sw+1)n)=%.3f  max L/((Sw+1)n^2)=%.3f' % (r1, r2), ev, flush=True)
        json.dump(dict(n=n, stats=st, r_n=r1, r_n2=r2, ev=ev, acts=acts, goal=goal, init='0'*n),
                  open(os.path.join(OUT, f'best_n{n}.json'), 'w'))
