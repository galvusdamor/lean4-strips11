"""Task 2b: anneal on plan length L (random NoSelf tasks, farthest-state goal), then compute min Sw
over shortest plans of every visited task with L >= 0.7*maxL; report ratios among long tasks."""
import sys, os, json, random, math
sys.path.insert(0, os.path.dirname(__file__))
from run2 import all_acts, farthest_total, evaluate
from lib import build
OUT = os.path.dirname(os.path.abspath(__file__))
def ecc(n, acts):
    from collections import deque
    N=1<<n; d=[-1]*N; d[0]=0; q=deque([0])
    while q:
        s=q.popleft()
        for pv,pb,ev,eb in acts:
            if ((s>>pv)&1)==pb:
                t=(s|(1<<ev)) if eb else (s&~(1<<ev))
                if d[t]<0: d[t]=d[s]+1; q.append(t)
    return max(d)
def run(n, iters, seed, restarts):
    rng = random.Random(seed); A = all_acts(n); visited = {}
    for r in range(restarts):
        acts = rng.sample(A, rng.randint(n, 2*n+3)); cur = ecc(n, acts); T = 2.0
        for it in range(iters):
            a2 = list(acts); m = rng.random()
            if m < .35 and len(a2) < min(len(A), 4*n+4): a2.append(rng.choice([x for x in A if x not in a2]))
            elif m < .6 and len(a2) > 2: a2.pop(rng.randrange(len(a2)))
            else:
                fr=[x for x in A if x not in a2]
                if fr: a2[rng.randrange(len(a2))] = rng.choice(fr)
            e = ecc(n, a2)
            if e >= cur or rng.random() < math.exp((e-cur)/T):
                acts, cur = a2, e
                visited[tuple(sorted(a2))] = e
            T = max(0.2, T*0.9995)
    maxL = max(visited.values())
    cand = [a for a, e in visited.items() if e >= 0.7*maxL]
    rng.shuffle(cand); cand = cand[:150]
    out = []
    for a in cand:
        a = list(a); g = farthest_total(n, a, rng); ev = evaluate(n, a, g, rng, cap=3000, nsamp=1500)
        if ev: out.append((ev, a, g))
    return maxL, len(visited), out
if __name__ == '__main__':
    for n, it, rs in ((3, 1500, 6), (4, 3000, 8), (5, 4000, 8), (6, 3000, 6)):
        maxL, nv, out = run(n, it, n, rs)
        rn = max(out, key=lambda x: x[0]['L']/((x[0]['Swmin']+1)*n))
        rn2 = max(out, key=lambda x: x[0]['L']/((x[0]['Swmin']+1)*n*n))
        top = max(out, key=lambda x: x[0]['L'])
        f = lambda x, k: x[0]['L']/((x[0]['Swmin']+1)*n**k)
        print(f"n={n} maxL={maxL} visited={nv} evaluated={len(out)} | best L/((Sw+1)n)={f(rn,1):.3f} (L={rn[0]['L']},Swmin={rn[0]['Swmin']}) "
              f"| best L/((Sw+1)n^2)={f(rn2,2):.3f} | longest: L={top[0]['L']} Swmin={top[0]['Swmin']} Swmax={top[0]['Swmax']} exh={top[0]['exh']}", flush=True)
        for tag, x in (('longest', top), ('ratio_n', rn), ('ratio_n2', rn2)):
            json.dump(dict(n=n, kind=tag, ev=x[0], acts=x[1], goal=x[2], init='0'*n), open(os.path.join(OUT, f'long_{tag}_n{n}.json'), 'w'))
