# Is the local choice-change lemma a consequence of *pair optimality*?  Random MX instances; a random
# valid run to the goal; then repeat: for every token pair (t, u), re-route t and u optimally while
# all other tokens keep their move sequence (0-1 BFS over (position in the others' sequence, pos_t,
# pos_u)); accept if strictly shorter.  At a local optimum, check the local lemma.
import random, sys
from collections import deque
def rand_inst(k, m, rng):
    arcs = {(z, s): [s2 for s2 in range(m) if s2 != s and rng.random() < 0.4] for z in range(k) for s in range(m)}
    tw = {}
    cells = [(z, s) for z in range(k) for s in range(m)]; rng.shuffle(cells)
    for i in range(0, len(cells) - 1, 2):
        a, b = cells[i], cells[i + 1]
        if a[0] != b[0] and rng.random() < 0.8: tw[a] = b; tw[b] = a
    start = [rng.randrange(m) for _ in range(k)]; goal = [rng.randrange(m) for _ in range(k)]
    return arcs, tw, start, goal
def valid(cfg, tw):
    occ = {(z, s) for z, s in enumerate(cfg)}
    return all(tw.get(c) not in occ for c in occ)
def random_run(arcs, tw, start, goal, rng, k, maxlen=300):
    # BFS distances to goal in the product graph, then a randomised walk that mostly decreases distance
    from itertools import product
    # backward BFS on configurations (small k, m)
    m = max(s for (z, s) in arcs) + 1
    allc = [c for c in product(range(m), repeat=k) if valid(c, tw)]
    succ = {}
    for c in allc:
        out = []
        occ = {(z, s) for z, s in enumerate(c)}
        for z in range(k):
            for n in arcs[(z, c[z])]:
                if tw.get((z, n)) in occ: continue
                d = c[:z] + (n,) + c[z + 1:]; out.append((z, d))
        succ[c] = out
    pred = {}
    for c in allc:
        for z, d in succ[c]: pred.setdefault(d, []).append(c)
    G = tuple(goal); dist = {G: 0}; dq = deque([G])
    while dq:
        c = dq.popleft()
        for p in pred.get(c, []):
            if p not in dist: dist[p] = dist[c] + 1; dq.append(p)
    S = tuple(start)
    if S not in dist or not valid(S, tw): return None, None
    run = [S]
    while run[-1] != G and len(run) < maxlen:
        c = run[-1]; opts = [d for z, d in succ[c] if d in dist]
        better = [d for d in opts if dist[d] < dist[c]]
        run.append(rng.choice(better) if (better and rng.random() < 0.7) else rng.choice(opts))
    if run[-1] != G: return None, None
    return run, dist[S]
def moves_of(run):
    out = []
    for c, d in zip(run, run[1:]):
        z = [i for i in range(len(c)) if c[i] != d[i]][0]; out.append((z, c[z], d[z]))
    return out
def reroute(run, pair, arcs, tw, k):
    # others' moves in order; positions of t,u free.  0-1 BFS over (j, pt, pu); returns new run or None
    t, u = pair; mv = moves_of(run)
    if mode == 'single': pair = (t,)
    oth = [x for x in mv if x[0] not in pair]
    # others' configuration after j of their moves
    base = list(run[0]); others_cfg = [tuple(base)]
    for z, p, n in oth: base[z] = n; others_cfg.append(tuple(base))
    if mode == 'single': u = t
    st = (0, run[0][t], run[0][u]); goal = (len(oth), run[-1][t], run[-1][u])
    def cfg_ok(j, pt, pu):
        c = list(others_cfg[j]); c[t] = pt; c[u] = pu; return valid(c, tw)
    INF = 10 ** 9; dist = {st: 0}; par = {st: None}; dq = deque([st])
    while dq:
        s = dq.popleft(); j, pt, pu = s; d0 = dist[s]
        # advance others (cost 0)
        if j < len(oth):
            ns = (j + 1, pt, pu)
            if cfg_ok(j + 1, pt, pu) and dist.get(ns, INF) > d0:
                dist[ns] = d0; par[ns] = (s, None); dq.appendleft(ns)
        for who, pos in (((t, pt), (u, pu)) if mode == 'pair' else ((t, pt),)):
            for n in arcs[(who, pos)]:
                ns = (j, n, n) if mode == 'single' else ((j, n, pu) if who == t else (j, pt, n))
                if cfg_ok(*ns) and dist.get(ns, INF) > d0 + 1:
                    dist[ns] = d0 + 1; par[ns] = (s, who); dq.append(ns)
    if goal not in dist: return None
    cur = sum(1 for x in mv if x[0] in pair)
    if dist[goal] >= cur: return None
    # rebuild run
    seq = []; s = goal
    while par[s]: p, who = par[s]; seq.append((p, s, who)); s = p
    seq.reverse(); cfg = list(run[0]); new = [tuple(cfg)]
    for p, s2, who in seq:
        if who is None: z, a, n = oth[p[0]]; cfg[z] = n
        else: cfg[who] = s2[1] if who == t else s2[2]
        new.append(tuple(cfg))
    return new
def local_lemma(run, tw):
    mv = moves_of(run); departed = set(); last = {}; prevnew = {}; fds = []; bad = 0
    for tm, (z, p, n) in enumerate(mv):
        isnew = (z, p) not in departed or last[(z, p)] != n
        if (z, p) not in departed: fds.append((tm, z, p)); departed.add((z, p))
        if isnew:
            if (z, p) in prevnew:
                a = prevnew[(z, p)]; partner = tw.get((z, p), (None,))[0]
                if not [f for f in fds if a < f[0] < tm and (f[1], f[2]) != (z, p) and f[1] in (z, partner)]: bad += 1
            prevnew[(z, p)] = tm
        last[(z, p)] = n
    return bad
k, m, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
mode = sys.argv[5] if len(sys.argv) > 5 else 'pair'   # 'pair' or 'single' (re-route one token at a time)
stats = {'runs': 0, 'violating local optima': 0, 'local optima longer than shortest': 0}
for _ in range(T):
    arcs, tw, start, goal = rand_inst(k, m, rng)
    run, sh = random_run(arcs, tw, start, goal, rng, k)
    if run is None: continue
    improved = True
    while improved:
        improved = False
        pairs = [(a, b) for a in range(k) for b in range(a + 1, k)] if mode == 'pair' else [(a, (a + 1) % k) for a in range(k)]; rng.shuffle(pairs)
        for pr in pairs:
            nr = reroute(run, pr, arcs, tw, k)
            if nr: run = nr; improved = True; break
    stats['runs'] += 1
    if len(run) - 1 > sh: stats['local optima longer than shortest'] += 1
    if local_lemma(run, tw):
        stats['violating local optima'] += 1
        if stats['violating local optima'] <= 2:
            print('violating local optimum: length', len(run) - 1, 'shortest', sh)
            print('  arcs', {kk: v for kk, v in arcs.items() if v}); print('  twins', tw); print('  start', start, 'goal', goal)
            for x in moves_of(run): print('   ', x)
print(k, m, stats)
