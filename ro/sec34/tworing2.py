"""Two rings sharing a doubler T: ring A = (UA lobes, cA, dA, T's P), ring B = (T lobes, cB, dB, LB's P).
Ring A makes 2*NB periods, ring B NB.  Sample start phases, lobe orders and first users; report live
traces with no closed configuration cut in either ring, and whether lobe-order swaps untwist them."""
import random, subprocess, sys, itertools
NB = int(sys.argv[1]); trials = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
names = ['uA', 'eA', 'fA', 'cA.a', 'cA.b', 'dA.a', 'dA.b', 'p', 'p2', 'eT', 'fT', 'cB.a', 'cB.b', 'dB.a', 'dB.b', 'dL', 'pL', 'p2L']
sid = {n: i for i, n in enumerate(names)}
owner = [0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 6, 6, 6]
pairs = [('eA', 'cA.b'), ('cA.a', 'p'), ('fA', 'dA.b'), ('dA.a', 'p2'), ('eT', 'cB.b'), ('cB.a', 'pL'), ('fT', 'dB.b'), ('dB.a', 'p2L')]
twin = [-1] * len(names)
for a, b in pairs: twin[sid[a]] = sid[b]; twin[sid[b]] = sid[a]
Q = [['eA', 'cA.a', None, 'p2', 'dA.b', None, None], ['fA', 'cA.b', 'dA.a', 'p', None, None, None],
     [None, None, None, 'eT', 'cB.a', 'dB.b', 'p2L'], [None, None, None, 'fT', 'cB.b', 'dB.a', 'pL']]
def walk(pattern, off, reps):
    p = pattern[off:] + pattern[:off]
    return p * reps + [p[0]]
def run(cfg, firsts):
    oA, offA, oT, offT, offL, ch = cfg
    W = [walk(['uA', oA[0], 'uA', oA[1]], offA, 2 * NB),
         walk(['cA.a', 'cA.b'], ch[0], 2 * NB), walk(['dA.a', 'dA.b'], ch[1], 2 * NB),
         walk(['p', 'p2', oT[0], 'p', 'p2', oT[1]], offT, NB),
         walk(['cB.a', 'cB.b'], ch[2], NB), walk(['dB.a', 'dB.b'], ch[3], NB),
         walk(['dL', 'pL', 'p2L'], offL, NB)]
    starts = [w[0] for w in W]
    for t, s in enumerate(starts):
        o = twin[sid[s]]
        if o >= 0 and starts[owner[o]] == names[o]: return None
    first = [-1] * len(names)
    for i, (a, b) in enumerate(pairs):
        lo = min(sid[a], sid[b])
        st = [owner[sid[x]] for x in (a, b) if starts[owner[sid[x]]] == x]
        first[lo] = st[0] if st else owner[sid[(a, b)[firsts[i]]]]
    inp = ['7 %d' % len(names), ' '.join(map(str, owner)), ' '.join(map(str, twin))]
    for w in W: inp.append(' '.join([str(len(w))] + [str(sid[s]) for s in w]))
    inp.append(' '.join(map(str, first)))
    inp.append(str(len(Q)))
    for qq in Q: inp.append(' '.join(str(sid[s]) if s else '-1' for s in qq))
    out = subprocess.run(['./trexp'], input='\n'.join(inp) + '\n', capture_output=True, text=True).stdout.split()
    return int(out[0]), int(out[1])
found = 0; live = 0
for it in range(trials):
    cfg = (rng.choice(['eAfA', 'fAeA']), rng.randrange(4), rng.choice(['eTfT', 'fTeT']), rng.randrange(6), rng.randrange(3),
           tuple(rng.randrange(2) for _ in range(4)))
    cfg = ((cfg[0][:2], cfg[0][2:]),) + cfg[1:2] + ((cfg[2][:2], cfg[2][2:]),) + cfg[3:]
    firsts = [rng.randrange(2) for _ in pairs]
    r = run(cfg, firsts)
    if r is None or not r[0]: continue
    live += 1
    if r[1] & 3 or r[1] & 12: continue
    # both rings twisted; try lobe swaps
    res = {}
    for sA in (0, 1):
        for sT in (0, 1):
            if not sA and not sT: continue
            c2 = list(cfg)
            if sA: c2[0] = cfg[0][::-1]
            if sT: c2[2] = cfg[2][::-1]
            best = None
            free = ([0, 2] if sA else []) + ([4, 6] if sT else [])
            for fv in itertools.product((0, 1), repeat=len(free)):
                f2 = list(firsts)
                for i, v in zip(free, fv): f2[i] = v
                r2 = run(tuple(c2), f2)
                if r2 and r2[0]:
                    best = r2[1] if best is None else (best | r2[1])
            res[(sA, sT)] = best
    found += 1
    print('twisted-twisted', cfg, firsts, 'swaps ->', res, flush=True)
print('live', live, 'twisted in both rings', found)
