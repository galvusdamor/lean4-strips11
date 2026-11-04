"""Random FE-MX instances, random long valid runs, two-block reduction; compare with BFS shortest."""
from collections import Counter
import sys, random, subprocess
from twoblock import reduce_two_block, valid
from mutual import instance
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); steps = int(sys.argv[3])
FE = {'p': ['p2'], 'p2': ['e', 'f'], 'e': ['p'], 'f': ['p']}
CY = {'p': ['p2'], 'p2': ['e'], 'e': ['f'], 'f': ['p']}
worst = (0, None); ratios = []; maxvis = []
for tr in range(trials):
    k = rng.randint(3, 7)
    kinds = [FE if rng.random() < 0.6 else CY for _ in range(k)]
    toks = [('T%d' % i, list(kinds[i]), kinds[i]) for i in range(k)]
    slots = [(t, s) for t in range(k) for s in FE]; rng.shuffle(slots); tw = []; used = set()
    for a in slots:
        if a in used: continue
        cand = [b for b in slots if b[0] != a[0] and b not in used]
        if not cand or rng.random() < 0.1: continue
        b = rng.choice(cand); used |= {a, b}; tw.append((a, b))
    twin = {}
    for a, b in tw: twin[a] = b; twin[b] = a
    for _ in range(50):
        P = [rng.choice(list(FE)) for _ in range(k)]
        if all(not (twin.get((t, P[t])) and P[twin[(t, P[t])][0]] == twin[(t, P[t])][1]) for t in range(k)): break
    else: continue
    cur = list(P); mv = []
    for i in range(steps):
        en = [(t, s) for t in range(k) for s in kinds[t][cur[t]] if not (twin.get((t, s)) and cur[twin[(t, s)][0]] == twin[(t, s)][1])]
        if not en: break
        t, s = rng.choice(en); mv.append((t, cur[t], s)); cur[t] = s
    red = reduce_two_block(mv, P, twin)
    inp = instance(toks, tw, {(t, P[t]) for t in range(k)}) + ' '.join(str(list(FE).index(cur[t])) for t in range(k)) + '\n'
    d = int(subprocess.run(['./mxbfs2'], input=inp, capture_output=True, text=True).stdout.strip())
    ratios.append((len(red), d))
    Vc = Counter((t, s0) for t, s0 in enumerate(P))
    for (t, a, b) in red: Vc[(t, b)] += 1
    maxvis.append(max(Vc.values()))
    if len(red) - d > worst[0]: worst = (len(red) - d, (k, len(mv), len(red), d))
import statistics
from collections import Counter
print('trials', len(ratios), 'mean reduced', statistics.mean(r for r, d in ratios), 'mean shortest', statistics.mean(d for r, d in ratios),
      'max reduced', max(r for r, d in ratios), 'worst excess', worst, 'max visits', max(maxvis), Counter(maxvis))
