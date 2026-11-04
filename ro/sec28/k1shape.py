"""For causal-past Sep+ (refreshing) violators: what is the previous var(p) event before k1?
Prints, per violating window, the kind of k1's token origin and the events on var(p) around it.
Usage (from the project dir): python3 ro/sec28/k1shape.py "<actions>" <far> [N]"""
import sys, random
sys.path.insert(0, '.')
from collections import Counter
import spcheck; spcheck.FRESH2 = True
from spcheck import parse, bfs, regress, sample_shortest, tokens, lit
from csep import csep
acts = parse(sys.argv[1]); bits = sys.argv[2]; n = len(bits); u = int(bits, 2)
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
dist, par = bfs(n, acts); shapes = Counter(); seen = set()
for pl in sample_shortest(n, acts, dist, u, N, random.Random(11)):
    P0, steps = regress(n, acts, pl, u)
    for (k1, k2, p) in csep(P0, steps, past=True):
        ev = [(i, s[0], lit(s[1]), lit(s[2])) for i, s in enumerate(steps) if s[1][0] == p[0] or s[2][0] == p[0]]
        before = [e for e in ev if e[0] < k1]
        prev = before[-1] if before else None
        shape = ('prev var(p) event before k1:', prev[1] if prev else None,
                 'from p' if prev and prev[2] == lit(p) else 'into var(p)' if prev else '')
        shapes[shape] += 1
        key = tuple(pl)
        if len(seen) < 2 and key not in seen:
            seen.add(key); print('window', k1, k2, lit(p), 'var(p) events:', ev)
print(shapes)
