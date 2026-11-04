"""Conjecture D2 (HANDOFF.md section 30): in a Phi-minimal shortest solution no token name (refreshing
convention) departs the same literal three times.  Counts the maximum departures per (token, literal)
in the minimum-Phi samples and in all samples.
Usage (from the project dir): python3 ro/sec28/dep3.py "<actions>" <far> [N]"""
import sys
from collections import Counter
sys.argv = sys.argv[:3] + [sys.argv[3] if len(sys.argv) > 3 else '1500']
src = open('ro/sec28/nocore.py').read().split("tot = {'min'")[0]
exec(src)
hist = {'min': Counter(), 'all': Counter()}
for phi, P0, steps in runs:
    tk = tokens(P0, steps); c = Counter()
    for i, (kind, p, e) in enumerate(steps):
        if kind == 'move': c[(tk[i][0], p)] += 1
    mx = max(c.values()) if c else 0
    hist['all'][mx] += 1
    if phi == mn: hist['min'][mx] += 1
print('  max departures per (token, literal): Phi-min', dict(sorted(hist['min'].items())), '| all', dict(sorted(hist['all'].items())))
