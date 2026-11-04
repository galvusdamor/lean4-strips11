# Print the isolated shortest path with the most convoys for a carousel.c result, marking convoys.
import sys, re
exec(open('carshow2.py').read().split("far = max(good")[0])
best = None
for T in good:
    pth = []; u = T
    while good[u]: u0, p, q = good[u]; pth.append((p, q)); u = u0
    pth.reverse(); last = {}; c = 0
    for p, q in pth:
        if q not in twin: continue
        v = frozenset([q, twin[q]])
        if last.get(v) == q[0]: c += 1
        last[v] = q[0]
    if best is None or c > best[0]: best = (c, pth)
c, pth = best; print('convoys', c, 'length', len(pth)); print('twins', sorted((k, v) for k, v in twin.items() if k < v))
cfg = set(start); last = {}
draw = lambda occ: ' | '.join(''.join('X' if (r, i) in occ else ('+' if twin.get((r, i)) in occ else '.') for i in range(L)) for r in range(R))
print(draw(cfg))
for p, q in pth:
    cfg = (cfg - {p}) | {q}; mark = ''
    if q in twin:
        v = frozenset([q, twin[q]])
        if last.get(v) == q[0]: mark = '  <== convoy at %s (twin %s)' % (q, twin[q])
        last[v] = q[0]
    print(draw(cfg), '  ', p, '->', q, mark)
