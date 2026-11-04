import itertools, sys
sys.argv = [sys.argv[0], sys.argv[1], sys.argv[2]]
exec(open('ringN.py').read().split('robust = 0')[0])
lobe_locks = {li[locks[(U, 'e')]], li[locks[(U, 'f')]]}
bad = 0; tw = 0
for ls in ('d', 'p', 'p2'):
  for ys in itertools.product('ab', repeat=2 * m):
    P0 = (ls,) + ys + ('u',)
    if not valid(P0): continue
    def walks_for(order):
        Lw = {'d': ['d', 'p', 'p2'], 'p': ['p', 'p2', 'd'], 'p2': ['p2', 'd', 'p']}[ls] * N + [ls]
        cw = [[y, 'b' if y == 'a' else 'a'] * N + [y] for y in ys]
        return [Lw] + cw + [['u', order[0], 'u', order[1]] * N + ['u']]
    for order in ('ef', 'fe'):
        other = 'fe' if order == 'ef' else 'ef'
        for ch in itertools.product((0, 1), repeat=len(LK)):
            first = [owners[i][c] for i, c in enumerate(ch)]
            fin, hit = explore(walks_for(order), first)
            if not fin or hit: continue
            tw += 1
            ok = False
            for ch2 in itertools.product((0, 1), repeat=len(LK)):
                if any(ch2[i] != ch[i] for i in range(len(LK)) if i not in lobe_locks): continue
                f2 = [owners[i][c] for i, c in enumerate(ch2)]
                fin2, hit2 = explore(walks_for(other), f2)
                if fin2 and hit2: ok = True; break
            if not ok:
                bad += 1; print('swap fails', P0, order, ch)
print('m', m, 'twisted traces', tw, 'without untwisting swap', bad)
