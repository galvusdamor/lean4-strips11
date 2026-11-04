import sys
from mtb import find_mtb
from twoblock import valid
which = sys.argv[1]; KN = sys.argv[-1].split(",")
src = open('twoblock_test.py').read().split("start = [w[0] for w in walks]")[0]
exec(src)
start = [w[0] for w in walks]
names = [n for n, s, a in toks]
Kn = KN
K = {names.index(x) for x in Kn}
r = find_mtb(mv, start, twin, K)
print(which, 'run', len(mv), 'K', Kn, '->', None if r is None else ('interval', r[0], r[1], 'new length', len(r[2])))
