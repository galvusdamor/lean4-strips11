import sys
sys.path.insert(0, '.')
from ecc import ecc_all
from ringchain2 import build
for K in range(1, int(sys.argv[1]) + 1):
    arcs, twin = build(K)
    b = ecc_all(arcs, twin, [(0, 'h')])
    print('K', K, 'tokens', len(arcs), 'max shortest', b[0], b[1], flush=True)
