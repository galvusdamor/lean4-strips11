import sys
from pn import pn
for (pv, pb), (ev, eb) in pn(int(sys.argv[1])): print(pv, pb, ev, eb)
