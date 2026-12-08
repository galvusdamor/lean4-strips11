"""Template chains of binary gadgets.
Template: m (vars/level), acts = list of (src, pv, pb, ev, eb): src 0 = pre on own level var pv, src 1 = pre on previous level var pv;
effect on own var ev. init = list of m bits (per level), goal = (var, val) on top level.
Level 0's 'previous level' is the constant var T=1 (src1 pb=1 -> unconditional; pb=0 -> dropped).
Variables: level l var j -> l*m+j ; T = k*m (k levels total, k>=1)."""
import ctypes, os, json
lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "libbfs.so"))
lib.bfs.restype = ctypes.c_int
lib.bfs.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_int]
def instance(tm, k):
    m = tm['m']; T = k * m; acts = []
    for l in range(k):
        for (src, pv, pb, ev, eb) in tm['acts']:
            if src == 0: acts.append((l*m+pv, pb, l*m+ev, eb))
            elif l == 0:
                if pb == 1: acts.append((T, 1, l*m+ev, eb))
            else: acts.append(((l-1)*m+pv, pb, l*m+ev, eb))
    init = 0
    for l in range(k):
        for j in range(m):
            if tm['init'][j]: init |= 1 << (l*m+j)
    init |= 1 << T
    gv, gb = tm['goal']; gv += (k-1)*m
    return k*m+1, acts, init, 1 << gv, (gb << gv)
def L(tm, k, maxL=10**6):
    n, acts, init, gm, gv = instance(tm, k)
    if not acts: return -1
    arr = (ctypes.c_int * (4*len(acts)))(*[x for a in acts for x in a])
    return lib.bfs(n, len(acts), arr, init, gm, gv, maxL)
def seq(tm, K=6, nmax=25):
    out = []
    for k in range(1, K+1):
        if k*tm['m']+1 > nmax: break
        out.append(L(tm, k))
    return out
