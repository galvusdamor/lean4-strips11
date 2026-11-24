import json, itertools
from tmpl import *
def one_hot(initstate, goalstate, variant):
    # vars 0 xa,1 xb,2 xc,3 hab,4 hbc,5 hca ; src0 own, src1 prev
    A = []
    gate = {0:0, 1:2, 2:1}           # move s->s+1 demands prev one-hot of this state (reverse order a,c,b)
    for s in range(3):
        t = (s+1) % 3; h = 3+s; u = (s+2) % 3
        if variant == 'handshake':
            A += [(1,gate[s],1,h,1), (0,h,1,t,1), (0,t,1,s,0), (0,s,0,h,0)]
        elif variant == 'handshake_ownfirst':   # own-state arms helper, prev gates the set
            A += [(0,s,1,h,1), (1,gate[s],1,t,1), (0,t,1,s,0), (0,s,0,h,0)]
        elif variant == 'direct':               # prev gates xt:=1 directly
            A += [(1,gate[s],1,t,1), (0,t,1,s,0)]
        elif variant == 'direct_reset_gated':   # own gates set, prev gates reset
            A += [(0,s,1,t,1), (1,gate[s],1,s,0)]
    init = [0]*6; init[initstate] = 1
    return dict(m=6, acts=A, init=init, goal=(goalstate,1))
def ring(r, variant, goalpos):
    # ring vars y0..y_{r-1}; token at pos p => y_p=1. readable literals: y_p. "state" = p mod 3 (r=6: two copies) gate on y_q
    A = []
    for p in range(r):
        q = (p+1) % r
        if variant == 'free':       # ungated own rotation (sanity: gating absent)
            A += [(0,p,1,q,1),(0,q,1,p,0)]
        elif variant == 'gated_set':
            g = [0,2,1][p % 3]   # prev ring position demanded: reverse order, any of copies p%3 or p%3+3
            A += [(1,g,1,q,1),(0,q,1,p,0)]
        elif variant == 'gated_reset':
            g = [0,2,1][p % 3]
            A += [(0,p,1,q,1),(1,g,1,p,0)]
    init = [0]*r; init[0] = 1
    return dict(m=r, acts=A, init=init, goal=(goalpos,1))
def gray(variant, goal):
    # vars 0 p,1 q,2 lock ; states a=(0,0) b=(0,1) c=(1,1) ; readable via literals: a: p=0 ... not single literal! use extra decode vars
    A = []
    # 3 states need: a = p0&q0 not single literal -> use readable r_a (3), state bits p,q: vars 0 p,1 q,2 lock,3 ra,4 rb,5 rc
    # r_x decoders each set/reset by single precondition on own bits only; a: ra:=1 pre p=0? imperfect (that's the point)
    gate = {0:0,1:2,2:1}
    A += [(1,3+gate[0],1,2,1),   # lock:=1 pre prev.ra (a->b step arms)
          (0,2,1,1,1),(0,1,1,3,0),(0,1,1,4,1),(0,2,0,2,0)]
    return dict(m=6, acts=A, init=[0,0,0,1,0,0], goal=(goal,1))
if __name__ == '__main__':
    res = {}
    for var in ['handshake','handshake_ownfirst','direct','direct_reset_gated']:
        for i in range(3):
            for g in range(3):
                if i == g: continue
                tm = one_hot(i, g, var); s = seq(tm, 4)
                res[f"onehot/{var}/i{i}g{g}"] = s; print("onehot", var, i, g, s, flush=True)
    for r in (3, 6):
        for var in ('free', 'gated_set', 'gated_reset'):
            for g in range(1, r):
                tm = ring(r, var, g); s = seq(tm, 6)
                res[f"ring{r}/{var}/g{g}"] = s; print("ring", r, var, g, s, flush=True)
    json.dump(res, open('hand_results.json', 'w'), indent=1)
