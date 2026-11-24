"""Sanity: multi-valued (domain 3) 1-dependent chain C^3_k, exact BFS.
v_0 free rotor a->b->c->a (0,1,2). v_i (i>=1): 0->1 needs v_{i-1}=0, 1->2 needs v_{i-1}=2, 2->0 needs v_{i-1}=1.
init all 0, goal v_k = G."""
from collections import deque
def L(k, goal=0, itop=0):
    # goal state of v_k: reach value goal after `steps` ... we use goal = value; with init 0, goal 0 needs a full lap: encode via counter of top moves
    # to force a full lap we make the goal 'v_k = goal' with goal in {1,2}, and a variant goal=0 with a flag: we simply use goal=2 (2 moves) and goal=0 reached after 3 moves via extra var
    n = k + 1
    dem = {0: 0, 1: 2, 2: 1}
    init = (0,) * k + (itop,)
    seen = {init}; dq = deque([(init, 0)])
    while dq:
        s, d = dq.popleft()
        if s[k] == goal: return d
        for i in range(n):
            if i > 0 and s[i-1] != dem[s[i]]: continue
            t = list(s); t[i] = (s[i] + 1) % 3; t = tuple(t)
            if t not in seen: seen.add(t); dq.append((t, d + 1))
if __name__=="__main__":
    for itop,g in ((0,2),(1,0),(2,1)):
        print("init top=%d goal top=%d:"%(itop,g), [L(k,g,itop) for k in range(1,9)])
