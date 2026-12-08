import random, math, sys, json, time
from tmpl import *
m = int(sys.argv[1]); seed = int(sys.argv[2]); budget = float(sys.argv[3]); maxact = int(sys.argv[4]) if len(sys.argv) > 4 else 14
rng = random.Random(seed)
KE = 5
def rand_act():
    while True:
        a = (rng.randrange(2), rng.randrange(m), rng.randrange(2), rng.randrange(m), rng.randrange(2))
        if a[0] == 0 and a[1] == a[3] and a[2] == a[4]: continue
        return a
def score(tm):
    Ls = []
    for k in range(1, KE+1):
        l = L(tm, k, 4000)
        if l < 0: return -1, Ls
        Ls.append(l)
    if Ls[0] < 1: return -1, Ls
    # growth: ratio L4/L3 plus L3/L2 ; require nondegenerate
    r = Ls[4]/Ls[3] + Ls[3]/Ls[2] if Ls[2] >= 3 else 0.1*Ls[4]
    return r + 0.001*Ls[4], Ls
def mutate(tm):
    t = json.loads(json.dumps(tm)); t['acts'] = [tuple(a) for a in t['acts']]
    r = rng.random()
    if r < .3 and len(t['acts']) < maxact: t['acts'].append(rand_act())
    elif r < .5 and len(t['acts']) > 2: t['acts'].pop(rng.randrange(len(t['acts'])))
    elif r < .85 and t['acts']: t['acts'][rng.randrange(len(t['acts']))] = rand_act()
    elif r < .93: j = rng.randrange(m); t['init'][j] ^= 1
    else: t['goal'] = (rng.randrange(m), rng.randrange(2))
    return t
best = (-1, None, None); t0 = time.time(); log = []
while time.time()-t0 < budget:
    tm = dict(m=m, acts=[rand_act() for _ in range(rng.randrange(4, 10))], init=[rng.randrange(2) for _ in range(m)], goal=(rng.randrange(m), rng.randrange(2)))
    sc, Ls = score(tm); T = 0.3
    for step in range(2500):
        if time.time()-t0 > budget: break
        t2 = mutate(tm); s2, L2 = score(t2)
        if s2 >= sc or (s2 > 0 and rng.random() < math.exp((s2-sc)/T)) or sc < 0:
            tm, sc, Ls = t2, s2, L2
            if sc > best[0]:
                best = (sc, tm, Ls); print(f"m={m} seed={seed} t={time.time()-t0:.0f} score={sc:.3f} L={Ls}", flush=True)
        T = max(0.02, T*0.998)
sc, tm, Ls = best
tm['acts'] = [list(a) for a in tm['acts']]; tm['goal'] = list(tm['goal'])
full = []
for k in range(1, 8):
    if k*m+1 > 25: break
    full.append(L(tm, k))
print("FINAL", m, seed, sc, full)
json.dump(dict(template=tm, L=full, score=sc), open(f"best2_m{m}_s{seed}.json", "w"))
