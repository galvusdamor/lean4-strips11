# summary (ok, R, W) of an action word; R,W: dict var->val. Check composition vs simulation.
import random
def summ_act(a):
    pre, eff = a
    return (True, dict(pre), dict(eff))
def comp(s1, s2):
    ok1, R1, W1 = s1; ok2, R2, W2 = s2
    ok = ok1 and ok2
    R = dict(R1)
    for v, b in R2.items():
        if v in W1:
            ok = ok and W1[v] == b
        else:
            if v in R1 and R1[v] != b: ok = False
            R[v] = b
    W = dict(W1); W.update(W2)
    return (ok, R, W)
def sim(word, s):
    for pre, eff in word:
        if any(s[v] != b for v, b in pre.items()): return None
        s = dict(s); s.update(eff)
    return s
bad = 0
for it in range(20000):
    n = random.randint(1, 5)
    def ra():
        pre = {v: random.randrange(2) for v in random.sample(range(n), random.randint(0, min(2, n)))}
        eff = {v: random.randrange(2) for v in random.sample(range(n), random.randint(1, min(2, n)))}
        return (pre, eff)
    word = [ra() for _ in range(random.randint(1, 7))]
    # random bracketing = random SLP shape
    def build(ws):
        if len(ws) == 1: return summ_act(ws[0])
        k = random.randint(1, len(ws) - 1)
        return comp(build(ws[:k]), build(ws[k:]))
    ok, R, W = build(word)
    s = {v: random.randrange(2) for v in range(n)}
    direct = sim(word, s)
    pred = None
    if ok and all(s[v] == b for v, b in R.items()):
        pred = dict(s); pred.update(W)
    if pred != direct: bad += 1
print("mismatches", bad)
