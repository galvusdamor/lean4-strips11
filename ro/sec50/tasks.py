import re, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from lib import build
from collections import deque
LEAN = os.path.join(os.path.dirname(__file__), '..', '..', 'lean', 'Strips11')
def parse_lean(fname, goalname='goalL'):
    t = open(os.path.join(LEAN, fname)).read()
    def lit(m): return (int(m[0]), 1 if m[1] == 'true' else 0)
    am = re.search(r'def actL.*?:=\s*\[(.*?)\]\s*\n', t, re.S)
    acts = []
    for m in re.finditer(r'⟨⟨(\d+), (true|false)⟩, ⟨(\d+), (true|false)⟩⟩', am.group(1)):
        acts.append((int(m[1]), 1 if m[2]=='true' else 0, int(m[3]), 1 if m[4]=='true' else 0))
    gm = re.search(r'def goalL.*?:=\s*\[(.*?)\]', t, re.S)
    goal = {int(m[1]): 1 if m[2]=='true' else 0 for m in re.finditer(r'⟨(\d+), (true|false)⟩', gm.group(1))}
    return acts, goal
def eng_fam(n):
    HUB = [((2,1),(0,0)),((1,1),(4,1)),((4,1),(2,0)),((3,1),(4,0)),((4,1),(1,1)),((0,0),(4,0)),
           ((4,0),(1,0)),((2,0),(4,1)),((4,0),(2,1)),((2,1),(3,1)),((1,0),(0,1)),((1,0),(3,0))]
    a = list(HUB) + [((0,1),(5,1)),((3,0),(5,0))]
    for j in range(6, n): a += [((j-1,0),(j,0)),((j-1,1),(j,1))]
    return [(p[0],p[1],e[0],e[1]) for p,e in a]
def farthest_goal(n, acts):
    G = None
    N = 1 << n
    d = [-1]*N; d[0] = 0; q = deque([0])
    while q:
        s = q.popleft()
        for a in acts:
            pv,pb,ev,eb = a
            if ((s>>pv)&1)==pb:
                t = (s|(1<<ev)) if eb else (s&~(1<<ev))
                if d[t] < 0: d[t] = d[s]+1; q.append(t)
    e = max(d); s = d.index(e)
    return {v: (s>>v)&1 for v in range(n)}
def pn(n):
    def altF(a,j): return False if j<a else ((j-a)%2==0)
    def glF(n,j):
        if n%2==0: return j in (0,2) or altF(3,j)
        return j in (0,2,3) or altF(4,j)
    acts=[]
    for i in range(n-1):
        for b in (0,1): acts.append((i,b,i+1,b))
    acts += [(n-1,1,0,0),(n-1,0,0,1),(2,0,0,1)]
    return acts, {j: 1 if glF(n,j) else 0 for j in range(n)}
def engtask(L):
    H=[(2,1,0,0),(1,1,4,1),(4,1,2,0),(3,1,4,0),(4,1,1,1),(0,0,4,0),(4,0,1,0),(2,0,4,1),(4,0,2,1),(2,1,3,1),(1,0,0,1),(1,0,3,0)]
    acts=list(H)+[(0,1,5,1),(3,0,5,0)]
    for k in range(L-1): acts += [(5+k,0,5+k+1,0),(5+k,1,5+k+1,1)]
    goal={i:1 for i in range(5)}
    for i in range(L): goal[5+i] = 1 if (L-i)%2==1 else 0
    return 5+L, acts, goal
def all_tasks(maxeng=14):
    T = []
    for n in range(6, maxeng+1):
        a = eng_fam(n); T.append((f'engine_cert_n{n}', n, a, farthest_goal(n, a)))
    for n in range(6, 13):
        a, g = pn(n); T.append((f'P_{n}', n, a, g))
    for L in range(1, 7):
        n, a, g = engtask(L); T.append((f'engTask_L{L}', n, a, g))
    for f, n in (('Path6.lean',6),('Path7.lean',7),('Path8.lean',8)):
        a, g = parse_lean(f); T.append((f.split('.')[0], n, a, g))
    # Path6 uses partial goal; Refute.lean 5-var instance
    a = [(1,1,4,1),(4,1,2,0),(4,1,1,1),(0,0,4,0),(4,0,1,0),(2,0,4,1),(4,0,2,1),(2,1,3,1),(1,0,0,1)]
    T.append(('Refute5', 5, a, {0:1,1:1,3:1}))
    return T
