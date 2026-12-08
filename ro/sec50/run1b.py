import sys, json, os
sys.path.insert(0, os.path.dirname(__file__))
from lib import analyse
from tasks import eng_fam, farthest_goal
rows=[]
for n in range(11, 15):
    a = eng_fam(n); r = analyse(f'engine_cert_n{n}', n, a, farthest_goal(n, a), nsamp=5000)
    rows.append(r); print(json.dumps(r), flush=True)
json.dump(rows, open(os.path.join(os.path.dirname(__file__), 'task1b.json'), 'w'), indent=1)
