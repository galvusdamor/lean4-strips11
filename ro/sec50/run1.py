import sys, json, os
sys.path.insert(0, os.path.dirname(__file__))
from lib import analyse
from tasks import all_tasks
maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 12
rows = []
for name, n, acts, goal in all_tasks(maxn):
    r = analyse(name, n, acts, goal)
    rows.append(r); print(json.dumps(r), flush=True)
json.dump(rows, open(os.path.join(os.path.dirname(__file__), 'task1.json'), 'w'), indent=1)
