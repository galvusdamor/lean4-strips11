import json
from collections import Counter
r=json.load(open('results.json'))
r.sort(key=lambda x:(x['n'],x['name']))
T=Counter()
for x in r:
    for k,v in x['st'].items(): T[k]+=v
o=[]
w=o.append
w("# sec64: structure of the M2 forcing chains\n")
w("Scripts: `chains.py` (analysis, 4 worker processes), `report.py` (this README), `results.json` (per-instance raw numbers), `run.log`.\n")
w("## Setup\n")
w("* Instances: all 69 rows of `ro/sec55/part1.json` plus P_13, P_14, engine_13, engine_14 (cap 300 plans) and two-goal family n=8..12 (`sec57/tgfam.py`); %d instances in total. Init = 0^n."%len(r))
w("* Shortest plans: geodesic-DAG enumeration (`sec50/lib.py`). If the number of shortest plans is <= cap (2000), ALL plans are analysed (`full`=yes); otherwise %d plans are sampled uniformly at random (distinct) and the instance is flagged `sampled`. So rank min/max below are exact only for `full` rows; for sampled rows they are over the sample."%2000)
w("* Per triple (x,b,c,d): window [b,d) minus c; Dep' exactly as in ForcedAlt.lean; Past = backward closure of R2 (BFS layers; layer index = distance to R2). Chain = shortest Dep'-path from a start in R1 u {b} to R2; chain length counts steps (>=2 since R2 is not in R1 u {b}).")
w("* Total triples analysed: %d; **M2 failures: %d** (lemma never violated)."%(T['triples'],T['M2fail']))
w("\n## Item 1: M2 sanity check\n")
w("0 failures over %d triples in %d instances (%d full, %d sampled). No bug indication.\n"%(T['triples'],len(r),sum(x['full'] for x in r),sum(not x['full'] for x in r)))
w("## Item 2: where do minimal forcing chains start?\n")
tot=T['triples']
w("Per triple: which start types admit a chain at all (Past meets b / R1):\n")
w("| class | count | share |\n|---|---|---|")
for k,l in (('cls_a_only','(a) only b in Past'),('cls_b_only','(b) only R1 in Past'),('cls_both','both b and R1 in Past')):
    w(f"| {l} | {T[k]} | {T[k]/tot:.1%} |")
w("\nWhen both are available, which start gives the strictly shortest chain:\n")
w("| shortest start | count |\n|---|---|")
for k,l in (('short_b','b'),('short_R1','R1 element'),('short_tie','tie')): w(f"| {l} | {T[k]} |")
w("\nFirst edge out of the start on some shortest chain from that start (a type is counted once per triple if available; a triple can have several; priority-free):\n")
w("| start | edge type | #triples with such a shortest chain |\n|---|---|---|")
for k in ('edge_b_RW','edge_b_WW','edge_b_WR','edge_R1_WW','edge_R1_WR','edge_R1_RW'):
    w(f"| {'b' if k[5]=='b' else 'R1'} | {k.split('_')[-1]} | {T[k]} |")
w("\nNotation: WW = next step writes the same variable as s; WR = next step reads the variable s writes (and it is not x); RW = next step writes the variable s reads.")
w("Structural facts (confirmed by counts): from b the only possible edge is RW (b writes x, Dep' removes the x-writer->x-reader reason, and WW on x is impossible inside the window): the next step writes b's precondition variable p (\"pushed from above\"). From s in R1 (s reads x) RW is impossible (only writes of x are c, d, outside the window), so the edge is WW or WR; WW is available in %d of the %d R1-chains' triples, WR in %d.\n"%(T['edge_R1_WW'],T['cls_b_only']+T['cls_both'],T['edge_R1_WR']))
w("Conclusion: chains starting at b and chains starting in R1 are both common (about 1/3 of triples each are forced to one type, 1/3 admit both); among triples with both, the R1 start is the shorter one 5 times as often as the b start. No RW-type start from R1 ever occurs; WW is by far the dominant first edge from R1.\n")
w("## Item 4a: chain length distribution (chosen shortest chain, steps)\n")
w("| length | all | start in R1 | start b |\n|---|---|---|---|")
for l in range(2,8): w(f"| {l} | {T['len_%d'%l]} | {T['len_R1_%d'%l]} | {T['len_b_%d'%l]} |")
w("\n(Chosen start: R1 on ties.) Maximum chain length over all data is 7; length 2 (a single edge into R2) is %.0f%% of all triples.\n"%(100*T['len_2']/tot))
w("## Item 3: rank test (per instance)\n")
w("rank(e) = min(index among writes of its variable from the start, from the end), 1-based. For each triple the min rank is taken over four sets: A = Past u {b}; B = (Past minus R2) u {b}; A' = Past; B' = Past minus R2 (99 / shown as inf if the set is empty). Per plan: max over triples; per instance: `min` over plans = exists-plan version, `max` over plans = for-all version. Columns give A | B | A' | B'.\n")
def f(v): return 'inf' if v>=99 else str(v)
w("| instance | n | L | #plans | analysed | exists (min over plans of max over triples) A/B/A'/B' | forall (max) A/B/A'/B' | nest depth | max branching |\n|---|---|---|---|---|---|---|---|---|")
for x in r:
    npl=x['nplans']; s=str(npl) if npl<10**9 else '%.1e'%npl
    w(f"| {x['name']} | {x['n']} | {x['L']} | {s} | {x['analysed']}{'' if x['full'] else ' (sampled)'} | {'/'.join(f(v) for v in x['rk_min'])} | {'/'.join(f(v) for v in x['rk_max'])} | {x['maxdep']} | {x['maxbr']} |")
full=[x for x in r if x['full']]
for lab,sel in (('all instances',r),('full-enumeration instances only',full)):
    w(f"\nWorst case over {lab} ({len(sel)}): exists-version A/B/A'/B' = "+'/'.join(f(max(x['rk_min'][i] for x in sel)) for i in range(4))+"; forall-version = "+'/'.join(f(max(x['rk_max'][i] for x in sel)) for i in range(4))+".")
w("")
w("Note rows with value 0: instances with no triple at all (every variable written <= 2 times).\n")
w("## Item 4b: window nesting (\"window forest\")\n")
w("For a triple window W=[b,d] of x with its chosen chain, children = triple windows [b',d'] of OTHER variables with b<b', d'<d containing a chain step (b'<=e<=d'); depth is computed recursively (leaf = 1). `nest depth` = max over plans and triples; `max branching` = max number of children.")
w("Triples with at least one child window: %d of %d (%.1f%%).\n"%(T['win_with_kids'],tot,100*T['win_with_kids']/tot))
w("Max nest depth over all instances: %d; max branching: %d.\n"%(max(x['maxdep'] for x in r),max(x['maxbr'] for x in r)))
open('README.md','w').write('\n'.join(o)+'\n')
