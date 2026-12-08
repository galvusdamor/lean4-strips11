import json
R=json.load(open('results.json'))
R.sort(key=lambda r:(r['n'],r['name']))
def mm(r,k): a,b=r[k+'_min'],r[k+'_max']; return f"{a}" if a==b else f"{a}..{b}"
o=[]
o.append("""# sec65: charging maps on M2 triples

Scripts: `charge.py` (4 worker processes, reuses `sec64/chains.py` instance list, `sec50/lib.py` enumeration; same caps: all plans if <=2000 (`full`), else 2000 sampled; 300 for n=13/14 families; seed 1), `report.py` (this README), `results.json`, `run.log`. Cells are `min..max` over analysed plans (single number if equal).

Definitions per triple (x,b,c,d) (as in sec64): R1-forced-WW = exists s in R1, s' in R2 consecutive writes of one variable y. b-only = Past cap R1 empty. (R1-forced-WW implies s in Past, so b-only is a subset of not-R1-forced-WW.)
Q2 map: pick (s,s') with smallest s' (then smallest s); image = y-triple (y_prev, s, s') if s is not y's first write, else no image (`noprev`). Path length counted in triples (nodes); roots = triples with no preimage; the image has strictly smaller d, so the map is acyclic and every maximal path starts at a root.
Q3: b-only triple, p = precondition var of b, e = first write of p in Past; key = (p, p_prev = last write of p before b, e); branching = max number of distinct x whose b-only triples share a key.

## Table (per instance)

| instance | n | #plans | analysed | triples | #b-only | #not-WW | noprev (WW triples with no image) | collisions (Q2a) | #roots | longest path (nodes) | Q3 branching | Q3 no e |
|---|---|---|---|---|---|---|---|---|---|---|---|---|""")
for r in R:
    o.append(f"| {r['name']} | {r['n']} | {r['nplans']:.3g} | {r['analysed']}{'' if r['full'] else ' (sampled)'} | {mm(r,'nt')} | {mm(r,'bonly')} | {mm(r,'nonww')} | {mm(r,'noprev')} | {mm(r,'coll')} | {mm(r,'nroots')} | {mm(r,'longest')} | {mm(r,'q3')} | {mm(r,'q3none')} |")
nz=[r['name'] for r in R if r['zero_b_plans']>0 and r['bonly_min']==0]
o.append("")
o.append("## Aggregates")
o.append(f"* Instances: {len(R)}; full: {sum(r['full'] for r in R)}.")
o.append(f"* Max over all plans of #collisions (injectivity failures): {max(r['coll_max'] for r in R)}; max preimage count: {max(r['maxpre_max'] for r in R)}.")
o.append(f"* Instances with a plan with zero b-only triples: {sum(r['zero_b_plans']>0 for r in R)} of {len(R)}; instances with a plan with zero not-WW triples: {sum(r['zero_nonww_plans']>0 for r in R)}.")
nb=[r for r in R if r['nt_max']>0]
o.append(f"* Among {len(nb)} instances having triples: zero-b-only plan exists in {sum(r['zero_b_plans']>0 for r in nb)}; zero-not-WW plan exists in {sum(r['zero_nonww_plans']>0 for r in nb)}.")
o.append(f"* Q3: max branching over all: {max(r['q3_max'] for r in R)}; Q3 'no e in Past' (max over plans/instances): {max(r['q3none_max'] for r in R)}.")
o.append("")
o.append("## Scaling of longest charge path (min..max over plans)")
for pre,lab in (('fam:engine_','engine (fam n=13,14)'),('engine_cert_n','engine_cert'),('fam:P_','P_n fam n=13,14'),('P_','P_n (sec55)'),('fam:twogoal_','two-goal')):
    rows=[r for r in R if (r['name'].split(':',1)[-1].startswith(pre.replace('fam:','')) if pre.startswith('fam:') else r['name'].split(':',1)[-1].startswith(pre) and not r['name'].startswith('fam:'))]
    if pre.startswith('fam:'): rows=[r for r in R if r['name'].startswith(pre)]
    o.append(f"* {lab}: "+", ".join(f"n={r['n']}: {mm(r,'longest')}" for r in sorted(rows,key=lambda r:r['n'])))
open('README_tables.md','w').write("\n".join(o))
