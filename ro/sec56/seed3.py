import subprocess,sys
n=int(sys.argv[1]); base=open(f'lean{n}.txt').read().splitlines()
acts=[l for l in base if l[0]=='a']; goal=[l for l in base if l[0]=='g']
gv={int(l.split()[1]) for l in goal}
best=(-1,None)
for v in range(n):
    if v in gv: continue
    for b in (0,1):
        txt="\n".join(acts+goal+[f"g {v} {b}"])+"\n"
        open('/tmp/claude-1000/seed_tmp.txt','w').write(txt)
        L=int(subprocess.check_output(['./an',str(n),'3','0','0','1','1','/tmp/claude-1000/seed_tmp.txt']).split()[1])
        if L>best[0]: best=(L,txt)
print(n,best[0]); open(f'seed3_n{n}.txt','w').write(best[1])
