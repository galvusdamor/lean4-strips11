import json
R=json.load(open('results.json'))
K=['nt','bonly','q3','q3l','q3lsame','coll','maxpre','pterm','noprev','other','nroots','longest']
def c(r,k):
    a,b=r[k+'_min'],r[k+'_max']; return str(a) if a==b else f'{a}..{b}'
print('| instance | n | analysed | '+' | '.join(K)+' |'); print('|'+'---|'*(len(K)+3))
for r in sorted(R,key=lambda r:(r['n'],r['name'])):
    print(f"| {r['name']} | {r['n']} | {r['analysed']}{'' if r['full'] else ' (s)'} | "+' | '.join(c(r,k) for k in K)+' |')
print()
for k in K: print(f'* max {k}: {max(r[k+"_max"] for r in R)}')
