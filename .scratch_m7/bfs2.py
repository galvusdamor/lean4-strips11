from bfs import actions, bfs, path_to, solves, goal_mask
for n in [6,7]:
    st=(1<<n)-1
    dist,par,A=bfs(n,st)
    print("---- n=%d goal=%s"%(n,goal_mask(n)))
    for s in sorted(dist,key=lambda s:(dist[s],s)):
        mark='  <== GOAL' if solves(s,n) else ''
        print("%2d  x=%s%s"%(dist[s],''.join(str(v) for v in ( (s>>i)&1 for i in range(n))),mark))
    best=min((dist[s],s) for s in dist if solves(s,n))[1]
    print("optimal plan:")
    for nm,t in path_to(par,best):
        print("   ",nm,''.join(str(v) for v in ((t>>i)&1 for i in range(n))))
