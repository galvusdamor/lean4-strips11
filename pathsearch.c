// Simulated-annealing search over STRIPS-1-1 ACTION SETS for a long shortest plan from 0^n.
//
// This is how the instance of lean/Strips11/Path6.lean was found: n = 6, 24 actions, shortest
// plan 39 > 36 = n^2 (see path6.py for the exact verification, Path6.lean for the proof).
// The extremal instances are NOT the cycle/scaling families of HANDOFF section 16 (engine, P_n):
// their distance layers in the cube are almost all singletons, i.e. a near-Hamiltonian path.
// Matches the values of Edelkamp-Fink-Gregor-Jonsson-Nebel, arXiv:2602.08708: 29 proved optimal
// at n = 5, 39 verified optimal at n = 6, >= 50 at n = 7.
//
// Compile:  gcc -O2 -DNN=6 -o pathsearch pathsearch.c -lm
// Run:      ./pathsearch <seconds> <T0> [seed]
//
// NEIGHBOURHOOD NOTE (m3, swarm smw3hl9r2).  Plain toggling is right from a cold start, where
// the search must also SHRINK |A|.  To refine a good seed, REWIRING is much better: replace one
// included action by an excluded one (keeping |A| fixed) instead of toggling.  That took the
// one-hole record at n=8 from T8's 51 to 52 in 200 s and reached 54 at n=9, where toggling stalls.
// A 0.5 rewiring mix in THIS cold-start loop was tried and regresses badly (ecc 10 vs 50 at n=8),
// because fixing |A| prevents the shrink; use it in a seeded refinement loop instead.          (writes best<N>.txt: |A| then one action per line)
// A line "pv pb ev eb" is the action  (x_pv = pb) -> (x_ev = eb).
// Score maximised:  sum_s dist(s) + 300 * ecc(0^n)   (dist = BFS from 0^n over the 2^n cube).
// For n = 5 the search reaches ecc = 25 (24 at |G| = 4) in about a minute, against the tree's
// P_5 = 19; for n = 6 it reaches 39 in about 30 s.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#ifndef NN
#define NN 5
#endif
#define N NN
#define S (1<<N)
#define M (2*N*2*N)
static int pv[M],pb[M],ev[M],eb[M],na,incl[M],allv[M][4],m;
static int dist_[S],q[S];
static int bfs(int*sum,int*nd){
  for(int i=0;i<S;i++) dist_[i]=-1;
  int h=0,t=0; dist_[0]=0; q[t++]=0; int best=0,s=0;
  while(h<t){int u=q[h++]; s+=dist_[u];
    for(int a=0;a<na;a++){ if(((u>>pv[a])&1)!=pb[a])continue;
      int w=eb[a]?(u|(1<<ev[a])):(u&~(1<<ev[a]));
      if(dist_[w]<0){dist_[w]=dist_[u]+1; if(dist_[w]>best)best=dist_[w]; q[t++]=w;} } }
  *sum=s; *nd=t; return best;
}
static unsigned long long rs=987654321987ULL;
static double rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (rs>>11)*(1.0/9007199254740992.0); }
static void load(void){ na=0; for(int i=0;i<m;i++) if(incl[i]){pv[na]=allv[i][0];pb[na]=allv[i][1];ev[na]=allv[i][2];eb[na]=allv[i][3];na++;} }
static int gbest=0; static char name[64];
static void save(int cursum,int curecc){
  FILE*f=fopen(name,"w"); fprintf(f,"%d\n",na);
  for(int i=0;i<m;i++) if(incl[i]) fprintf(f,"%d %d %d %d\n",allv[i][0],allv[i][1],allv[i][2],allv[i][3]);
  fclose(f);
  printf("  saved ecc=%d sum=%d |A|=%d\n",curecc,cursum,na); fflush(stdout);
}
int main(int argc,char**argv){
  int secs=argc>1?atoi(argv[1]):60; double T0=argc>2?atof(argv[2]):30.0;
  if (argc>3) rs = strtoull(argv[3], 0, 10) * 2654435761ULL + 12345ULL;
  sprintf(name,"best%d.txt",N);
  m=0; for(int a=0;a<N;a++)for(int b=0;b<2;b++)for(int c=0;c<N;c++)for(int d=0;d<2;d++){allv[m][0]=a;allv[m][1]=b;allv[m][2]=c;allv[m][3]=d;m++;}
  time_t t0=time(0);
  while(time(0)-t0<secs){
    double p=0.08+0.5*rnd();
    for(int i=0;i<m;i++) incl[i]= rnd()<p;
    load(); int cursum,nd; int curecc=bfs(&cursum,&nd);
    double cur = cursum + 300.0*curecc;
    int steps=0;
    while(time(0)-t0<secs){
      steps++;
      double T=T0*exp(-steps/200000.0)+0.05;
      int j=(int)(rnd()*m), k=(int)(rnd()*m); int two = rnd()<0.3;
      incl[j]^=1; if(two) incl[k]^=1;
      load(); int s2,nd2; int e2=bfs(&s2,&nd2);
      double sc = s2 + 300.0*e2;
      if(sc>=cur || rnd()<exp((sc-cur)/T)){ cur=sc; cursum=s2; curecc=e2; }
      else { incl[j]^=1; if(two) incl[k]^=1; load(); }
      if(e2>gbest){ gbest=e2; load(); save(cursum,curecc); }
    }
  }
  printf("best ecc=%d\n",gbest);
  return 0;
}
