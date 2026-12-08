// Annealing over translation-invariant STRIPS-1-1 stacked templates.  r vars/level, K levels (n=rK).
// literal = (level offset d in OFFS, local var a, value b). action = (pre lit, eff lit), NoSelf (pre var != eff var).
// goal: per-level template gl[a] (0/1/2=none) for all levels, overridden at top level by gt[], bottom by gb[].
// init: si[a] per level, overridden top sit[], bottom sib[].
// score = 100*(L4-2L3+L2)+L4 (needs L2,L3,L4 finite). usage: ./stack r secs seed offmask(bits: -1,0,1,2 -> 4 bits) [Kmax=4]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
#define MAXA 48
typedef struct { int d1,a1,b1,d2,a2,b2; } TA;
typedef struct { TA t[MAXA]; int m; int si[8],sit[8],sib[8],gl[8],gt[8],gb[8]; } Tpl;
int r, Kmax=4, offs[4], noff;
uint32_t *queue; uint8_t *vis;
static unsigned long long X=88172645463325252ULL;
static unsigned rnd(){X^=X<<13;X^=X>>7;X^=X<<17;return (unsigned)X;}
void randTA(TA*t){ do{ t->d1=offs[rnd()%noff]; t->a1=rnd()%r; t->b1=rnd()&1;
  t->d2=offs[rnd()%noff]; t->a2=rnd()%r; t->b2=rnd()&1;
 }while((t->d1==t->d2&&t->a1==t->a2)); }
static int *pv,*ev,*pb,*eb;
int L(Tpl*T,int K,int limit){
  int n=r*K; size_t N=(size_t)1<<n; int na=0;
  static int PV[MAXA*8],EV[MAXA*8],PB[MAXA*8],EB[MAXA*8]; pv=PV;ev=EV;pb=PB;eb=EB;
  for(int i=0;i<T->m;i++)for(int j=0;j<K;j++){
    int l1=j+T->t[i].d1,l2=j+T->t[i].d2; if(l1<0||l1>=K||l2<0||l2>=K)continue;
    PV[na]=l1*r+T->t[i].a1;EV[na]=l2*r+T->t[i].a2;PB[na]=T->t[i].b1;EB[na]=T->t[i].b2;na++;}
  uint32_t st=0,gm=0,gv=0;
  for(int j=0;j<K;j++)for(int a=0;a<r;a++){int v=j*r+a;
    int s=j==K-1?T->sit[a]:j==0?T->sib[a]:T->si[a];
    int g=j==K-1?T->gt[a]:j==0?T->gb[a]:T->gl[a];
    if(K==1){}
    if(s)st|=1u<<v; if(g!=2){gm|=1u<<v; if(g)gv|=1u<<v;}}
  memset(vis,0,N/8+1);
  size_t h=0,t=0,lend; queue[t++]=st; vis[st>>3]|=1<<(st&7); int d=0;
  while(h<t){ lend=t;
    for(;h<lend;h++){uint32_t u=queue[h]; if((u&gm)==gv)return d;
      for(int i=0;i<na;i++){ if(((u>>PV[i])&1)!=PB[i])continue;
        uint32_t w=EB[i]?(u|(1u<<EV[i])):(u&~(1u<<EV[i]));
        if(!(vis[w>>3]&(1<<(w&7)))){vis[w>>3]|=1<<(w&7);queue[t++]=w;}}}
    d++; if(d>limit)return -1;}
  return -1;
}
int Ls[8];
long score(Tpl*T,int K){
  for(int k=2;k<=K;k++){Ls[k]=L(T,k,100000); if(Ls[k]<0)return -1000000;}
  for(int k=3;k<=K;k++)if(Ls[k]<Ls[k-1])return -500000;
  if(Ls[2]<2)return -400000;
  long mc=1000000; for(int k=4;k<=K;k++){long c=Ls[k]-2*Ls[k-1]+Ls[k-2]; if(c<mc)mc=c;}
  return 100*mc+Ls[K];
}
void randGoal(Tpl*T){for(int a=0;a<r;a++){T->si[a]=rnd()&1;T->sit[a]=rnd()&1;T->sib[a]=rnd()&1;
  T->gl[a]=rnd()%3==0?rnd()&1:2;T->gt[a]=rnd()%3;T->gb[a]=rnd()%3;}}
void pr(Tpl*T,FILE*f,int K,long sc){
  fprintf(f,"{\"r\":%d,\"score\":%ld,\"L\":[",r,sc);
  for(int k=2;k<=K;k++)fprintf(f,"%d%s",Ls[k],k<K?",":"");
  fprintf(f,"],\"actions\":[");
  for(int i=0;i<T->m;i++)fprintf(f,"[[%d,%d,%d],[%d,%d,%d]]%s",T->t[i].d1,T->t[i].a1,T->t[i].b1,T->t[i].d2,T->t[i].a2,T->t[i].b2,i<T->m-1?",":"");
  fprintf(f,"],\"init\":{\"mid\":[");for(int a=0;a<r;a++)fprintf(f,"%d%s",T->si[a],a<r-1?",":"");
  fprintf(f,"],\"top\":[");for(int a=0;a<r;a++)fprintf(f,"%d%s",T->sit[a],a<r-1?",":"");
  fprintf(f,"],\"bot\":[");for(int a=0;a<r;a++)fprintf(f,"%d%s",T->sib[a],a<r-1?",":"");
  fprintf(f,"]},\"goal\":{\"mid\":[");for(int a=0;a<r;a++)fprintf(f,"%d%s",T->gl[a],a<r-1?",":"");
  fprintf(f,"],\"top\":[");for(int a=0;a<r;a++)fprintf(f,"%d%s",T->gt[a],a<r-1?",":"");
  fprintf(f,"],\"bot\":[");for(int a=0;a<r;a++)fprintf(f,"%d%s",T->gb[a],a<r-1?",":"");
  fprintf(f,"]}}\n"); fflush(f);}
int main(int argc,char**argv){
  r=atoi(argv[1]);double secs=atof(argv[2]);X+=atoi(argv[3])*7919ULL;int om=atoi(argv[4]);
  if(argc>5)Kmax=atoi(argv[5]);
  int o[4]={-1,0,1,2};for(int i=0;i<4;i++)if(om>>i&1)offs[noff++]=o[i];
  for(int i=0;i<50;i++)rnd();
  size_t Nmax=(size_t)1<<(r*Kmax); queue=malloc(4*Nmax);vis=malloc(Nmax/8+2);
  clock_t c0=clock(); long best=-1000000; Tpl T,U,B;
  int Ks=Kmax; // cheaper search at K=3 for big r
  while((clock()-c0)<secs*CLOCKS_PER_SEC){
    memset(&T,0,sizeof T);T.m=2*r;for(int i=0;i<T.m;i++)randTA(&T.t[i]);randGoal(&T);
    long sc=score(&T,Ks);
    int iters=r>=5?3000:20000;
    for(int it=0;it<iters&&(clock()-c0)<secs*CLOCKS_PER_SEC;it++){
      double temp=300.0*(1.0-(double)it/iters)+0.05;
      U=T;int q=rnd()%8;
      if(q==0&&U.m<MAXA)randTA(&U.t[U.m++]);
      else if(q==1&&U.m>1){int i=rnd()%U.m;U.t[i]=U.t[--U.m];}
      else if(q<=3)randTA(&U.t[rnd()%U.m]);
      else if(q==4){int a=rnd()%r;int w=rnd()%3;if(w==0)U.si[a]^=1;else if(w==1)U.sit[a]^=1;else U.sib[a]^=1;}
      else if(q==5)U.gl[rnd()%r]=rnd()%3==0?rnd()&1:2;
      else if(q==6)U.gt[rnd()%r]=rnd()%3;
      else U.gb[rnd()%r]=rnd()%3;
      long s2=score(&U,Ks);
      if(s2>=sc||exp((s2-sc)/temp)*1e6>rnd()%1000000){T=U;sc=s2;
        if(sc>best){best=sc;B=T;
          // report
          long s=score(&B,Ks);(void)s; fprintf(stderr,"best r=%d score=%ld L=",r,best);
          for(int k=2;k<=Ks;k++)fprintf(stderr,"%d ",Ls[k]);fprintf(stderr,"\n");
          if(Ks<Kmax){ } }}
    }
  }
  // final: full eval of best
  long s=score(&B,Kmax); pr(&B,stdout,Kmax,s);
}
