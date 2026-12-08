// annealer: max BFS distance init=0 -> goal (c literals), NoSelf actions.
// usage: an n c M iters rngseed T0 [seedfile]   seedfile: "a pv pb ev eb" / "g v b" lines
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef struct {int pv,pb,ev,eb;} Act;
static int NOSELF=0;static int n,c,M; static unsigned long long rs;
static unsigned rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (unsigned)(rs>>11);}
static double ur(){return (rnd()&0xFFFFFF)/16777216.0;}
typedef struct {Act a[64]; int m; int gv[8],gb[8];} Task;
static int dist[1<<12], q[1<<12];
static double eval(Task*t,int*Lout){
  int N=1<<n,gm=0,gval=0;
  for(int i=0;i<c;i++){gm|=1<<t->gv[i]; if(t->gb[i])gval|=1<<t->gv[i];}
  for(int s=0;s<N;s++)dist[s]=-1;
  int h=0,tl=0;q[tl++]=0;dist[0]=0;
  while(h<tl){int s=q[h++];
    if((s&gm)==gval){*Lout=dist[s];return dist[s]+0.002*tl;}
    for(int i=0;i<t->m;i++){Act*a=&t->a[i];
      if(((s>>a->pv)&1)==a->pb){int u=a->eb?(s|1<<a->ev):(s&~(1<<a->ev));
        if(dist[u]<0){dist[u]=dist[s]+1;q[tl++]=u;}}}}
  *Lout=-1;return 0;
}
static Act ra(){Act a;a.pv=rnd()%n;do a.ev=rnd()%n;while(NOSELF&&a.ev==a.pv);a.pb=rnd()&1;a.eb=rnd()&1;return a;}
static void rg(Task*t,int i){int ok;do{ok=1;t->gv[i]=rnd()%n;for(int j=0;j<c;j++)if(j!=i&&t->gv[j]==t->gv[i]&&(j<i||t->gv[j]!=0||1))ok=ok&&(j>i&&0);}while(!ok&&0);
  // simple distinctness
  for(;;){int ok2=1;for(int j=0;j<c;j++)if(j!=i&&t->gv[j]==t->gv[i])ok2=0;if(ok2)break;t->gv[i]=rnd()%n;}
  t->gb[i]=rnd()&1;}
int main(int argc,char**argv){
  if(getenv("NOSELF"))NOSELF=1;n=atoi(argv[1]);c=atoi(argv[2]);M=atoi(argv[3]);long iters=atol(argv[4]);rs=atoll(argv[5])*2654435761ULL+88172645463325252ULL;double T0=atof(argv[6]);
  Task cur;memset(&cur,0,sizeof cur);
  if(argc>7){FILE*f=fopen(argv[7],"r");char k;int x,y,z,w;cur.m=0;int gi=0;
    while(fscanf(f," %c",&k)==1){if(k=='a'){fscanf(f,"%d %d %d %d",&x,&y,&z,&w);cur.a[cur.m++]=(Act){x,y,z,w};}
      else{fscanf(f,"%d %d",&x,&y);if(gi<c){cur.gv[gi]=x;cur.gb[gi]=y;gi++;}}}
    fclose(f);
    // fill extra goal literals randomly
    for(;gi<c;gi++){cur.gv[gi]=-1;}
    for(int i=0;i<c;i++)if(cur.gv[i]<0){cur.gv[i]=0;rg(&cur,i);}
  } else {cur.m=M;for(int i=0;i<M;i++)cur.a[i]=ra();for(int i=0;i<c;i++)cur.gv[i]=-1;for(int i=0;i<c;i++){cur.gv[i]=0;rg(&cur,i);}}
  if(cur.m>M)M=cur.m>64?64:cur.m;
  int L;double sc=eval(&cur,&L);Task best=cur;int bL=L;double bs=sc;
  for(long it=0;it<iters;it++){
    double T=T0*(1.0-(double)it/iters)+0.01;
    Task nx=cur;int r=rnd()%10;
    if(r<5){int i=rnd()%nx.m;nx.a[i]=ra();}
    else if(r<8){int i=rnd()%nx.m;int f=rnd()%4;Act*a=&nx.a[i];
      if(f==0){a->pv=rnd()%n;if(NOSELF&&a->pv==a->ev)a->pv=(a->pv+1)%n;}
      else if(f==1)a->pb^=1;
      else if(f==2){a->ev=rnd()%n;if(NOSELF&&a->ev==a->pv)a->ev=(a->ev+1)%n;}
      else a->eb^=1;}
    else if(r==8){if(rnd()&1){if(nx.m<M)nx.a[nx.m++]=ra();else nx.a[rnd()%nx.m]=ra();}else if(nx.m>1){int i=rnd()%nx.m;nx.a[i]=nx.a[--nx.m];}}
    else {int i=rnd()%c;if(rnd()&1)nx.gb[i]^=1;else rg(&nx,i);}
    int L2;double s2=eval(&nx,&L2);
    if(s2>=sc||ur()<exp((s2-sc)/T)){cur=nx;sc=s2;L=L2;
      if(L>bL||(L==bL&&s2>bs)){best=cur;bL=L;bs=s2;}}
  }
  printf("L %d\n",bL);
  for(int i=0;i<best.m;i++)printf("a %d %d %d %d\n",best.a[i].pv,best.a[i].pb,best.a[i].ev,best.a[i].eb);
  for(int i=0;i<c;i++)printf("g %d %d\n",best.gv[i],best.gb[i]);
  return 0;}
