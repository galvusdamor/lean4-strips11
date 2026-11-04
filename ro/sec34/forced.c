// MX with k tokens of S states each, digraph arcs annealed (no loops), twin matching annealed,
// fixed start.  Objective: max over targets c and tokens t of the MINIMUM number of moves of t
// over all shortest runs from the start to c ("forced moves").  Exact (BFS + DP on shortest-path DAG).
// Usage: ./forced k S seconds seed [tmpl]   tmpl 0: any digraph; 1: undirected star (S=3) / path
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#define MAXK 12
#define MAXS 5
int k,S,N,pw[MAXK+1],tmpl;
int tw[MAXK*MAXS], st[MAXK], arc[MAXK*MAXS][MAXS];
int *dist,*q,*g;
static unsigned long long X=88172645463325252ULL; static unsigned rnd(){X^=X<<13;X^=X>>7;X^=X<<17;return (unsigned)X;}
static inline void dec(int c,int*pos){for(int t=0;t<k;t++){pos[t]=c%S;c/=S;}}
int valid(int c){int pos[MAXK];dec(c,pos);for(int t=0;t<k;t++){int s=S*t+pos[t];int o=tw[s];if(o>=0&&pos[o/S]==o%S)return 0;}return 1;}
int eval(int *bt,int *bc){ int c0=0; for(int t=0;t<k;t++) c0+=st[t]*pw[t]; if(!valid(c0)) return -1;
  for(int i=0;i<N;i++) dist[i]=-1; int h=0,tl=0; dist[c0]=0; q[tl++]=c0;
  while(h<tl){int c=q[h++]; int pos[MAXK]; dec(c,pos);
    for(int t=0;t<k;t++){int s=S*t+pos[t]; for(int j=0;j<S;j++){ if(!arc[s][j]) continue; int s2=S*t+j; int o=tw[s2];
        if(o>=0&&pos[o/S]==o%S) continue; int c2=c+(j-pos[t])*pw[t]; if(dist[c2]<0){dist[c2]=dist[c]+1;q[tl++]=c2;}}}}
  int best=0;
  for(int tt=0;tt<k;tt++){ for(int i=0;i<N;i++) g[i]=1<<29; g[c0]=0;
    for(int qi=0;qi<tl;qi++){int c=q[qi]; int pos[MAXK]; dec(c,pos);
      for(int t=0;t<k;t++){int s=S*t+pos[t]; for(int j=0;j<S;j++){ if(!arc[s][j]) continue; int s2=S*t+j; int o=tw[s2];
          if(o>=0&&pos[o/S]==o%S) continue; int c2=c+(j-pos[t])*pw[t]; if(dist[c2]!=dist[c]+1) continue;
          int v=g[c]+(t==tt); if(v<g[c2]) g[c2]=v;}}}
    for(int qi=0;qi<tl;qi++){int c=q[qi]; if(g[c]>best){best=g[c];*bt=tt;*bc=c;}}}
  return best;}
void randarcs(){ for(int s=0;s<S*k;s++) for(int j=0;j<S;j++) arc[s][j]=0;
  for(int t=0;t<k;t++) for(int a=0;a<S;a++) for(int b=0;b<S;b++){ if(a==b) continue;
    if(tmpl==1){ if(abs(a-b)==1) arc[S*t+a][b]=1; } else if(tmpl==2){ if(a<b && rnd()%2==0) arc[S*t+a][b]=arc[S*t+b][a]=1; } else arc[S*t+a][b]=rnd()%3==0; } }
void randmatch(){ for(int s=0;s<S*k;s++) tw[s]=-1; int perm[MAXK*MAXS]; for(int i=0;i<S*k;i++) perm[i]=i;
  for(int i=S*k-1;i>0;i--){int j=rnd()%(i+1);int x=perm[i];perm[i]=perm[j];perm[j]=x;}
  for(int i=0;i+1<S*k;i+=2){int a=perm[i],b=perm[i+1]; if(a/S==b/S) continue; tw[a]=b;tw[b]=a;}}
int main(int argc,char**argv){ k=atoi(argv[1]); S=atoi(argv[2]); double secs=atof(argv[3]); X^=atoi(argv[4])*2654435761ULL; tmpl=argc>5?atoi(argv[5]):0;
  pw[0]=1; for(int i=1;i<=k;i++) pw[i]=pw[i-1]*S; N=pw[k]; dist=malloc(4*N); q=malloc(4*N); g=malloc(4*N);
  randarcs(); randmatch(); for(int t=0;t<k;t++) st[t]=rnd()%S; int bt,bc; int cur=eval(&bt,&bc), best=cur;
  int btw[MAXK*MAXS], bst[MAXK], barc[MAXK*MAXS][MAXS], BT=0, BC=0;
  clock_t t0=clock(); long it=0; double T=1.5;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){ it++;
    int otw[MAXK*MAXS], ost[MAXK], oarc[MAXK*MAXS][MAXS]; memcpy(otw,tw,sizeof tw); memcpy(ost,st,sizeof st); memcpy(oarc,arc,sizeof arc);
    int r=rnd()%10;
    if(r<5){ int a=rnd()%(S*k), b=rnd()%(S*k); if(a/S==b/S) continue; int pa=tw[a], pb=tw[b]; if(pa==b) continue;
      if(pa>=0) tw[pa]=-1; if(pb>=0) tw[pb]=-1; tw[a]=b; tw[b]=a; if(pa>=0&&pb>=0&&pa/S!=pb/S&&pa!=b&&pb!=a){tw[pa]=pb;tw[pb]=pa;} }
    else if(r<6){ int a=rnd()%(S*k); int pa=tw[a]; if(pa>=0){tw[pa]=-1;tw[a]=-1;} }
    else if(r<8){ st[rnd()%k]=rnd()%S; }
    else if(tmpl==0){ int s=rnd()%(S*k); int j=rnd()%S; if(j!=s%S) arc[s][j]^=1; }
    else if(tmpl==2){ int s=rnd()%(S*k); int j=rnd()%S; if(j!=s%S){ arc[s][j]^=1; arc[S*(s/S)+j][s%S]=arc[s][j]; } }
    int nv=eval(&bt,&bc);
    if(cur<0 || (nv>=0 && (nv>=cur || exp((nv-cur)/T)>(rnd()%10000)/10000.0))){cur=nv; if(cur>best){best=cur;BT=bt;BC=bc;memcpy(btw,tw,sizeof tw);memcpy(bst,st,sizeof st);memcpy(barc,arc,sizeof arc);}}
    else {memcpy(tw,otw,sizeof tw);memcpy(st,ost,sizeof st);memcpy(arc,oarc,sizeof arc);}
    T=0.05+1.0*(1-(double)(clock()-t0)/CLOCKS_PER_SEC/secs);
  }
  printf("k=%d S=%d tmpl=%d best forced moves %d (token %d) iters %ld\n",k,S,tmpl,best,BT,it);
  for(int t=0;t<k;t++){printf("T%d start %d:",t,bst[t]); for(int j=0;j<S;j++){int s=S*t+j; printf(" [%d~",j); if(btw[s]>=0)printf("T%d.%d",btw[s]/S,btw[s]%S); else printf("-");
      printf(" ->"); for(int jj=0;jj<S;jj++) if(barc[s][jj]) printf("%d",jj); printf("]");} printf("\n");}
  int pos[MAXK]; int c=BC; for(int t=0;t<k;t++){pos[t]=c%S;c/=S;} printf("target"); for(int t=0;t<k;t++) printf(" %d",pos[t]); printf("\n");
}
