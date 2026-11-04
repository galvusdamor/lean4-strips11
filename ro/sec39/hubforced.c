// WP3b checkpoint: MX with a designated top cycle of the top map, plus a lower region.
// Every token has dominating state 0 (arcs between nonzero states only go upwards, so 0 lies on
// every cycle).  tmpl 0: mutual top, twin(T0.0) = T1.0.  tmpl 1: 3-ring, twin(Ti.0) = T(i+1).1.
// Other twins annealed.  Objective: max over targets c and top tokens t of the MINIMUM, over all
// shortest runs from the fixed start to c, of the number of entries of t into its state 0.
// Exact: BFS + DP on the shortest-path DAG.   Usage: ./hubforced k S seconds seed tmpl directed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#define MAXK 9
#define MAXS 5
int k,S,N,pw[MAXK+1],tmpl,dir,ntop;
int tw[MAXK*MAXS], st[MAXK], arc[MAXK*MAXS][MAXS];
int *dist,*q,*g;
static unsigned long long X=88172645463325252ULL; static unsigned rnd(){X^=X<<13;X^=X>>7;X^=X<<17;return (unsigned)X;}
static inline void dec(int c,int*pos){for(int t=0;t<k;t++){pos[t]=c%S;c/=S;}}
int valid(int c){int pos[MAXK];dec(c,pos);for(int t=0;t<k;t++){int s=S*t+pos[t];int o=tw[s];if(o>=0&&pos[o/S]==o%S)return 0;}return 1;}
int fixedlock(int s){ int t=s/S, j=s%S; if(t>=ntop) return 0; if(tmpl==0) return j==0; return j==0||j==1; }
void settop(){ if(tmpl==0){ tw[0]=S; tw[S]=0; } else { for(int i=0;i<3;i++){ int a=S*i, b=S*((i+1)%3)+1; tw[a]=b; tw[b]=a; } } }
int eval(int *bt,int *bc,int *blen){ int c0=0; for(int t=0;t<k;t++) c0+=st[t]*pw[t]; if(!valid(c0)) return -1;
  for(int i=0;i<N;i++) dist[i]=-1; int h=0,tl=0; dist[c0]=0; q[tl++]=c0;
  while(h<tl){int c=q[h++]; int pos[MAXK]; dec(c,pos);
    for(int t=0;t<k;t++){int s=S*t+pos[t]; for(int j=0;j<S;j++){ if(!arc[s][j]) continue; int s2=S*t+j; int o=tw[s2];
        if(o>=0&&pos[o/S]==o%S) continue; int c2=c+(j-pos[t])*pw[t]; if(dist[c2]<0){dist[c2]=dist[c]+1;q[tl++]=c2;}}}}
  int best=0;
  for(int tt=0;tt<ntop;tt++){ for(int i=0;i<N;i++) g[i]=1<<29; g[c0]=0;
    for(int qi=0;qi<tl;qi++){int c=q[qi]; int pos[MAXK]; dec(c,pos);
      for(int t=0;t<k;t++){int s=S*t+pos[t]; for(int j=0;j<S;j++){ if(!arc[s][j]) continue; int s2=S*t+j; int o=tw[s2];
          if(o>=0&&pos[o/S]==o%S) continue; int c2=c+(j-pos[t])*pw[t]; if(dist[c2]!=dist[c]+1) continue;
          int v=g[c]+(t==tt&&j==0); if(v<g[c2]) g[c2]=v;}}}
    for(int qi=0;qi<tl;qi++){int c=q[qi]; if(g[c]>best){best=g[c];*bt=tt;*bc=c;*blen=dist[c];}}}
  return best;}
// arcs: a->b allowed if a==0 or b==0 or a<b (dominating state 0); undirected: symmetric, only 0-star plus upward chain pairs
void setarc(int s,int j,int v){ arc[s][j]=v; if(!dir) arc[S*(s/S)+j][s%S]=v; }
int arcok(int a,int b){ if(a==b) return 0; if(dir) return a==0||b==0||a<b; return a==0||b==0; }
void randarcs(){ for(int s=0;s<S*k;s++) for(int j=0;j<S;j++) arc[s][j]=0;
  for(int t=0;t<k;t++) for(int a=0;a<S;a++) for(int b=0;b<S;b++) if(arcok(a,b) && rnd()%2==0) setarc(S*t+a,b,1); }
void randmatch(){ for(int s=0;s<S*k;s++) tw[s]=-1; settop(); int perm[MAXK*MAXS],n=0; for(int i=0;i<S*k;i++) if(!fixedlock(i)) perm[n++]=i;
  for(int i=n-1;i>0;i--){int j=rnd()%(i+1);int x=perm[i];perm[i]=perm[j];perm[j]=x;}
  for(int i=0;i+1<n;i+=2){int a=perm[i],b=perm[i+1]; if(a/S==b/S) continue; tw[a]=b;tw[b]=a;}}
int main(int argc,char**argv){ k=atoi(argv[1]); S=atoi(argv[2]); double secs=atof(argv[3]); X^=atoi(argv[4])*2654435761ULL; tmpl=atoi(argv[5]); dir=atoi(argv[6]);
  ntop = tmpl==0?2:3;
  pw[0]=1; for(int i=1;i<=k;i++) pw[i]=pw[i-1]*S; N=pw[k]; dist=malloc(4*N); q=malloc(4*N); g=malloc(4*N);
  randarcs(); randmatch(); for(int t=0;t<k;t++) st[t]=rnd()%S; int bt=0,bc=0,bl=0; int cur=eval(&bt,&bc,&bl), best=cur;
  int btw[MAXK*MAXS], bst[MAXK], barc[MAXK*MAXS][MAXS], BT=0, BC=0, BL=0;
  clock_t t0=clock(); long it=0; double T=1.5;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){ it++;
    int otw[MAXK*MAXS], ost[MAXK], oarc[MAXK*MAXS][MAXS]; memcpy(otw,tw,sizeof tw); memcpy(ost,st,sizeof st); memcpy(oarc,arc,sizeof arc);
    int r=rnd()%10;
    if(r<5){ int a=rnd()%(S*k), b=rnd()%(S*k); if(a/S==b/S||fixedlock(a)||fixedlock(b)) continue; int pa=tw[a], pb=tw[b]; if(pa==b) continue;
      if(pa>=0) tw[pa]=-1; if(pb>=0) tw[pb]=-1; tw[a]=b; tw[b]=a; if(pa>=0&&pb>=0&&pa/S!=pb/S&&pa!=b&&pb!=a){tw[pa]=pb;tw[pb]=pa;} }
    else if(r<6){ int a=rnd()%(S*k); if(fixedlock(a)) continue; int pa=tw[a]; if(pa>=0){tw[pa]=-1;tw[a]=-1;} }
    else if(r<8){ st[rnd()%k]=rnd()%S; }
    else { int s=rnd()%(S*k); int j=rnd()%S; if(arcok(s%S,j)) setarc(s,j,!arc[s][j]); }
    int a1,a2,a3; int nv=eval(&a1,&a2,&a3);
    if(cur<0 || (nv>=0 && (nv>=cur || exp((nv-cur)/T)>(rnd()%10000)/10000.0))){cur=nv; if(cur>best){best=cur;BT=a1;BC=a2;BL=a3;memcpy(btw,tw,sizeof tw);memcpy(bst,st,sizeof st);memcpy(barc,arc,sizeof arc);}}
    else {memcpy(tw,otw,sizeof tw);memcpy(st,ost,sizeof st);memcpy(arc,oarc,sizeof arc);}
    T=0.05+1.0*(1-(double)(clock()-t0)/CLOCKS_PER_SEC/secs);
  }
  printf("k=%d S=%d tmpl=%d dir=%d best forced hub entries %d (token %d, shortest length %d) iters %ld\n",k,S,tmpl,dir,best,BT,BL,it);
  for(int t=0;t<k;t++){printf("T%d start %d:",t,bst[t]); for(int j=0;j<S;j++){int s=S*t+j; printf(" [%d~",j); if(btw[s]>=0)printf("T%d.%d",btw[s]/S,btw[s]%S); else printf("-");
      printf(" ->"); for(int jj=0;jj<S;jj++) if(barc[s][jj]) printf("%d",jj); printf("]");} printf("\n");}
  int pos[MAXK]; int c=BC; for(int t=0;t<k;t++){pos[t]=c%S;c/=S;} printf("target"); for(int t=0;t<k;t++) printf(" %d",pos[t]); printf("\n");
}
