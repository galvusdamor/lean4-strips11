// Undirected 3-state star MX: token t has states 3t+0 (leaf), 3t+1 (center), 3t+2 (leaf);
// arcs leaf<->center.  Random twin matching across tokens (mode 0: full; mode 1: some untwinned).
// Objective: max over reachable configurations of the BFS distance from a start configuration
// (eccentricity), maximised by simulated annealing over matching and start.
// Usage: ./star3 k seconds seed [dirmode]   dirmode 1: random directed sub-digraphs of the star.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#define MAXK 13
int k, N, pw[MAXK+1], dirmode;
int tw[3*MAXK], st[MAXK], arc[3*MAXK][3]; // arc[s][j]: can token move from s to its state j
int *dist, *q;
static unsigned long long X=88172645463325252ULL; static unsigned rnd(){X^=X<<13;X^=X>>7;X^=X<<17;return (unsigned)X;}
int valid(int c){ int pos[MAXK]; for(int t=0;t<k;t++){pos[t]=c%3;c/=3;}
  for(int t=0;t<k;t++){int s=3*t+pos[t]; int o=tw[s]; if(o>=0 && pos[o/3]==o%3) return 0;} return 1;}
int ecc(int *far){ int c0=0; for(int t=0;t<k;t++) c0+=st[t]*pw[t]; if(!valid(c0)) return -1;
  for(int i=0;i<N;i++) dist[i]=-1; int h=0,tl=0; dist[c0]=0; q[tl++]=c0; int best=0,bc=c0;
  while(h<tl){int c=q[h++]; int d=dist[c]; if(d>best){best=d;bc=c;}
    int pos[MAXK]; int cc=c; for(int t=0;t<k;t++){pos[t]=cc%3;cc/=3;}
    for(int t=0;t<k;t++){int s=3*t+pos[t]; for(int j=0;j<3;j++){ if(!arc[s][j]) continue; int s2=3*t+j;
        int o=tw[s2]; if(o>=0 && pos[o/3]==o%3) continue; int c2=c+(j-pos[t])*pw[t];
        if(dist[c2]<0){dist[c2]=d+1;q[tl++]=c2;}}}}
  *far=bc; return best;}
void randarcs(){ for(int s=0;s<3*k;s++) for(int j=0;j<3;j++) arc[s][j]=0;
  for(int t=0;t<k;t++){ int a=3*t,b=3*t+1,c=3*t+2;
    if(!dirmode){arc[a][1]=arc[b][0]=arc[b][2]=arc[c][1]=1;}
    else { arc[a][1]=rnd()%4!=0; arc[b][0]=rnd()%4!=0; arc[b][2]=rnd()%4!=0; arc[c][1]=rnd()%4!=0; } } }
void randmatch(){ for(int s=0;s<3*k;s++) tw[s]=-1; int perm[3*MAXK]; for(int i=0;i<3*k;i++) perm[i]=i;
  for(int i=3*k-1;i>0;i--){int j=rnd()%(i+1);int x=perm[i];perm[i]=perm[j];perm[j]=x;}
  for(int i=0;i+1<3*k;i+=2){int a=perm[i],b=perm[i+1]; if(a/3==b/3) continue; if(rnd()%8==0) continue; tw[a]=b;tw[b]=a;}}
int main(int argc,char**argv){ k=atoi(argv[1]); double secs=atof(argv[2]); X^=atoi(argv[3])*2654435761ULL; dirmode=argc>4?atoi(argv[4]):0;
  pw[0]=1; for(int i=1;i<=k;i++) pw[i]=pw[i-1]*3; N=pw[k]; dist=malloc(sizeof(int)*N); q=malloc(sizeof(int)*N);
  randarcs(); randmatch(); for(int t=0;t<k;t++) st[t]=rnd()%3; int far; int cur=ecc(&far); int best=cur;
  int btw[3*MAXK], bst[MAXK], barc[3*MAXK][3]; memcpy(btw,tw,sizeof tw); memcpy(bst,st,sizeof st); memcpy(barc,arc,sizeof arc);
  clock_t t0=clock(); long it=0; double T=2.0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){ it++;
    int otw[3*MAXK], ost[MAXK], oarc[3*MAXK][3]; memcpy(otw,tw,sizeof tw); memcpy(ost,st,sizeof st); memcpy(oarc,arc,sizeof arc);
    int r=rnd()%10;
    if(r<5){ // rewire: pick two states, swap partners
      int a=rnd()%(3*k), b=rnd()%(3*k); if(a/3==b/3) continue;
      int pa=tw[a], pb=tw[b]; if(pa==b) continue;
      if(pa>=0) tw[pa]=-1; if(pb>=0) tw[pb]=-1; tw[a]=b; tw[b]=a;
      if(pa>=0&&pb>=0&&pa/3!=pb/3&&pa!=b&&pb!=a){tw[pa]=pb;tw[pb]=pa;} }
    else if(r<7){ int a=rnd()%(3*k); int pa=tw[a]; if(pa>=0){tw[pa]=-1;tw[a]=-1;} }
    else if(r<9){ st[rnd()%k]=rnd()%3; }
    else if(dirmode){ int s=rnd()%(3*k); int j=rnd()%3; if(j!=s%3 && (s%3==1||j==1)) arc[s][j]^=1; }
    int nv=ecc(&far);
    if(cur<0 || nv>=0 && (nv>=cur || exp((nv-cur)/T)>(rnd()%10000)/10000.0)){cur=nv; if(cur>best){best=cur;memcpy(btw,tw,sizeof tw);memcpy(bst,st,sizeof st);memcpy(barc,arc,sizeof arc);}}
    else {memcpy(tw,otw,sizeof tw);memcpy(st,ost,sizeof st);memcpy(arc,oarc,sizeof arc);}
    T=0.05+1.5*(1-(double)(clock()-t0)/CLOCKS_PER_SEC/secs);
  }
  printf("k=%d best ecc %d (iters %ld)\n",k,best,it);
  for(int t=0;t<k;t++){printf("T%d start %d:",t,bst[t]); for(int j=0;j<3;j++){int s=3*t+j; printf(" [%d~",j); if(btw[s]>=0)printf("T%d.%d",btw[s]/3,btw[s]%3); else printf("-");
      printf(" ->"); for(int jj=0;jj<3;jj++) if(barc[s][jj]) printf("%d",jj); printf("]");} printf("\n");}
}
