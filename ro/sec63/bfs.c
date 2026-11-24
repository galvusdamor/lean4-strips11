#include <stdint.h>
#include <stdlib.h>
#include <string.h>
// acts: 4 ints per action (pv,pb,ev,eb). returns shortest plan length init->goal or -1; cap on states visited via maxL
static uint32_t *Q=0; static size_t Qcap=0; static uint8_t *V=0; static size_t Vcap=0;
int bfs(int n,int na,const int*acts,uint32_t init,uint32_t gmask,uint32_t gval,int maxL){
  size_t N=(size_t)1<<n;
  if(Qcap<N){free(Q);Q=malloc(N*4);Qcap=N;}
  if(Vcap<(N>>3)+1){free(V);V=malloc((N>>3)+1);Vcap=(N>>3)+1;}
  memset(V,0,(N>>3)+1);
  uint32_t pm[256],pv[256],em[256]; int eb[256];
  for(int i=0;i<na;i++){pm[i]=1u<<acts[4*i];pv[i]=acts[4*i+1]?pm[i]:0;em[i]=1u<<acts[4*i+2];eb[i]=acts[4*i+3];}
  size_t h=0,t=0; Q[t++]=init; V[init>>3]|=1<<(init&7);
  if((init&gmask)==gval) return 0;
  int d=0;
  while(h<t){
    size_t e=t; d++; if(d>maxL) return -1;
    for(;h<e;h++){ uint32_t s=Q[h];
      for(int i=0;i<na;i++){ if((s&pm[i])!=pv[i]) continue;
        uint32_t u=eb[i]?(s|em[i]):(s&~em[i]); if(u==s) continue;
        if(V[u>>3]&(1<<(u&7))) continue; V[u>>3]|=1<<(u&7);
        if((u&gmask)==gval) return d; Q[t++]=u; } }
  }
  return -1;
}
