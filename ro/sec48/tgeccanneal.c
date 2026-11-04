// Anneal over STRIPS-1-1 instances (action set + start state) to maximise the WORST-CASE
// shortest plan length over all goals (= max over TG configurations of the TG distance from the
// set of subsets of sI).  Exact BFS over 3^n configurations.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned long long X = 88172645463325252ULL;
static unsigned rnd(void){ X ^= X<<13; X ^= X>>7; X ^= X<<17; return (unsigned)X; }
static double urand(void){ return (rnd() & 0xFFFFFF) / (double)0x1000000; }
#define MAXA 200
int n, A, N, pow3[14];
int pv[MAXA], pb[MAXA], ev[MAXA], eb[MAXA];
int *dist, *q;
static int decode_dig(int code, int v){ for (int i=0;i<v;i++) code/=3; return code%3; }
static int setdig(int code, int v, int d){ int p=pow3[v]; int old=(code/p)%3; return code + (d-old)*p; }
int ecc(int *myc, int sI, int *bestc) {
  for (int i=0;i<N;i++) dist[i]=-1;
  int h=0,t=0;
  for (int mask=0; mask < (1<<n); mask++) {
    int code=0;
    for (int v=0; v<n; v++) if ((mask>>v)&1) code += (((sI>>v)&1)?2:1)*pow3[v];
    if (dist[code]<0){ dist[code]=0; q[t++]=code; }
  }
  while (h<t) {
    int code=q[h++];
    for (int i=0;i<A;i++) {
      int p=decode_dig(code,pv[i]); int want = pb[i]?2:1;
      if (p!=want) continue;
      int ncode = -1;
      if (ev[i]==pv[i]) ncode = setdig(code, ev[i], eb[i]?2:1);
      else if (decode_dig(code,ev[i])==0) {
        ncode = setdig(setdig(code, pv[i], 0), ev[i], eb[i]?2:1);
      }
      if (ncode>=0 && ncode!=code && dist[ncode]<0){ dist[ncode]=dist[code]+1; q[t++]=ncode; }
      if (ev[i]!=pv[i] && decode_dig(code,ev[i])==0) {
        int sc = setdig(code, ev[i], eb[i]?2:1);
        if (dist[sc]<0){ dist[sc]=dist[code]+1; q[t++]=sc; }
      }
    }
  }
  int overall=0;
  for (int i=0;i<=n;i++) bestc[i]=0;
  for (int code=0; code<N; code++) {
    if (dist[code]<0) continue;
    int x=code, tok=0; while (x){ if (x%3) tok++; x/=3; }
    if (dist[code]>bestc[tok]) bestc[tok]=dist[code];
    if (dist[code]>overall) overall=dist[code];
  }
  return overall;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int secs=atoi(argv[2]); int seed=atoi(argv[3]);
  X ^= seed*2654435761ULL; pow3[0]=1; for(int i=1;i<=n;i++) pow3[i]=pow3[i-1]*3; N=pow3[n];
  dist=malloc(sizeof(int)*N); q=malloc(sizeof(int)*N);
  int *bc=malloc(sizeof(int)*(n+1));
  A = 3*n; int sI;
  for (int i=0;i<A;i++){ pv[i]=rnd()%n; pb[i]=rnd()&1;
    if (rnd()%8==0){ ev[i]=pv[i]; eb[i]=!pb[i]; } else { do ev[i]=rnd()%n; while(ev[i]==pv[i]); eb[i]=rnd()&1; } }
  sI = rnd()%(1<<n);
  int cur = ecc(0,sI,bc);
  int best = cur; int bestA[MAXA], bestsI=sI;
  memcpy(bestA, pv, sizeof(int)*A);
  // save arrays properly
  int spv[MAXA],spb[MAXA],sev[MAXA],seb[MAXA];
  for(int i=0;i<A;i++){spv[i]=pv[i];spb[i]=pb[i];sev[i]=ev[i];seb[i]=eb[i];}
  int bpv[MAXA],bpb[MAXA],bev[MAXA],beb[MAXA];
  for(int i=0;i<A;i++){bpv[i]=spv[i];bpb[i]=spb[i];bev[i]=sev[i];beb[i]=seb[i];}
  int bS=sI;
  for (long it=0; ; it++) {
    if ((it & 1023)==0) {
      extern time_t time(time_t*);
      static time_t t0=0; if(t0==0) t0=time(0); if (time(0)-t0>=secs) break;
      if ((it & 8191)==0) fprintf(stderr,"it=%ld cur=%d best=%d\n",it,cur,best);
    }
    int save_pv=pv[0];
    int i = rnd()%A;
    int opv=pv[i],opb=pb[i],oev=ev[i],oeb=eb[i],osI=sI;
    if (rnd()%3==0) { sI = rnd()%(1<<n); }
    else {
      int what = rnd()%4;
      if (what==0) pv[i]=rnd()%n; else if (what==1) pb[i]=rnd()&1;
      else if (what==2) ev[i]=rnd()%n; else eb[i]=rnd()&1;
      if (ev[i]==pv[i] && (rnd()&1)) { eb[i]=!pb[i]; }
    }
    int v = ecc(0,sI,bc);
    double T = 3.0;
    if (v>=cur || urand() < 0.001) { cur=v; } else { pv[i]=opv;pb[i]=opb;ev[i]=oev;eb[i]=oeb;sI=osI; }
    if (cur>best) { best=cur; for(int j=0;j<A;j++){bpv[j]=pv[j];bpb[j]=pb[j];bev[j]=ev[j];beb[j]=eb[j];} bS=sI;
      printf("n=%d new best=%d sI=%d\n", n, best, bS); fflush(stdout); }
    (void)save_pv;
  }
  printf("FINAL n=%d best=%d  ", n, best);
  printf("ecc by tok: "); for(int i=0;i<=n;i++) printf("%d ", bc[i]); printf("\n");
  for(int j=0;j<A;j++) printf("%d %d %d %d\n", bpv[j],bpb[j],bev[j],beb[j]);
  printf("sI %d\n", bS);
  return 0;
}
