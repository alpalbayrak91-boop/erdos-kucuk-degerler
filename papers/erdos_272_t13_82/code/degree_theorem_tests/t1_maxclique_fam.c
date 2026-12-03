/* T1: exact max |G| for every N, z, nonempty Q subset of [N]\{z}.
   Candidates: A subset [N], z in A, A&Q nonempty AP. Edge: A&B is an AP (nonempty since contains z).
   Max clique: bitset branch and bound with greedy colouring bound (Tomita MCQ style).
   Usage: t1 N  -> prints per (z,Q) the max; summary on stderr-free stdout. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXV 2048
#define W 32
typedef struct { uint64_t w[W]; } bs;
static int N, nv, nw;
static int vmask[MAXV];
static bs adj[MAXV];
static unsigned char isap[1<<13];
static int best; static int cur[64], bestcl[64];
static int popc(const bs*a){int c=0;for(int i=0;i<nw;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static int ap(int m){ /* m nonzero bitmask over bits 0..N-1 */
  int el[16],k=0; for(int i=0;i<N;i++) if(m>>i&1) el[k++]=i;
  if(k<=2) return 1; int d=el[1]-el[0]; for(int i=2;i<k;i++) if(el[i]-el[i-1]!=d) return 0; return 1; }
static void expand(bs P, int size){
  /* colour P greedily */
  int order[MAXV], col[MAXV], cnt=0;
  bs U=P; int c=0;
  while(1){ int any=0; for(int i=0;i<nw;i++) if(U.w[i]) any=1; if(!any) break;
    c++; bs Q=U;
    while(1){ int v=-1; for(int i=0;i<nw;i++) if(Q.w[i]){ v=i*64+__builtin_ctzll(Q.w[i]); break;} if(v<0) break;
      U.w[v>>6]&=~(1ULL<<(v&63)); Q.w[v>>6]&=~(1ULL<<(v&63));
      for(int i=0;i<nw;i++) Q.w[i]&=~adj[v].w[i];
      order[cnt]=v; col[cnt]=c; cnt++; }
  }
  for(int t=cnt-1;t>=0;t--){
    if(size+col[t]<=best) return;
    int v=order[t];
    bs NP; for(int i=0;i<nw;i++) NP.w[i]=P.w[i]&adj[v].w[i];
    int e=0; for(int i=0;i<nw;i++) if(NP.w[i]) e=1;
    cur[size]=v;
    if(!e){ if(size+1>best){ best=size+1; for(int k=0;k<=size;k++) bestcl[k]=cur[k]; } }
    else expand(NP,size+1);
    P.w[v>>6]&=~(1ULL<<(v&63));
  }
}
int main(int argc,char**argv){
  N=atoi(argv[1]); int full=(1<<N)-1;
  for(int m=1;m<=full;m++) isap[m]=ap(m);
  int cn2=N*(N-1)/2; int globalmax=0; long npairs=0, neq=0;
  for(int z=0;z<N;z++){
    int rest=full&~(1<<z);
    for(int Q=rest;Q;Q=(Q-1)&rest){
      nv=0;
      for(int A=1;A<=full;A++){ if(!(A>>z&1)) continue; int r=A&Q; if(!r||!isap[r]) continue; vmask[nv++]=A; }
      nw=(nv+63)/64;
      for(int i=0;i<nv;i++){ memset(&adj[i],0,sizeof(bs));
        for(int j=0;j<nv;j++) if(i!=j && isap[vmask[i]&vmask[j]]) adj[i].w[j>>6]|=1ULL<<(j&63); }
      bs P; memset(&P,0,sizeof P); for(int i=0;i<nv;i++) P.w[i>>6]|=1ULL<<(i&63);
      best=0; expand(P,0);
      npairs++; if(best>globalmax) globalmax=best;
      if(best==cn2) neq++;
      printf("z=%d Q=", z+1); for(int i=0;i<N;i++) if(Q>>i&1) printf("%d,",i+1);
      printf(" nv=%d max=%d%s", nv, best, best>cn2?" VIOLATION": (best==cn2?" EQ":""));
      printf(" FAM="); for(int k=0;k<best;k++) printf("%d;", vmask[bestcl[k]]); printf("\n");
      if(best>cn2){ fflush(stdout); }
    }
  }
  printf("SUMMARY N=%d pairs=%ld max=%d C(N,2)=%d eq_pairs=%ld\n",N,npairs,globalmax,cn2,neq);
  return 0;
}
