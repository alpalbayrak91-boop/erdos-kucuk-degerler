// ens.cpp -- enumerate ALL non-starred AP-intersecting families (cliques) of size >= K, N<=9.
// usage: ens N K out.txt   -> out: one family per line, members as bitmasks (bit i-1 = element i), sorted ascending
// Prints counts per size and number of nodes. Reflection canonicalisation is done afterwards (canon.py).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std;
typedef uint64_t u64;
#ifndef W
#define W 8
#endif
const int MAXV=W*64;
int N,K,M;
vector<uint32_t> mk;
u64 adj[MAXV][W];
u64 avoid_[16][W];
bool isAP(uint32_t m){ if(!m) return false; int el[32],c=0; for(int i=0;i<N;i++) if(m>>i&1) el[c++]=i; if(c<=2) return true; int d=el[1]-el[0]; for(int i=2;i<c;i++) if(el[i]-el[i-1]!=d) return false; return true;}
FILE* out; long long cnt[64]; long long nodes=0; int cl[64];
static inline bool any(const u64*a){ for(int i=0;i<W;i++) if(a[i]) return true; return false;}
static inline bool anyand(const u64*a,const u64*b){ for(int i=0;i<W;i++) if(a[i]&b[i]) return true; return false;}
static inline int popc(const u64*a){int c=0; for(int i=0;i<W;i++) c+=__builtin_popcountll(a[i]); return c;}
void rec(int sz,const u64*P,uint32_t inter){
  nodes++;
  if(sz>=K && inter==0){
    cnt[sz]++;
    uint32_t t[64]; for(int i=0;i<sz;i++) t[i]=mk[cl[i]]; sort(t,t+sz);
    for(int i=0;i<sz;i++) fprintf(out,"%u%c",t[i],i+1<sz?' ':'\n');
  }
  // star prune: each z in inter needs an avoider in P
  if(inter){ for(int z=0;z<N;z++) if(inter>>z&1){ if(!anyand(P,avoid_[z])) return; } }
  // colouring
  int order[MAXV],col[MAXV],n=0;
  u64 U[W]; memcpy(U,P,sizeof U);
  int k=0;
  while(any(U)){
    k++; u64 Q[W]; memcpy(Q,U,sizeof Q);
    while(any(Q)){
      int v=-1; for(int i=0;i<W;i++) if(Q[i]){ v=i*64+__builtin_ctzll(Q[i]); break;}
      for(int i=0;i<W;i++) Q[i]&=~adj[v][i];
      Q[v>>6]&=~(1ULL<<(v&63)); U[v>>6]&=~(1ULL<<(v&63));
      order[n]=v; col[n]=k; n++;
    }
  }
  u64 PP[W]; memcpy(PP,P,sizeof PP);
  for(int idx=n-1;idx>=0;idx--){
    if(sz+col[idx]<K) return;
    int v=order[idx];
    u64 NP[W]; for(int i=0;i<W;i++) NP[i]=PP[i]&adj[v][i];
    cl[sz]=v;
    rec(sz+1,NP,sz==0?mk[v]:(inter&mk[v]));
    PP[v>>6]&=~(1ULL<<(v&63));
  }
}
int main(int argc,char**argv){
  N=atoi(argv[1]); K=atoi(argv[2]); out=fopen(argv[3],"w");
  for(uint32_t m=1;m<(1u<<N);m++) if(__builtin_popcount(m)>=2) mk.push_back(m);
  if(argc>4){ srand(atoi(argv[4])); for(int i=mk.size()-1;i>0;i--){int j=rand()%(i+1); swap(mk[i],mk[j]);} }  // optional random vertex order (cross-check)
  M=mk.size();
  for(int a=0;a<M;a++) for(int b=0;b<M;b++) if(a!=b && isAP(mk[a]&mk[b])) adj[a][b>>6]|=1ULL<<(b&63);
  for(int z=0;z<N;z++) for(int a=0;a<M;a++) if(!(mk[a]>>z&1)) avoid_[z][a>>6]|=1ULL<<(a&63);
  u64 P[W]={0}; for(int a=0;a<M;a++) P[a>>6]|=1ULL<<(a&63);
  clock_t t0=clock();
  rec(0,P,(1u<<N)-1);
  fclose(out);
  printf("N=%d K=%d M=%d nodes=%lld time=%.1fs\n",N,K,M,nodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
  for(int s=0;s<64;s++) if(cnt[s]) printf("size %d: %lld\n",s,cnt[s]);
}
