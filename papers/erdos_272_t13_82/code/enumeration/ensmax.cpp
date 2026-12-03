// ensmax.cpp -- enumerate ALL maximal (under inclusion) non-starred AP-intersecting families, Bron-Kerbosch with pivot.
// usage: ensmax N out.txt   (one family per line, bitmasks). Maximal = clique of the graph on subsets of size>=2 that cannot be extended;
// since a singleton can never be added to a non-starred family, this is maximality among ALL AP-intersecting families.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std;
typedef uint64_t u64;
const int W=8;
int N,M; vector<uint32_t> mk; u64 adj[512][W]; u64 avoid_[16][W];
bool isAP(uint32_t m){ if(!m) return false; int el[32],c=0; for(int i=0;i<N;i++) if(m>>i&1) el[c++]=i; if(c<=2) return true; int d=el[1]-el[0]; for(int i=2;i<c;i++) if(el[i]-el[i-1]!=d) return false; return true;}
FILE* out; long long cntsz[600], total=0, nodes=0; int cl[600];
// (N,a) table over maximal non-starred families: for each a, max deg(x) over (F,x) with a_x=a, and max |F| over F having some x with a_x=a
int tmaxdeg[700], tmaxsz[700]; long long tcount[700];
long long h1v=0,h2v=0,h3v=0,h4v=0,h2any=0,h4any=0;
static inline bool any(const u64*a){ for(int i=0;i<W;i++) if(a[i]) return true; return false;}
static inline bool anyand(const u64*a,const u64*b){ for(int i=0;i<W;i++) if(a[i]&b[i]) return true; return false;}
static inline int popand(const u64*a,const u64*b){int c=0; for(int i=0;i<W;i++) c+=__builtin_popcountll(a[i]&b[i]); return c;}
void bk(int sz,u64*P,u64*X,uint32_t inter){
  nodes++;
  if(!any(P)){
    if(!any(X) && inter==0){
      total++; cntsz[sz]++;
      int deg[16]={0}; for(int i=0;i<sz;i++){ uint32_t m=mk[cl[i]]; for(int x=0;x<N;x++) if(m>>x&1) deg[x]++; }
      int mx=0; for(int x=0;x<N;x++) mx=max(mx,deg[x]);
      int C2=N*(N-1)/2;
      for(int x=0;x<N;x++){ int a=sz-deg[x]; if(deg[x]>tmaxdeg[a]) tmaxdeg[a]=deg[x]; if(sz>tmaxsz[a]) tmaxsz[a]=sz; tcount[a]++; }
      // hypotheses over max-degree elements (strong = holds for ALL max-degree elements; any = holds for SOME)
      bool h1=false; for(int x=0;x<N;x++) if(sz-deg[x]==1) h1=true; if(!h1) h1v++;
      if(mx>C2) h3v++;
      bool h2all=true,h2some=false,h4all=true,h4some=false;
      for(int x=0;x<N;x++) if(deg[x]==mx){
        bool a2=true,a4=true;
        for(int i=0;i<sz;i++){ uint32_t m=mk[cl[i]]; if(m>>x&1){ if(__builtin_popcount(m)>3) a2=false; } else { if(__builtin_popcount(m)<N-2) a4=false; } }
        if(!a2) h2all=false; else h2some=true; if(!a4) h4all=false; else h4some=true; }
      if(!h2all) h2v++; if(!h2some) h2any++; if(!h4all) h4v++; if(!h4some) h4any++;
      if(out){ uint32_t t[600]; for(int i=0;i<sz;i++) t[i]=mk[cl[i]]; sort(t,t+sz);
        for(int i=0;i<sz;i++) fprintf(out,"%u%c",t[i],i+1<sz?' ':'\n'); }
    }
    return;
  }
  if(inter){ for(int z=0;z<N;z++) if(inter>>z&1) if(!anyand(P,avoid_[z])) return; }
  // pivot from P|X maximizing |P & adj[u]|
  int best=-1,bu=-1;
  for(int i=0;i<W;i++){ u64 w=P[i]|X[i]; while(w){ int b=__builtin_ctzll(w); w&=w-1; int u=i*64+b; int c=popand(P,adj[u]); if(c>best){best=c;bu=u;} } }
  u64 C[W]; for(int i=0;i<W;i++) C[i]=P[i]&~adj[bu][i];
  for(int i=0;i<W;i++){ u64 w=C[i]; while(w){ int b=__builtin_ctzll(w); w&=w-1; int v=i*64+b;
    u64 NP[W],NX[W]; for(int j=0;j<W;j++){NP[j]=P[j]&adj[v][j]; NX[j]=X[j]&adj[v][j];}
    cl[sz]=v; bk(sz+1,NP,NX,sz==0?mk[v]:(inter&mk[v]));
    P[v>>6]&=~(1ULL<<(v&63)); X[v>>6]|=(1ULL<<(v&63));
  } }
}
int main(int argc,char**argv){
  N=atoi(argv[1]); out=strcmp(argv[2],"-")?fopen(argv[2],"w"):NULL;
  for(uint32_t m=1;m<(1u<<N);m++) if(__builtin_popcount(m)>=2) mk.push_back(m);
  M=mk.size();
  for(int a=0;a<M;a++) for(int b=0;b<M;b++) if(a!=b && isAP(mk[a]&mk[b])) adj[a][b>>6]|=1ULL<<(b&63);
  for(int z=0;z<N;z++) for(int a=0;a<M;a++) if(!(mk[a]>>z&1)) avoid_[z][a>>6]|=1ULL<<(a&63);
  u64 P[W]={0},X[W]={0}; for(int a=0;a<M;a++) P[a>>6]|=1ULL<<(a&63);
  clock_t t0=clock();
  bk(0,P,X,(1u<<N)-1);
  if(out) fclose(out);
  printf("N=%d M=%d maximal nonstarred=%lld nodes=%lld time=%.1fs\n",N,M,total,nodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
  for(int s=0;s<600;s++) if(cntsz[s]) printf("  size %d: %lld\n",s,cntsz[s]);
  printf("H-violations among maximal families (raw count, not mod reflection): H1 %lld, H2(some max-deg z fails) %lld, H2(all max-deg z fail) %lld, H3 %lld, H4(some fails) %lld, H4(all fail) %lld\n",h1v,h2v,h2any,h3v,h4v,h4any);
  for(int a=0;a<700;a++) if(tcount[a]) printf("TABLE N=%d a=%d maxdeg=%d maxF=%d pairs=%lld\n",N,a,tmaxdeg[a],tmaxsz[a],tcount[a]);
}
