/* Second, independently written exhaustive checker (no shared code with e585.c).
   For each graph6 line: decide whether there is a vertex set S (|S|>=3) and two
   edge-disjoint cycles both with vertex set exactly S.
   Method: for every S with min degree >= 4 in G[S] (necessary), enumerate ALL
   Hamiltonian cycles of G[S] as edge bitmasks and look for a disjoint pair.
   Output modes: default prints "<g6> <0|1>" (1 = good); -g prints good only;
   -s summary only.  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int n, A[20][20], eid[20][20];
static u128 *cyc; static long ncyc, capc;
static int S[20], k, vis[20], path[20];
static int found;
static void addcyc(u128 m){
  for(long i=0;i<ncyc;i++) if(!(cyc[i]&m)){found=1;return;}
  if(ncyc==capc){capc=capc?2*capc:1024;cyc=realloc(cyc,capc*sizeof(u128));}
  cyc[ncyc++]=m;
}
static void dfs(int d,u128 m){
  if(found) return;
  int cur=path[d-1];
  if(d==k){ if(A[cur][S[0]] && path[1]<path[k-1]) addcyc(m|((u128)1<<eid[cur][S[0]])); return;}
  for(int t=1;t<k;t++){int v=S[t]; if(!vis[v]&&A[cur][v]){vis[v]=1;path[d]=v;dfs(d+1,m|((u128)1<<eid[cur][v]));vis[v]=0; if(found)return;}}
}
static int good(void){
  int e=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) eid[i][j]=eid[j][i]=e++;
  for(int sz=5; sz<=n; sz++){
    /* iterate subsets of size sz */
    unsigned lim=1u<<n;
    for(unsigned s=0;s<lim;s++){ if(__builtin_popcount(s)!=sz) continue;
      k=0; for(int i=0;i<n;i++) if(s>>i&1) S[k++]=i;
      int ok=1; for(int a=0;a<k&&ok;a++){int d=0; for(int b=0;b<k;b++) d+=A[S[a]][S[b]]; if(d<4) ok=0;}
      if(!ok) continue;
      ncyc=0; found=0; memset(vis,0,sizeof vis); vis[S[0]]=1; path[0]=S[0];
      dfs(1,0);
      if(found) return 0;
    }
  }
  return 1;
}
static int rd(const char*s){ n=s[0]-63; memset(A,0,sizeof A); int bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){val=*p++-63;bit=6;} bit--; if(val>>bit&1)A[i][j]=A[j][i]=1;} return n;}
int main(int argc,char**argv){
  int mode=0; if(argc>1&&!strcmp(argv[1],"-g"))mode=1; if(argc>1&&!strcmp(argv[1],"-s"))mode=2;
  char line[512]; long tot=0,g=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; rd(line); int r=good(); tot++; g+=r;
    if(mode==0) printf("%s %d\n",line,r); else if(mode==1&&r) puts(line);}
  fprintf(stderr,"graphs=%ld good=%ld\n",tot,g); return 0; }
