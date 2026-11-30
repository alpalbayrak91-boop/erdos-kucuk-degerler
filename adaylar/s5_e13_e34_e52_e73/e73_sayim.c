#include <stdio.h>
int main(){ for(int n=1;n<=7;n++){ int pa[32][2],E=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){pa[E][0]=a;pa[E][1]=b;E++;}
  long long cnt=0; int best=0; static int al[128]; int pc[128]; for(int s=0;s<(1<<n);s++)pc[s]=__builtin_popcount(s);
  for(long g=0; g<(1L<<E); g++){ int adj[8]={0}; for(int i=0;i<E;i++) if(g>>i&1){adj[pa[i][0]]|=1<<pa[i][1];adj[pa[i][1]]|=1<<pa[i][0];}
    al[0]=0; int ok=1; for(int s=1;s<(1<<n);s++){int low=__builtin_ctz(s); int r=s&~(1<<low); int a1=al[r], a2=1+al[r&~adj[low]]; al[s]=a1>a2?a1:a2; if(pc[s]>2*al[s]+1){ok=0;break;}}
    if(ok){cnt++; int e=__builtin_popcountl(g); if(e>best)best=e;} }
  printf("n=%d N=%lld E=%d\n",n,cnt,best); fflush(stdout);} }
