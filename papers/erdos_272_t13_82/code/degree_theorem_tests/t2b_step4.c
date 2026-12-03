/* T2b: Step 4 exhaustively, without using compatibility between wide members:
   for every N<=NMAX, z, nonempty Q subset [N]\{z}: gmax = #{d : exists AP A containing z, difference d,
   with z-2d,...,z+2d in A, A subset [N], A&Q nonempty AP}. Check gmax <= c = N-1-|Q|. Also check the inner claim
   |Q & W_d| <= 2 for each such A. */
#include <stdio.h>
#include <stdlib.h>
static int N;
static int isap(int m){ int el[32],k=0; for(int i=0;i<N;i++) if(m>>i&1) el[k++]=i; if(k==0) return 0; if(k<=2) return 1;
  int d=el[1]-el[0]; for(int i=2;i<k;i++) if(el[i]-el[i-1]!=d) return 0; return 1; }
int main(int argc,char**argv){ int NMAX=atoi(argv[1]);
 for(N=2;N<=NMAX;N++){ long pairs=0,viol=0,inner=0; int worst=-99; int full=(1<<N)-1;
  for(int z=0;z<N;z++){ int rest=full&~(1<<z);
   for(int Q=rest;Q;Q=(Q-1)&rest){ pairs++; int c=N-1-__builtin_popcount(Q); int g=0;
    for(int d=1;z-2*d>=0&&z+2*d<N;d++){ int found=0;
      for(int l=2;z-l*d>=0;l++) for(int r=2;z+r*d<N;r++){ int A=0; for(int j=-l;j<=r;j++) A|=1<<(z+j*d);
         int R=A&Q; if(R && isap(R)){ found=1; int Wd=(1<<(z-2*d))|(1<<(z-d))|(1<<(z+d))|(1<<(z+2*d));
           if(__builtin_popcount(R&Wd)>2) inner++; } }
      g+=found; }
    if(g-c>worst) worst=g-c; if(g>c) viol++; } }
  printf("N=%d pairs=%ld max(gmax-c)=%d violations=%ld inner_violations=%ld\n",N,pairs,worst,viol,inner); fflush(stdout);} }
