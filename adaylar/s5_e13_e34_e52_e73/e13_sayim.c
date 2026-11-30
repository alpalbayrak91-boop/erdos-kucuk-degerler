#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* Erdos13 r=2: count subsets of [N] with no a<min(b,c), a | b+c (b=c allowed); also max size & count of max */
static int N; static int sel[64]; static long long tot, cntmax; static int best;
static int ok_add(int x){ /* adding x as the largest element so far (process increasing) */
  /* x is largest; need for all a in set (a<x): for all b in set with b>a (incl x), a !| (x+b); also a !| 2x */
  for(int a=1;a<x;a++) if(sel[a]){
     if((2*x)%a==0) return 0;
     for(int b=a+1;b<x;b++) if(sel[b] && (x+b)%a==0) return 0;
  }
  return 1;
}
static void rec(int x,int sz){
  if(x>N){ tot++; if(sz>best){best=sz;cntmax=1;} else if(sz==best) cntmax++; return; }
  rec(x+1,sz);
  if(ok_add(x)){ sel[x]=1; rec(x+1,sz+1); sel[x]=0; }
}
int main(int argc,char**argv){
  int M=atoi(argv[1]);
  for(N=1;N<=M;N++){ tot=0;cntmax=0;best=0; memset(sel,0,sizeof sel); rec(1,0);
    printf("N=%d F=%lld f=%d C=%lld\n",N,tot,best,cntmax); fflush(stdout);}
}
