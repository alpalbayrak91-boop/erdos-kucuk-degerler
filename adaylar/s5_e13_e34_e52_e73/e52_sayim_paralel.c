#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){ int n=atoi(v[1]); long long ag=0,mg=0,eq=0;
#pragma omp parallel for reduction(+:ag,mg,eq) schedule(dynamic,4096)
  for(long m=1;m<(1L<<n);m++){ unsigned char S[64],P[700]; int A[32],k=0; for(int i=0;i<n;i++) if(m>>i&1) A[k++]=i+1;
    memset(S,0,sizeof S); memset(P,0,sizeof P); int s=0,p=0;
    for(int i=0;i<k;i++) for(int j=i;j<k;j++){ int a=A[i]+A[j], b=A[i]*A[j]; if(!S[a]){S[a]=1;s++;} if(!P[b]){P[b]=1;p++;} }
    if(s>p) ag++; else if(p>s) mg++; else eq++; }
  printf("n=%d add>mul=%lld mul>add=%lld eq=%lld\n",n,ag,mg,eq); }
