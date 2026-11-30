#include <stdio.h>
#include <string.h>
int n,p[16],used[16]; long long T,cmin,cmax; int mn,mx; static unsigned char seen[200];
void rec(int d){ if(d==n){ memset(seen,0,n*(n+1)/2+1); int c=0; for(int u=0;u<n;u++){int t=0; for(int v=u;v<n;v++){t+=p[v]; if(!seen[t]){seen[t]=1;c++;}}}
  T+=c; if(c<mn){mn=c;cmin=1;}else if(c==mn)cmin++; if(c>mx){mx=c;cmax=1;}else if(c==mx)cmax++; return;}
  for(int i=1;i<=n;i++) if(!used[i]){used[i]=1;p[d]=i;rec(d+1);used[i]=0;} }
int main(){ for(n=1;n<=11;n++){T=0;mn=1<<30;mx=0;cmin=cmax=0;rec(0);printf("n=%d Smin=%d Smax=%d T=%lld Cmin=%lld Cmax=%lld\n",n,mn,mx,T,cmin,cmax);fflush(stdout);} }
