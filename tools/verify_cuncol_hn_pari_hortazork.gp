\\ Independent PARI/GP verification for C_uncol(H_n) and Q(n) = C_uncol(H_n)/(n-3)!
\\ Closed form: C_uncol(H_n) = n*(n-3)!*(n^4 - 5*n^3 + 4*n^2 + 30*n - 70) + corr(n)
\\ with corr(3)=+30, corr(4)=+16, corr(5)=0, corr(6)=-72, corr(n>=7)=0.
E3 = 2*(18 + 72*x^2 - 36*x^3 + 13*x^4 - 42*x^5 + 87*x^6 - 82*x^7 + 36*x^8 - 6*x^9)/(1 - x)^6 + O(x^15);
print("n,Q_n,C_egf,C_cf,status");
for(k=0, 11,
  n = k + 3;
  q = polcoeff(E3, k);
  corr = if(n==3, 30, if(n==4, 16, if(n==5, 0, if(n==6, -72, 0))));
  c_cf = n*(n-3)!*(n^4 - 5*n^3 + 4*n^2 + 30*n - 70) + corr;
  c_egf = q*(n-3)!;
  if(c_cf != c_egf, error("MISMATCH at n=", n));
  print(n, ",", q, ",", c_egf, ",", c_cf, ",OK")
);
print("DIV_BY_NFACT:");
for(n=3, 25,
  corr = if(n==3, 30, if(n==4, 16, if(n==5, 0, if(n==6, -72, 0))));
  c = n*(n-3)!*(n^4 - 5*n^3 + 4*n^2 + 30*n - 70) + corr;
  if(c % n! == 0, print(n))
);
print("PARI_ALL_OK=TRUE");
