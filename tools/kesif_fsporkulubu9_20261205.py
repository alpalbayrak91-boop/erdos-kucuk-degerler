import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from functools import lru_cache
from math import comb, isqrt
import numpy as np

@lru_cache(None)
def dp_cog(s, allow):
    if s == 1: return 1
    if s not in allow: return 0
    sub = tuple(sorted(s - x for x in allow if x < s))
    dp = [1] + [0]*s
    for p in range(1, s):
        w = dp_cog(p, sub)
        if w:
            ndp = dp[:]
            for k in range(1, s // p + 1):
                ways = comb(w + k - 1, k)
                for t in range(k*p, s + 1):
                    ndp[t] += dp[t - k*p]*ways
            dp = ndp
    return dp[s]

def harm_cog(n):
    res = 1
    for r in range(2, isqrt(n) + 1):
        if n % (r*r) == 0:
            l1 = n // (r*r)
            st = tuple(l1*k*k for k in range(1, r + 1))
            res += dp_cog(n, st) - dp_cog(n, st[1:])
    return res

srg_max, srg_ok = 0.0, 0
for n in range(4, 251):
    for d in range(1, n - 1):
        for c in range(1, d + 1):
            if (c*(n - d - 1)) % d == 0:
                a = d - 1 - (c*(n - d - 1)) // d
                q = isqrt((a - c)**2 + 4*(d - c))
                if 0 <= a < d and q*q == (a - c)**2 + 4*(d - c) and (a - c + q) % 2 == 0:
                    r, s = (a - c + q) // 2, (a - c - q) // 2
                    f, rem = divmod(-d - (n - 1)*s, r - s)
                    if rem == 0 and 0 < f < n - 1 and d > r:
                        srg_max = max(srg_max, ((d - s)/(d - r))**0.5)
                        if (d - s) % (d - r) == 0 and isqrt((d - s)//(d - r))**2 == (d - s)//(d - r):
                            srg_ok += 1

A = np.zeros((625, 625))
A[0, 1:] = A[1:, 0] = 1.0
for i in range(24):
    u0 = 1 + 24*i
    for j in range(24):
        u = u0 + j
        A[u, u0:u0+24] = 1.0
        A[u, 1+j:577:24] = 1.0
        A[u, u] = 0.0
L, I = np.diag(A.sum(1)) - A, np.eye(625)
v, c = np.unique(np.round(np.linalg.eigvalsh(L)).astype(int), return_counts=True)
p4 = A[np.ix_([1, 25, 26, 50], [1, 25, 26, 50])].astype(int)
err = int(np.max(np.abs((L @ (L - I)) @ ((L - 25*I) @ ((L - 49*I) @ (L - 625*I))))))
print("cog_1_18:", [harm_cog(n) for n in range(1, 19)])
print("cog_sq_1_8:", [harm_cog(k*k) for k in range(1, 9)])
print(f"SRG_hits:{srg_ok} max_ratio:{srg_max:.6f}")
print("G625_P4:", p4.sum(1).tolist(), int(p4.sum()//2), "err:", err)
print("G625_spec:", dict(zip(v.tolist(), c.tolist())))
