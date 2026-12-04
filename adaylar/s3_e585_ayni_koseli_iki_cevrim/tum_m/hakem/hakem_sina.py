#!/usr/bin/python3
"""Bagimsiz hakem sinamasi (E585 T(m), ONSAV_W Lemma T + denetim.py modeli). Yazan: Claude (hakem), 2026-12-02.
Kendi kodum; betiklerden yalniz KARSILASTIRMA icin ice aktarma yapilir."""
import sys, itertools, time
OM = (8, 5, 2, 1)
import os
KL = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # repo copy: tum_m/ (was an absolute local path)

def nbrs_lin(t, i):
    return [("x", i-1), ("x", i+1), ("y", i)] if t == "x" else [("y", i-2), ("y", i+2), ("x", i)]

def omega_set(X, nb):
    return sum(OM[sum(1 for u in nb(*v) if u in X)] for v in X)

# 1) kaba kuvvet W(L), L <= 6
def brute_W(L):
    V = [(t, i) for i in range(L+1) for t in "xy"]
    best = None
    for mask in range(1, 1 << len(V)):
        X = {V[k] for k in range(len(V)) if mask >> k & 1}
        idx = sorted({i for _, i in X})
        if idx[0] != 0 or idx[-1] != L or any(b - a > 2 for a, b in zip(idx, idx[1:])):
            continue
        w = omega_set(X, nbrs_lin)
        if best is None or w < best: best = w
    return best

# 2) kaba kuvvet Wc(m), m <= 9 (bit maskesi)
def brute_Wc(m):
    n = 2*m  # k < m: x_k ; k >= m: y_{k-m}
    nb = []
    for k in range(n):
        if k < m: s = [(k-1) % m, (k+1) % m, m+k]
        else:
            i = k-m; s = [m+(i-2) % m, m+(i+2) % m, i]
        assert len(set(s)) == 3
        nb.append(sum(1 << q for q in s))
    best = None
    full = (1 << m) - 1
    for mask in range(1, 1 << n):
        used = (mask | (mask >> m)) & full
        emp = full & ~used
        # iki ardisik bos indis yok (dairesel)
        if emp & (((emp >> 1) | ((emp & 1) << (m-1))) & full):
            continue
        w = 0; mm = mask
        while mm:
            low = mm & -mm; k = low.bit_length()-1; mm ^= low
            w += OM[bin(mask & nb[k]).count("1")]
            if best is not None and w >= best: break
        if best is None or w < best: best = w
    return best

# 3) kendi DP'm: durum = son dort indisin secimi (bit0 x, bit1 y); agirlik indis i-2 icin, i eklenince
def wt(sel, c):   # sel: dict offset->pattern for offsets -2..2 around index c
    a, b, cc, d, e = sel
    w = 0
    if cc & 1: w += OM[(b & 1) + (d & 1) + (cc >> 1 & 1)]
    if cc & 2: w += OM[(a >> 1 & 1) + (e >> 1 & 1) + (cc & 1)]
    return w

def my_W(L):
    # indisler -2..L+2; -2,-1,L+1,L+2 bos; 0 ve L dolu; ardisik iki bos yok (0..L icinde)
    INF = 10**9
    # durum (p[i-3],p[i-2],p[i-1],p[i]) after placing index i; cost = sum of weights of indices <= i-2
    cur = {}
    for p0 in (1, 2, 3):
        cur[(0, 0, 0, p0)] = 0   # i=0, indices -3,-2,-1 empty
    for i in range(1, L+3):
        nxt = {}
        choices = (0,) if i > L else ((1, 2, 3) if i == L else (0, 1, 2, 3))
        for (a, b, c, d), cost in cur.items():
            for e in choices:
                if i <= L and d == 0 and e == 0: continue
                cst = cost + wt((a, b, c, d, e), None)
                k = (b, c, d, e)
                if cst < nxt.get(k, INF): nxt[k] = cst
        cur = nxt
    return min(cur.values())

def my_Wc_all(M):
    """Wc(m), m = 5..M: per start pattern of indices 0..3, extend and close at every length m."""
    INF = 10**9; best = {m: INF for m in range(5, M+1)}
    for first in itertools.product(range(4), repeat=4):   # indices 0..3
        if any(first[i] == 0 and first[i+1] == 0 for i in range(3)): continue
        f = first
        cur = {first: 0}   # cost = weights of indices 2..m-3
        for m in range(5, M+1):
            nxt = {}
            for (a, b, c, d), cost in cur.items():
                for e in range(4):
                    if d == 0 and e == 0: continue
                    k = (b, c, d, e); cst = cost + wt((a, b, c, d, e), None)
                    if cst < nxt.get(k, INF): nxt[k] = cst
            cur = nxt   # states = indices m-4..m-1
            for (a, b, c, d), cost in cur.items():
                if d == 0 and f[0] == 0: continue          # pair (m-1, 0)
                seq = [a, b, c, d, f[0], f[1], f[2], f[3]]  # indices m-4..m+3
                tot = cost + sum(wt(tuple(seq[p-2:p+3]), None) for p in range(2, 6))  # m-2, m-1, 0, 1
                if tot < best[m]: best[m] = tot
    return best

def main():
    t0 = time.time()
    sys.path.insert(0, KL)
    import kume_agirlik_dp as K
    print("# 1) kaba kuvvet W(L) vs benim DP vs betik DP")
    for L in range(0, 7):
        b, mine, theirs = brute_W(L), my_W(L), K.dogrusal(L)
        print(f"L={L} brute={b} myDP={mine} betikDP={theirs} {'OK' if b == mine == theirs else 'FARK'}")
    print("# 2) kaba kuvvet Wc(m) vs benim DP vs betik DP")
    Kc = K.dairesel(9)
    mall = my_Wc_all(9)
    for m in range(5, 10):
        b, mine = brute_Wc(m), mall[m]
        print(f"m={m} brute={b} myDP={mine} betikDP={Kc[m]} {'OK' if b == mine == Kc[m] else 'FARK'}")
    print("# 3) benim DP: W(L), L=0..75; Wc(m), m=5..80")
    Ws = {L: my_W(L) for L in range(0, 76)}
    print("W:", Ws)
    print("min W(L)-L =", min(Ws[L]-L for L in Ws), "; max L with W<=36 =", max(L for L in Ws if Ws[L] <= 36),
          "; min W over 29..75 =", min(Ws[L] for L in range(29, 76)))
    print("bicim (cift L+8, tek>=3 L+11, W1=10):",
          all(Ws[L] == (L+8 if L % 2 == 0 else (10 if L == 1 else L+11)) for L in Ws))
    Wc = my_Wc_all(80)
    print("Wc:", Wc)
    print("max m with Wc<=36 =", max(m for m in Wc if Wc[m] <= 36),
          "; Wc(m)>36 for all 37..80:", all(Wc[m] > 36 for m in range(37, 81)))
    import re
    logv = {int(a): int(b) for a, b in re.findall(r"^m=\s*(\d+) Wc=(\d+)", open(KL + "/out/kume_agirlik_dp.log").read(), re.M)}
    print("betik gunlugundeki Wc ile ayni (5..80):", len(logv), all(logv[m] == Wc[m] for m in Wc))
    print("betik dogrusal ile ayni (0..75):", all(K.dogrusal(L) == Ws[L] for L in Ws))
    # tasima siniri: kume basina (L+13), agirlik toplami <= 36, en fazla m
    best = {0: 0}
    for _ in range(6):
        nb = dict(best)
        for w0, mv in best.items():
            for L, w in Ws.items():
                if w0 + w <= 36 and nb.get(w0 + w, -1) < mv + L + 13: nb[w0 + w] = mv + L + 13
        best = nb
    print("kumeli durumda en buyuk m (tam sirt cantasi) =", max(best.values()))
    print(f"sure {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"
