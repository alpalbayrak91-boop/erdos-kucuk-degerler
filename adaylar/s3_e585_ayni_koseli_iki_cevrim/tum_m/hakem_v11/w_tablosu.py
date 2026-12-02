#!/usr/bin/env python3
"""Hakem v1.1: Lemma 5.14 (cluster table) bagimsiz yeniden hesap.
Kendi DP'm (durum = 4 ardisik indeksin secimi; min-plus) + kucuk durumlarda kaba kuvvet.
Secim kodu s in {0,1,2,3}: bit0 = x_i in X, bit1 = y_i in X.
omega(d) = 8,5,2,1 (d = induklenmis derece)."""
import itertools
import sys

import numpy as np

OM = [8, 5, 2, 1]
INF = 10 ** 6


def w_index(sm2, sm1, s0, sp1, sp2):
    """index j'deki koselerin agirligi; s(j-2),...,s(j+2)"""
    t = 0
    if s0 & 1:
        d = (sm1 & 1) + (sp1 & 1) + ((s0 >> 1) & 1)
        t += OM[d]
    if s0 & 2:
        d = ((sm2 >> 1) & 1) + ((sp2 >> 1) & 1) + (s0 & 1)
        t += OM[d]
    return t


# durum (a,b,c,d) = s(j-3), s(j-2), s(j-1), s(j); kod = a*64+b*16+c*4+d
ST = list(itertools.product(range(4), repeat=4))
code = {s: i for i, s in enumerate(ST)}


def trans(forbid_double_empty=True):
    """M[i,k] = (s(j-3..j) -> s(j-2..j+1)) maliyeti = w(j-1)"""
    M = np.full((256, 256), INF, dtype=np.int64)
    for (a, b, c, d) in ST:
        for e in range(4):
            if forbid_double_empty and d == 0 and e == 0:
                continue
            M[code[(a, b, c, d)], code[(b, c, d, e)]] = w_index(a, b, c, d, e)
    return M


def minplus(A, B):
    C = np.empty_like(A)
    for i in range(A.shape[0]):
        C[i] = np.min(A[i][:, None] + B, axis=0)
    return np.minimum(C, INF)


def W_lin(Lmax):
    """W(L): indeksler 0..L, s(0)!=0, s(L)!=0, ardisik iki bos yok; disari bos."""
    M = trans(True)
    out = {}
    # baslangic: s(-3..-1)=0, s(0)=e != 0 ; henuz agirlik yok
    v = np.full(256, INF, dtype=np.int64)
    for e in (1, 2, 3):
        v[code[(0, 0, 0, e)]] = 0
    # index -1'in agirligi 0 (bos) -> s(1) eklerken w(-1)=0 hesaplanir zaten (bos)
    for L in range(0, Lmax + 1):
        # v: durum s(L-3..L) iken, w(<= L-2) toplanmis
        # kapat: s(L) != 0, s(L+1)=s(L+2)=0 ekle: w(L-1), w(L) ekle
        best = INF
        for (a, b, c, d) in ST:
            val = v[code[(a, b, c, d)]]
            if val >= INF or d == 0:
                continue
            tot = val + w_index(a, b, c, d, 0) + w_index(b, c, d, 0, 0)
            best = min(best, tot)
        out[L] = int(best)
        # bir adim ilerle (s(L+1) secimi; ardisik bos yasak)
        v = np.min(v[:, None] + M, axis=0)
        v = np.minimum(v, INF)
    return out


def W_cyc(mmax):
    M = trans(True)
    P = M.copy()  # M^1
    out = {}
    for m in range(2, mmax + 1):
        P = minplus(P, M)  # M^m
        if m >= 5:
            out[m] = int(np.min(np.diag(P)))
    return out


def brute_lin(L):
    best = INF
    for sel in itertools.product(range(4), repeat=L + 1):
        if sel[0] == 0 or sel[-1] == 0:
            continue
        if any(sel[i] == 0 and sel[i + 1] == 0 for i in range(L)):
            continue
        s = lambda i: sel[i] if 0 <= i <= L else 0
        t = sum(w_index(s(j - 2), s(j - 1), s(j), s(j + 1), s(j + 2)) for j in range(L + 1))
        best = min(best, t)
    return best


def brute_cyc(m):
    """dogrudan GP(m,2) uzerinde kose kumeleri; tum dairesel bosluklar <= 2"""
    best = INF
    V = [('x', i) for i in range(m)] + [('y', i) for i in range(m)]
    adj = {v: set() for v in V}
    for i in range(m):
        for a, b in ((('x', i), ('x', (i + 1) % m)), (('x', i), ('y', i)), (('y', i), ('y', (i + 2) % m))):
            adj[a].add(b); adj[b].add(a)
    for mask in range(1, 1 << (2 * m)):
        X = {V[k] for k in range(2 * m) if mask >> k & 1}
        idx = sorted({v[1] for v in X})
        gaps = [(idx[(k + 1) % len(idx)] - idx[k]) % m or m for k in range(len(idx))]
        if max(gaps) > 2:
            continue
        t = sum(OM[len(adj[v] & X)] for v in X)
        best = min(best, t)
    return best


if __name__ == "__main__":
    WL = W_lin(80)
    WC = W_cyc(80)
    ok_a = all(WL[L] == (L + 8 if L % 2 == 0 else (10 if L == 1 else L + 11)) for L in range(0, 76))
    ok_b = all(WC[m] == (m if m % 2 == 0 else m + 5) for m in range(5, 81))
    print("W(L), L=0..80:", [WL[L] for L in range(81)])
    print("Wc(m), m=5..80:", [WC[m] for m in range(5, 81)])
    print("Lemma 5.14(a) formulu L=0..75 tutuyor:", ok_a)
    print("Lemma 5.14(b) formulu m=5..80 tutuyor:", ok_b)
    print("W(L)>36 icin L>=29 (L<=80):", all(WL[L] > 36 for L in range(29, 81)), " W(28)=", WL[28])
    print("Wc(m)>36 icin m>=37 (m<=80):", all(WC[m] > 36 for m in range(37, 81)), " Wc(36)=", WC[36])
    bl = {L: brute_lin(L) for L in range(0, 8)}
    print("kaba kuvvet W(L) L=0..7:", bl, "DP ile ayni:", all(bl[L] == WL[L] for L in bl))
    bc = {m: brute_cyc(m) for m in range(5, 10)}
    print("kaba kuvvet Wc(m) m=5..9 (dogrudan GP(m,2)):", bc, "DP ile ayni:", all(bc[m] == WC[m] for m in bc))
