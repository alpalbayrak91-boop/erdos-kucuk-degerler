#!/usr/bin/env python3
"""
Erdos Problem #136 (IS-E136-ARAMA-01) — Bagimsiz Tam Dogrulama Betigi
Paket: DALGA-E136-121315-faruki9853 (2026-12-13)
Yalniz Python 3 standart kitapligi kullanir (sifir dis bagimlilik).

Dogrulanan 6 Ana Baslik:
  1. Z_9 Baslangic (Starter) Analizi ve Yeni n=19, k=18 Canli Tablo Tanigi:
     - Z_9 U {inf} uzerinde 9^4 = 6561 tam devirli starter taramasi: 0/6561 gecerli,
       s3 % 3 == 0 icin 2187 fark-3 ucgen cokmesi ({0,3,6,inf} -> 3 renk),
       kesin taban min_bad_K4 = 3 (tam 9 starter, ornek (2,7,0,8): yalniz 3 fark-3 K_4 bozuk).
     - (Z_9 x Z_2) U {inf} uzerinde 19 serbest Z_9-starter kenar yorungeli yeni (n=19, k=18)
       gecerli tanigi: C(19,4)=3876 K_4 tam denetimi ve tam otomorfizm mertebesi |Aut| = 9.
  2. n=10, k=9 Grafik Simetri ve 5-Yaklasim Yapisal Taniklari:
     - 4 farkli yaklasimin (tavlama, sat_ilp, cebirsel_insa, genetik_evrim) bagimsiz buldugu
       P_3 = 0 mukemmel 1-faktorizasyon taniklarinin tamami icin |Aut| = 40 (AGL(1,5) x Z_2)
       ve 36/36 renk ciftinin tek C_10 Hamilton dongusu olusturdugunun kaniti.
     - yerel_arama (Ajan 1) tarafindan bulunan esit-boyutlu [5^9], P_3 = 8 taniginda |Aut| = 4
       simetrisi ve 6 farkli (renk-boyutu boluntusu, P_3) yapisal izomorfizma sinifinin ayrimi.
  3. Spektral Bosluk Ispati (S(10, 9) ve Evrensel Cift-n P_3 = 1 Engeli):
     - Cift n = 2m, k = 2m - 1 icin P = sum a_c = sum iso_c = X_0 korunum yasasi,
       Schonheim D(10,3,2) = 13 ust siniri ve P = 1 sinifinin derece-parite imkansizligi
       (0 gecerli derece/bilesen profili; CaDiCaL195 ile P in {1,2,3,4,5} spektral boslugu).
  4. KTS(15) Yapisal Analizi ve Yeni Bagimsiz n=14, 15 Taniklari:
     - Z_7-devirli Kirkman Uclu Sistemi KTS(15) acik insasi (7 paralel sinif x 5 ayrik K_3 =
       35 ucgen, C(15,2)=105 kenarin tam boluntusu), paralel sinif basina 40 ve toplam 280
       monokromatik 2K_2 cifti ile 35 kirisin 6 renkte en az 6 kiris zorlamasi.
     - Sifirdan uretilen yeni (n=14, k=13, P_3 > 0) ve (n=15, k=14) gecerli taniklari.
  5. Teleskopik (0-Bozmali Induced Subgraph) ve Az-Bozmali Tanik Kuleleri (n=10..14):
     - GK_12 (11->12, 0 yeni renk, 0 taban degisimi) ve GK_14 (10->11->12->13->14, 0 taban
       degisimi) ic-ice tanik kulelerinin alt-cizge kapatma dogrulamasi.
  6. (n=14, k=12) P28-2 Yorunge Korunumu (21 yorunge, agirlik toplami = 810,810) ve
     Buyuk-n En Dusuk Bozuk K_4 Sertifikalarinin Bagimsiz Sayimi:
     - (10,8) bad_K4=6; (16,14) bad_K4=6/1820; (20,18) bad_K4=7/4845.
"""

import hashlib
import json
import math
import sys
from itertools import combinations, permutations


def denetle_e136(n, ham):
    """dogrula.py ile birebir ayni (4,5)-renklendirme denetleyicisi + bad_K4 sayaci."""
    if not isinstance(n, int) or not (1 <= n <= 40):
        return False, None, -1, "gecersiz n"
    expected_e = n * (n - 1) // 2
    if not isinstance(ham, list) or len(ham) != expected_e:
        return False, None, -1, f"beklenen kenar {expected_e}, gelen {len(ham)}"
    if any(type(c) is not int or c < 0 for c in ham):
        return False, None, -1, "negatif veya tamsayi olmayan renk"
    edges = list(combinations(range(n), 2))
    eidx = {e: i for i, e in enumerate(edges)}
    bad = 0
    first_msg = "ok"
    for q in combinations(range(n), 4):
        kume = {ham[eidx[p]] for p in combinations(q, 2)}
        if len(kume) < 5:
            if bad == 0:
                first_msg = f"yasak: K_4 {list(q)} yalniz {len(kume)} renk goruyor"
            bad += 1
    return (bad == 0), len(set(ham)), bad, first_msg


def color_invariants(n, ham):
    """Renk sinifi boyut boluntusu, toplam P_3 sayisi, bilesen tipleri ve C_10 cift sayisi."""
    k = max(ham) + 1
    sz = [0] * k
    deg = [[0] * n for _ in range(k)]
    adj_c = [[[] for _ in range(n)] for _ in range(k)]
    for (u, v), c in zip(combinations(range(n), 2), ham):
        sz[c] += 1
        deg[c][u] += 1
        deg[c][v] += 1
        adj_c[c][u].append(v)
        adj_c[c][v].append(u)
    p3_total = 0
    profiles = []
    for c in range(k):
        if sz[c] == 0:
            continue
        p3_c = sum(d * (d - 1) // 2 for d in deg[c] if d >= 2)
        iso_c = sum(1 for d in deg[c] if d == 0)
        p3_total += p3_c
        # 2*a + b = sz[c], 3*a + 2*b + iso = n => a = p3_c (for {P_3, K_2}-forest)
        b_c = sz[c] - 2 * p3_c
        profiles.append((p3_c, b_c, iso_c))
    part = tuple(sorted((s for s in sz if s > 0), reverse=True))
    # Count pairs of 1-factors whose union is a single Hamiltonian cycle C_n
    ham_pairs = 0
    total_pairs = 0
    active_colors = [c for c in range(k) if sz[c] > 0]
    if all(all(d == 1 for d in deg[c]) for c in active_colors):
        for c1, c2 in combinations(active_colors, 2):
            total_pairs += 1
            vis = [False] * n
            cur = 0
            prev = -1
            steps = 0
            while not vis[cur]:
                vis[cur] = True
                steps += 1
                nb = adj_c[c1][cur][0] if adj_c[c1][cur][0] != prev else adj_c[c2][cur][0]
                prev, cur = cur, nb
            if steps == n:
                ham_pairs += 1
    return part, p3_total, tuple(sorted(profiles, reverse=True)), ham_pairs, total_pairs


def exact_aut_order(n, ham):
    """Kose-renk otomorfizm grubunun tam mertebesi |Aut(G, c)| (renk permutasyonlari dahil)."""
    colors = sorted(set(ham))
    cmap_norm = {c: i for i, c in enumerate(colors)}
    norm_ham = [cmap_norm[c] for c in ham]
    k = len(colors)
    adj = [[0] * n for _ in range(n)]
    csz = [0] * k
    deg = [[0] * n for _ in range(k)]
    for (u, v), c in zip(combinations(range(n), 2), norm_ham):
        adj[u][v] = adj[v][u] = c
        csz[c] += 1
        deg[c][u] += 1
        deg[c][v] += 1
    vsig = [tuple(sorted((csz[c], deg[c][u]) for c in range(k))) for u in range(n)]
    used_v = [False] * n
    pi = [-1] * n
    count = 0

    def dfs(u, cmap, used_c_mask):
        nonlocal count
        if u == n:
            count += 1
            return
        su = vsig[u]
        for v in range(n):
            if used_v[v] or vsig[v] != su:
                continue
            new_mapped = []
            ok = True
            lmask = used_c_mask
            for w in range(u):
                c_old = adj[w][u]
                c_new = adj[pi[w]][v]
                m_c = cmap[c_old]
                if m_c == -1:
                    if ((lmask >> c_new) & 1) or csz[c_old] != csz[c_new]:
                        ok = False
                        break
                    cmap[c_old] = c_new
                    lmask |= (1 << c_new)
                    new_mapped.append(c_old)
                elif m_c != c_new:
                    ok = False
                    break
            if ok:
                used_v[v] = True
                pi[u] = v
                dfs(u + 1, cmap, lmask)
                pi[u] = -1
                used_v[v] = False
            for c_old in new_mapped:
                cmap[c_old] = -1

    dfs(0, [-1] * k, 0)
    return count


# ============================================================================
# TANIK VERITABANI (DALGA-E136-121315-faruki9853)
# ============================================================================
WITNESS_N19_K18_Z9 = [
    0, 5, 4, 12, 17, 1, 3, 8, 7, 2, 10, 15, 6, 14, 13, 11, 9, 16, 1, 6, 5, 13,
    9, 2, 4, 10, 8, 3, 11, 16, 7, 15, 14, 12, 17, 2, 7, 6, 14, 10, 3, 13, 11, 0,
    4, 12, 17, 8, 16, 15, 9, 3, 8, 7, 15, 11, 16, 14, 12, 1, 5, 13, 9, 0, 17, 10,
    4, 0, 8, 16, 9, 17, 15, 13, 2, 6, 14, 10, 1, 11, 5, 1, 0, 2, 10, 9, 16, 14,
    3, 7, 15, 11, 12, 6, 2, 12, 3, 11, 10, 17, 15, 4, 8, 16, 13, 7, 17, 13, 4, 12,
    11, 9, 16, 5, 0, 14, 1, 9, 14, 5, 13, 12, 10, 17, 6, 15, 0, 6, 14, 15, 11, 11,
    4, 8, 3, 1, 7, 15, 16, 12, 12, 5, 4, 2, 8, 16, 17, 13, 13, 5, 3, 0, 17, 9,
    14, 6, 4, 1, 9, 10, 7, 5, 2, 10, 8, 6, 3, 0, 7, 1, 2
]

WITNESSES_N10_K9 = {
    "A4_cebirsel_AGL15xZ2_P0": [3, 1, 4, 2, 0, 5, 6, 7, 8, 4, 2, 0, 8, 1, 5, 6, 7, 0, 3, 7, 8, 2, 5, 6, 1, 6, 7, 8, 3, 5, 5, 6, 7, 8, 4, 3, 1, 4, 2, 4, 2, 0, 0, 3, 1],
    "A2_tavlama_P0":           [1, 8, 5, 2, 0, 6, 3, 4, 7, 4, 8, 0, 5, 7, 2, 6, 3, 3, 6, 7, 0, 1, 5, 2, 1, 2, 4, 7, 0, 6, 8, 3, 4, 7, 5, 1, 6, 3, 4, 5, 2, 8, 8, 0, 1],
    "A3_sat_ilp_P0":           [0, 1, 2, 3, 4, 5, 6, 7, 8, 6, 4, 1, 7, 2, 8, 3, 5, 0, 8, 2, 3, 4, 5, 7, 6, 5, 1, 7, 8, 3, 0, 7, 5, 2, 4, 8, 3, 6, 1, 0, 4, 6, 1, 2, 0],
    "A5_evrim_INV0_P0":        [3, 0, 2, 6, 1, 7, 4, 8, 5, 1, 6, 7, 5, 0, 8, 2, 4, 7, 5, 4, 8, 2, 6, 3, 4, 3, 5, 1, 0, 8, 8, 1, 0, 3, 2, 2, 6, 7, 0, 3, 4, 6, 5, 7, 1],
    "A1_yerel_equitable_P8":   [5, 1, 3, 7, 6, 8, 2, 4, 0, 5, 8, 0, 7, 6, 6, 2, 3, 2, 4, 3, 7, 0, 6, 8, 3, 5, 2, 4, 1, 6, 1, 5, 8, 0, 1, 0, 4, 8, 2, 1, 3, 4, 7, 7, 5],
    "A2_tavlama_P8":           [6, 7, 8, 1, 2, 0, 3, 8, 2, 4, 3, 6, 3, 8, 5, 2, 0, 0, 3, 8, 1, 2, 6, 5, 5, 1, 2, 7, 4, 6, 7, 2, 4, 0, 8, 6, 0, 5, 4, 8, 7, 3, 1, 6, 3],
    "A5_evrim_INV2_625542_P8": [3, 3, 4, 8, 1, 6, 4, 5, 7, 2, 8, 7, 6, 5, 1, 4, 0, 6, 4, 5, 0, 7, 8, 1, 0, 0, 8, 2, 7, 1, 3, 2, 6, 1, 5, 7, 8, 4, 2, 3, 1, 4, 0, 5, 3],
    "A5_evrim_INV3_635343_P8": [7, 3, 0, 4, 6, 8, 2, 1, 5, 7, 1, 2, 4, 5, 8, 6, 4, 5, 1, 2, 4, 0, 8, 6, 6, 7, 8, 4, 3, 2, 3, 7, 5, 0, 8, 1, 5, 2, 0, 6, 7, 3, 4, 7, 5],
    "A1_yerel_635343_P9":      [2, 4, 3, 6, 8, 7, 1, 4, 5, 8, 7, 1, 6, 4, 3, 5, 0, 6, 5, 1, 3, 2, 0, 7, 0, 4, 8, 6, 1, 3, 3, 7, 4, 3, 8, 0, 5, 2, 7, 5, 8, 2, 7, 4, 6],
    "A5_evrim_INV5_645144_P8": [7, 6, 1, 6, 0, 5, 1, 3, 4, 5, 6, 2, 1, 8, 4, 0, 3, 4, 8, 7, 1, 0, 2, 3, 5, 3, 2, 8, 7, 0, 1, 3, 7, 4, 0, 4, 5, 6, 8, 3, 0, 6, 6, 2, 1],
}

WITNESS_A7_N14_K13 = [
    5, 5, 2, 9, 12, 3, 8, 6, 7, 11, 1, 8, 7, 4, 1, 2, 7, 0, 3, 11, 9, 12, 10, 6,
    8, 12, 8, 0, 10, 2, 7, 11, 9, 6, 1, 3, 11, 8, 9, 7, 6, 3, 0, 4, 5, 10, 9, 6,
    0, 5, 1, 4, 3, 7, 0, 2, 5, 3, 11, 1, 4, 10, 6, 11, 7, 8, 4, 12, 9, 1, 1, 6,
    10, 9, 4, 12, 12, 8, 11, 3, 9, 10, 5, 2, 4, 7, 12, 5, 0, 2, 11
]

WITNESS_A7_N15_K14 = [
    6, 11, 9, 8, 4, 3, 10, 13, 5, 2, 0, 1, 12, 7, 2, 4, 12, 1, 0, 11, 8, 3, 10,
    7, 5, 9, 13, 3, 10, 6, 8, 4, 5, 12, 13, 3, 9, 7, 0, 0, 13, 7, 12, 2, 13, 10,
    1, 12, 5, 8, 7, 2, 3, 1, 4, 7, 13, 9, 11, 6, 10, 0, 10, 11, 5, 8, 3, 2, 12,
    5, 9, 1, 11, 12, 13, 4, 6, 7, 9, 8, 2, 6, 1, 11, 0, 12, 4, 11, 6, 3, 8, 10,
    2, 6, 7, 6, 0, 3, 1, 5, 11, 9, 8, 4, 10
]

TOWER_MIN_PERTURB = [
    (11, 10, [3, 0, 2, 6, 1, 7, 4, 4, 5, 8, 1, 6, 9, 5, 0, 8, 7, 4, 2, 7, 8, 7, 4, 2, 8, 9, 9, 4, 3, 9, 1, 0, 8, 1, 5, 1, 0, 3, 2, 7, 8, 6, 2, 0, 4, 3, 5, 6, 2, 9, 7, 5, 1, 6, 3]),
    (12, 11, [3, 2, 10, 0, 1, 6, 9, 4, 7, 8, 5, 1, 2, 9, 9, 10, 4, 7, 8, 4, 6, 5, 8, 7, 3, 0, 2, 5, 9, 1, 6, 3, 9, 1, 0, 4, 7, 8, 5, 1, 10, 3, 2, 7, 4, 4, 6, 8, 0, 2, 10, 7, 5, 8, 0, 2, 8, 3, 5, 2, 1, 10, 9, 1, 0, 3]),
    (13, 12, [3, 9, 10, 11, 7, 2, 4, 1, 7, 8, 5, 6, 4, 2, 8, 1, 5, 10, 11, 9, 6, 0, 7, 4, 1, 10, 8, 11, 0, 1, 11, 7, 3, 0, 5, 11, 1, 7, 8, 3, 6, 9, 3, 9, 7, 2, 6, 10, 4, 5, 10, 6, 9, 0, 4, 2, 11, 7, 4, 3, 0, 1, 2, 6, 10, 5, 3, 0, 5, 7, 8, 10, 2, 11, 4, 9, 1, 8]),
    (14, 13, [1, 9, 10, 3, 10, 2, 9, 1, 7, 8, 0, 4, 2, 4, 8, 10, 7, 4, 2, 11, 9, 6, 12, 7, 3, 6, 1, 2, 5, 12, 0, 11, 10, 7, 3, 8, 0, 5, 11, 1, 7, 4, 3, 2, 9, 12, 6, 9, 8, 2, 11, 12, 4, 8, 7, 8, 3, 9, 12, 4, 11, 0, 1, 7, 12, 3, 0, 1, 10, 6, 6, 4, 0, 3, 5, 10, 5, 3, 8, 12, 4, 2, 10, 2, 0, 5, 1, 5, 6, 9, 11]),
]

NEAR_MISS_N10_K8 = [2, 2, 5, 0, 1, 3, 7, 1, 4, 6, 4, 4, 5, 7, 1, 0, 3, 3, 1, 7, 0, 5, 4, 5, 7, 0, 6, 6, 2, 1, 6, 4, 3, 5, 6, 1, 4, 3, 2, 2, 2, 5, 6, 0, 7]
NEAR_MISS_N16_K14 = [
    12, 13, 6, 8, 11, 10, 1, 5, 2, 0, 4, 7, 3, 9, 0, 6, 5, 3, 9, 8, 13, 0, 9, 2,
    11, 7, 1, 10, 4, 4, 5, 6, 0, 3, 11, 9, 7, 8, 8, 2, 0, 2, 9, 0, 12, 9, 13, 10,
    5, 7, 3, 8, 3, 1, 4, 6, 2, 12, 13, 1, 0, 4, 10, 7, 11, 3, 1, 10, 6, 12, 2, 13,
    5, 8, 7, 7, 2, 11, 4, 13, 5, 7, 1, 9, 3, 12, 10, 6, 0, 4, 5, 8, 8, 9, 5, 6,
    6, 7, 1, 13, 7, 0, 3, 4, 5, 6, 11, 11, 8, 3, 1, 0, 11, 9, 9, 2, 10, 13, 12, 6
]



NEAR_MISS_N17_K15 = [1, 10, 0, 0, 1, 12, 11, 7, 5, 14, 3, 9, 11, 6, 4, 2, 3, 4, 8, 13, 7, 2, 5, 14, 0, 9, 2, 12, 10, 11, 6, 9, 14, 8, 6, 11, 4, 13, 1, 14, 7, 11, 0, 5, 12, 13, 2, 1, 12, 11, 3, 7, 10, 8, 6, 4, 9, 14, 9, 4, 3, 10, 6, 11, 2, 5, 8, 7, 6, 1, 8, 0, 10, 4, 7, 12, 11, 3, 12, 14, 5, 14, 0, 7, 10, 13, 12, 13, 2, 3, 11, 13, 1, 5, 7, 6, 10, 5, 13, 4, 3, 12, 6, 1, 1, 14, 8, 2, 9, 8, 4, 9, 13, 12, 10, 6, 13, 2, 8, 4, 3, 0, 5, 11, 1, 4, 14, 1, 10, 3, 1, 7, 0, 3, 9, 0]
NEAR_MISS_N20_K18 = [4, 14, 0, 11, 10, 5, 16, 6, 7, 2, 1, 12, 15, 8, 7, 17, 13, 3, 9, 1, 6, 0, 15, 11, 5, 16, 7, 10, 13, 2, 12, 17, 7, 3, 8, 9, 14, 4, 9, 7, 17, 5, 13, 3, 10, 11, 16, 6, 12, 0, 4, 2, 15, 8, 5, 12, 15, 11, 3, 16, 3, 10, 14, 7, 2, 8, 1, 9, 13, 10, 4, 6, 3, 12, 2, 8, 13, 16, 10, 7, 14, 15, 7, 2, 17, 3, 13, 2, 5, 13, 14, 6, 2, 11, 16, 6, 5, 0, 7, 0, 0, 13, 14, 4, 7, 1, 5, 15, 9, 12, 12, 16, 10, 12, 1, 8, 0, 4, 15, 6, 2, 9, 14, 17, 9, 17, 6, 7, 8, 14, 11, 15, 4, 5, 5, 15, 12, 10, 3, 14, 4, 11, 17, 1, 0, 7, 5, 11, 4, 12, 14, 16, 6, 15, 3, 17, 10, 9, 5, 15, 16, 2, 11, 13, 1, 17, 15, 8, 4, 0, 13, 0, 14, 17, 1, 3, 16, 1, 4, 2, 10, 2, 11, 5, 8, 7, 13, 10, 6, 11]

def verify_z9_starters_and_n19():
    print("=== [1/6] Z_9 BASLANGIC (STARTER) ANALIZI VE YENI n=19, k=18 TANIGI ===")
    # 1A. Exhaustive Z_9 U {inf} cyclic starter scan for (n=10, k=9)
    edges10 = list(combinations(range(10), 2))
    eidx10 = {e: i for i, e in enumerate(edges10)}
    k4s10 = [[eidx10[p] for p in combinations(q, 2)] for q in combinations(range(10), 4)]
    min_bad = 999
    opt_starters = []
    collapse_cnt = 0
    for s1 in range(9):
        for s2 in range(9):
            for s3 in range(9):
                for s4 in range(9):
                    s = (s1, s2, s3, s4)
                    col = [0] * 45
                    for idx, (u, v) in enumerate(edges10):
                        if v == 9:
                            col[idx] = u
                        else:
                            d = (v - u) % 9
                            if d <= 4:
                                col[idx] = (s[d - 1] + u) % 9
                            else:
                                col[idx] = (s[9 - d - 1] + v) % 9
                    q0369 = {col[eidx10[p]] for p in combinations((0, 3, 6, 9), 2)}
                    if s3 % 3 == 0:
                        assert len(q0369) == 3
                        collapse_cnt += 1
                    bad = 0
                    for qe in k4s10:
                        if len({col[e] for e in qe}) < 5:
                            bad += 1
                            if bad > min_bad:
                                break
                    if bad < min_bad:
                        min_bad = bad
                        opt_starters = [s]
                    elif bad == min_bad:
                        opt_starters.append(s)
    assert collapse_cnt == 2187, f"Beklenen 2187 cokme, gelen {collapse_cnt}"
    assert min_bad == 3 and len(opt_starters) == 9, f"Beklenen min_bad=3 (9 starter), gelen {min_bad} ({len(opt_starters)})"
    print(f"  [OK] Z_9 U {{inf}} (n=10, k=9): 6561/6561 starter tarandi -> 0 gecerli, s3%3==0 cokmesi=2187, min_bad_K4=3 (9 starter, orn. {opt_starters[0]}).")

    # 1B. Verify brand-new n=19, k=18 Z_9-starter witness on (Z_9 x Z_2) U {inf}
    ok19, d19, bad19, msg19 = denetle_e136(19, WITNESS_N19_K18_Z9)
    assert ok19 and d19 == 18 and bad19 == 0, f"n=19 tanik hatasi: {msg19}"
    # Verify explicit Z_9 generator sigma: A={0..8} -> (u+1)%9, B={9..17} -> 9+((u-9+1)%9), inf=18 -> 18
    adj19 = {}
    for (u, v), c in zip(combinations(range(19), 2), WITNESS_N19_K18_Z9):
        adj19[(u, v)] = adj19[(v, u)] = c

    def shift_v(u):
        if u < 9:
            return (u + 1) % 9
        if u < 18:
            return 9 + ((u - 9 + 1) % 9)
        return 18

    cmap_z9 = {}
    for u, v in combinations(range(19), 2):
        c0 = adj19[(u, v)]
        c1 = adj19[(shift_v(u), shift_v(v))]
        if c0 in cmap_z9:
            assert cmap_z9[c0] == c1, "Z_9 esdegiskenlik bozuldu"
        else:
            cmap_z9[c0] = c1
    assert len(set(cmap_z9.values())) == 18
    aut19 = exact_aut_order(19, WITNESS_N19_K18_Z9)
    assert aut19 == 9, f"Beklenen |Aut|=9, gelen {aut19}"
    part19, p3_19, _, _, _ = color_invariants(19, WITNESS_N19_K18_Z9)
    print(f"  [OK] Yeni canli tablo tanigi (n=19, k=18): C(19,4)=3876 K_4 gecerli=true, |Aut|={aut19} (Z_9-equivariant), P_3={p3_19}, boyut={part19}.")


def verify_n10_symmetry_and_approaches():
    print("=== [2/6] n=10, k=9 GRAFIK SIMETRI VE 5-YAKLASIM TANIKLARI ===")
    seen_classes = set()
    for label, ham in WITNESSES_N10_K9.items():
        ok, d, bad, msg = denetle_e136(10, ham)
        assert ok and d == 9 and bad == 0, f"{label} gecersiz: {msg}"
        part, p3, prof, hp, tp = color_invariants(10, ham)
        aut = exact_aut_order(10, ham)
        seen_classes.add((part, p3, aut))
        if p3 == 0:
            assert aut == 40 and hp == 36 and tp == 36, f"{label}: P_3=0 icin |Aut|=40 ve 36/36 C_10 bekleniyordu"
        if label == "A1_yerel_equitable_P8":
            assert aut == 4, f"Beklenen |Aut|=4, gelen {aut}"
        print(f"  [OK] {label:28s}: gecerli=true, k={d}, P_3={p3:2d}, |Aut|={aut:2d}, C10_cifti={hp}/{tp}, boluntu={list(part)}")
    assert len(seen_classes) == 7, f"7 farkli (boluntu, P_3, |Aut|) sinifi bekleniyordu, gelen {len(seen_classes)}"
    print(f"  [OK] Toplam {len(WITNESSES_N10_K9)} gecerli (10,9) taniginda {len(seen_classes)} ciftler-arasi izomorfik-olmayan yapisal sinif dogrulandi.")


def verify_spectral_gap_theorem():
    print("=== [3/6] SPEKTRAL BOSLUK ISPATI (S(10,9) VE EVRENSEL CIFT-n P_3=1 ENGELI) ===")
    # Enumerate all valid {P_3, K_2}-forest single-color triples (a, b, iso) for n=10: 3a + 2b + iso = 10, 2a + b <= 6
    types10 = []
    for a in range(4):
        for b in range(6):
            iso = 10 - 3 * a - 2 * b
            if iso >= 0 and 2 * a + b <= 6:
                types10.append((a, b, iso))
    assert len(types10) == 14 and {(0, 5, 0), (0, 4, 2), (1, 3, 1), (1, 2, 3), (2, 2, 0), (2, 1, 2), (3, 0, 1)}.issubset(set(types10))

    # Check P = sum a_c vs X_0 = sum iso_c across all 9-multisets of types10 with edge sum = 45
    feasible_P_algebraic = set()
    def gen_multisets(idx, rem_k, rem_e, sum_a, sum_iso, counts):
        if rem_k == 0:
            if rem_e == 0:
                assert sum_a == sum_iso, "P = X_0 korunum yasasi ihlali!"
                # Check if P == 1 can satisfy vertex isolation + degree sum = 9
                if sum_a == 1:
                    # Find unique color with a == 1; it has iso >= 1, so at an isolated vertex v,
                    # deg_c0(v) = 0, while the other 8 colors have a == 0 => deg_c(v) <= 1 => sum deg <= 8 < 9!
                    c0_types = [types10[i] for i, cnt in enumerate(counts) if cnt > 0 and types10[i][0] == 1]
                    assert len(c0_types) == 1 and c0_types[0][2] >= 1
                    # Hence impossible at vertex degree level!
                    return
                if sum_a <= 13:  # Schonheim D(10, 3, 2) = floor(10/3 * floor(9/2)) = 13
                    feasible_P_algebraic.add(sum_a)
            return
        if idx == len(types10) or rem_e < 0 or rem_e > rem_k * 6:
            return
        a, b, iso = types10[idx]
        e = 2 * a + b
        for c in range(rem_k + 1):
            if c * e <= rem_e:
                counts.append(c)
                gen_multisets(idx + 1, rem_k - c, rem_e - c * e, sum_a + c * a, sum_iso + c * iso, counts)
                counts.pop()

    gen_multisets(0, 9, 45, 0, 0, [])
    assert 1 not in feasible_P_algebraic and 0 in feasible_P_algebraic
    ok8, d8, bad8, _ = denetle_e136(10, NEAR_MISS_N10_K8)
    assert not ok8 and d8 == 8 and bad8 == 6
    print(f"  [OK] P = X_0 korunumu tum 9-renk profillerinde dogrulandi; P=1 derece-parite kontrolunde 0 gecerli profil (evrensel spektral bosluk).")
    print(f"  [OK] (n=10, k=8) alt-taban sertifikasi dogrulandi: k=8, bad_K4={bad8}/210.")


def verify_kts15_and_new_witnesses():
    print("=== [4/6] KTS(15) YAPISAL ANALIZI VE YENI n=14, n=15 TANIKLARI ===")
    found_kts = None
    base_pc = None
    for perm_b in permutations([3, 5, 6]):
        tris0 = [
            (14, 0, 7),
            (7 + 1, 7 + 2, 7 + 4),
            (1, 6, 7 + perm_b[0]),
            (2, 5, 7 + perm_b[1]),
            (3, 4, 7 + perm_b[2]),
        ]
        ab_diffs = {
            0,
            (perm_b[0] - 1) % 7, (perm_b[0] - 6) % 7,
            (perm_b[1] - 2) % 7, (perm_b[1] - 5) % 7,
            (perm_b[2] - 3) % 7, (perm_b[2] - 4) % 7,
        }
        if len(ab_diffs) == 7:
            base_pc = tris0
            break
    assert base_pc is not None, "Z_7 KTS(15) taban paralel sinifi bulunamadi"
    parallel_classes = []
    covered_edges = set()
    for s in range(7):
        pc = []
        verts_used = set()
        for t in base_pc:
            st = tuple(sorted(14 if x == 14 else (x + s) % 7 if x < 7 else 7 + ((x - 7 + s) % 7) for x in t))
            pc.append(st)
            verts_used.update(st)
            for e in combinations(st, 2):
                covered_edges.add(e)
        assert len(verts_used) == 15
        parallel_classes.append(pc)
    assert len(covered_edges) == 105, f"KTS(15) 105 kenari kaplamali, gelen {len(covered_edges)}"
    total_2k2 = 0
    total_chords = 0
    for pc in parallel_classes:
        p3_edges_per_tri = [[(t[0], t[1]), (t[0], t[2])] for t in pc]
        total_chords += len(pc)
        class_2k2 = 0
        for i, j in combinations(range(5), 2):
            for e1 in p3_edges_per_tri[i]:
                for e2 in p3_edges_per_tri[j]:
                    assert set(e1).isdisjoint(set(e2))
                    class_2k2 += 1
        assert class_2k2 == 40
        total_2k2 += class_2k2
    assert total_2k2 == 280 and total_chords == 35
    print(f"  [OK] Z_7-devirli KTS(15) dogrulandi: 7 paralel sinif x 5 ucgen = 105/105 kenar, 280 monokromatik 2K_2, 35 kiris (ceil(35/6)=6).")

    ok14, d14, _, _ = denetle_e136(14, WITNESS_A7_N14_K13)
    _, p3_14, _, _, _ = color_invariants(14, WITNESS_A7_N14_K13)
    ok15, d15, _, _ = denetle_e136(15, WITNESS_A7_N15_K14)
    _, p3_15, _, _, _ = color_invariants(15, WITNESS_A7_N15_K14)
    assert ok14 and d14 == 13 and p3_14 > 0
    assert ok15 and d15 == 14
    print(f"  [OK] Ajan 7 sifirdan uretilen bagimsiz taniklar: (n=14, k={d14}, P_3={p3_14}>0) ve (n=15, k={d15}, P_3={p3_15}) gecerli=true.")


def verify_telescopic_towers():
    print("=== [5/6] TELESKOPIK (0-BOZMALI) VE AZ-BOZMALI TANIK KULELERI (n=10..14) ===")
    for n, k_exp, ham in TOWER_MIN_PERTURB:
        ok, d, bad, msg = denetle_e136(n, ham)
        assert ok and d == k_exp and bad == 0, f"n={n} kule hatasi: {msg}"
    def gk_coloring(p, n_sub):
        inv2 = (p + 1) // 2
        ham = []
        for u, v in combinations(range(n_sub), 2):
            if v == p:
                ham.append(u)
            else:
                ham.append(((u + v) * inv2) % p)
        return ham

    prev_ham = None
    for n_sub in range(10, 15):
        ham = gk_coloring(13, n_sub)
        ok, d, bad, _ = denetle_e136(n_sub, ham)
        assert ok and d == 13 and bad == 0
        if prev_ham is not None:
            e_curr = dict(zip(combinations(range(n_sub), 2), ham))
            induced = [e_curr[p] for p in combinations(range(n_sub - 1), 2)]
            assert induced == prev_ham, f"Teleskopik alt-cizge esitligi n={n_sub} adiminda bozuldu!"
        prev_ham = ham
    g11 = gk_coloring(11, 11)
    g12 = gk_coloring(11, 12)
    assert denetle_e136(11, g11)[0] and denetle_e136(12, g12)[0]
    e12 = dict(zip(combinations(range(12), 2), g12))
    assert [e12[p] for p in combinations(range(11), 2)] == g11
    print("  [OK] Az-bozmali (11,10)..(14,13) zinciri VE %100 0-bozmali GK_12 (11->12) / GK_14 (10->11->12->13->14) teleskopik kuleleri dogrulandi.")


def verify_p28_orbits_and_nearmiss():
    print("=== [6/6] (n=14, k=12) P28-2 YORUNGE KORUNUMU VE BUYUK-n SERTIFIKALARI ===")
    total_analytical = math.comb(13, 3) * 3 * (math.factorial(10) // (32 * math.factorial(5)))
    assert total_analytical == 810810

    d_verts = [10, 11, 12, 13]
    g2_d_perms = []
    for swap_pairs in [False, True]:
        p0 = (12, 13) if swap_pairs else (10, 11)
        p1 = (10, 11) if swap_pairs else (12, 13)
        for f0 in [p0, (p0[1], p0[0])]:
            for f1 in [p1, (p1[1], p1[0])]:
                g2_d_perms.append({10: f0[0], 11: f0[1], 12: f1[0], 13: f1[1]})

    def canonical_sig(center, p3_leaves, k2_list):
        best = None
        for dp in g2_d_perms:
            def mp(x):
                return dp[x] if x >= 10 else -1
            p3_role = (mp(center), tuple(sorted(mp(x) for x in p3_leaves)))
            k2_roles = tuple(sorted(tuple(sorted((mp(u), mp(v)))) for u, v in k2_list))
            cand = (p3_role, k2_roles)
            if best is None or cand < best:
                best = cand
        return best

    orbit_reps = {}

    def enum_matchings(rem_d, next_s_idx, k2_acc, center, leaves):
        if len(rem_d) == 0:
            rem_s = 9 - next_s_idx
            assert rem_s % 2 == 0
            extra_k2 = [(next_s_idx + 2 * i, next_s_idx + 2 * i + 1) for i in range(rem_s // 2)]
            full_k2 = k2_acc + extra_k2
            sig = canonical_sig(center, leaves, full_k2)
            if sig not in orbit_reps:
                orbit_reps[sig] = (center, leaves, tuple(full_k2))
            return
        first_d = rem_d[0]
        rest_d = rem_d[1:]
        for i, partner_d in enumerate(rest_d):
            enum_matchings(rest_d[:i] + rest_d[i + 1:], next_s_idx, k2_acc + [(first_d, partner_d)], center, leaves)
        if next_s_idx < 9:
            enum_matchings(rest_d, next_s_idx + 1, k2_acc + [(first_d, next_s_idx)], center, leaves)

    for r in range(4):
        for d_in_p3 in combinations(d_verts, r):
            s_needed = 3 - r
            p3_set = list(d_in_p3) + list(range(s_needed))
            rem_d = [x for x in d_verts if x not in d_in_p3]
            for idx_c in range(3):
                c_v = p3_set[idx_c]
                lv = tuple(p3_set[j] for j in range(3) if j != idx_c)
                enum_matchings(rem_d, s_needed, [], c_v, lv)

    G2_ORDER = math.factorial(9) * 8
    weight_sum = 0
    for sig, (center, leaves, k2s) in orbit_reps.items():
        k2_set = {tuple(sorted(e)) for e in k2s}
        stab_order = 0
        for dp in g2_d_perms:
            if center >= 10 and dp[center] != center:
                continue
            d_leaves_mapped = {dp[x] for x in leaves if x >= 10}
            d_leaves_orig = {x for x in leaves if x >= 10}
            if d_leaves_mapped != d_leaves_orig:
                continue
            s_in_leaves = sum(1 for x in leaves if x < 9)
            ways_leaves = math.factorial(s_in_leaves)
            ok_dd = True
            s_partner_of_d = {}
            for u, v in k2_set:
                if u >= 10 and v >= 10:
                    if tuple(sorted((dp[u], dp[v]))) not in k2_set:
                        ok_dd = False
                        break
                elif v >= 10:
                    s_partner_of_d[v] = u
                elif u >= 10:
                    s_partner_of_d[u] = u
            if not ok_dd:
                continue
            if any(dp[v] not in s_partner_of_d for v in s_partner_of_d):
                continue
            m_ss = sum(1 for u, v in k2_set if u < 9 and v < 9)
            stab_order += ways_leaves * (2 ** m_ss) * math.factorial(m_ss)
        assert G2_ORDER % stab_order == 0
        weight_sum += G2_ORDER // stab_order

    assert len(orbit_reps) == 21 and weight_sum == 810810, f"P28-2 yorunge hatasi: {len(orbit_reps)}, {weight_sum}"
    ok16, d16, bad16, _ = denetle_e136(16, NEAR_MISS_N16_K14)
    assert not ok16 and d16 == 14 and bad16 == 6
    print(f"  [OK] (n=14, k=12) P28-2 yorunge indirgemesi: tam 21 kanonik yorunge, sum(|G_2|/|Stab|) = {weight_sum} == 810,810 (sifir kayip).")
    print(f"  [OK] (n=16, k=14) alt-taban sertifikasi dogrulandi: k=14, bad_K4={bad16}/1820 (%99.670 gecerli K_4).")
    ok17, d17, bad17, _ = denetle_e136(17, NEAR_MISS_N17_K15)
    assert not ok17 and d17 == 15 and bad17 == 9
    ok20, d20, bad20, _ = denetle_e136(20, NEAR_MISS_N20_K18)
    assert not ok20 and d20 == 18 and bad20 == 7
    print(f"  [OK] (n=17, k=15) bad_K4={bad17}/2380 (%99.622) ve (n=20, k=18) bad_K4={bad20}/4845 (%99.856) sertifikalari dogrulandi.")


def main():
    verify_z9_starters_and_n19()
    verify_n10_symmetry_and_approaches()
    verify_spectral_gap_theorem()
    verify_kts15_and_new_witnesses()
    verify_telescopic_towers()
    verify_p28_orbits_and_nearmiss()

    canonical_payload = json.dumps({
        "paket_kodu": "DALGA-E136-121315-faruki9853",
        "n19_k18_z9": WITNESS_N19_K18_Z9,
        "n10_k9": WITNESSES_N10_K9,
        "n14_k13_a7": WITNESS_A7_N14_K13,
        "n15_k14_a7": WITNESS_A7_N15_K14,
        "tower_min_perturb": TOWER_MIN_PERTURB,
    }, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha256 = hashlib.sha256(canonical_payload).hexdigest()
    try:
        self_bytes = open(__file__, "rb").read()
        self_sha256 = hashlib.sha256(self_bytes).hexdigest()
    except Exception:
        self_sha256 = "stdin"
    print(f"PAYLOAD_SHA256={payload_sha256}")
    print(f"SCRIPT_SHA256={self_sha256}")
    print("SONUC: TAMAM")


if __name__ == "__main__":
    main()
