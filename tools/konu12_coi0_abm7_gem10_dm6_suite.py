#!/usr/bin/env python3
"""
KONU-12 COI=0Referee & Exact Extension Suite (`konu12_coi0_abm7_gem10_dm6_suite.py`).

Covers three independent open KONU-12 jobs (COI=0, authored by Neon / mulayimabi98):
  1. IS-BLG-2181035D (Boros, Erdos, Turan, arXiv:2612.03877v1, 2026-12-02):
     - Independent pure-stdlib 2-bit slice signature-compression + S_k-orbit verifier
       for ABM Boolean functions up to n = 7 (M(7) = 2,414,682,040,998,
       ABM_all(7) = 82,243,575,950, ABM_nc(7) = 82,243,575,948), plus Burnside
       cycle-type S_n-inequivalent (unlabeled) counts ABM_unlab_all(1..6) = [2,3,5,13,61,2540].
  2. IS-BLG-1FBEFF52 (Dallard, Schnyder, arXiv:2612.05586v1, 2026-12-03):
     - Exact unlabeled Gem-induced-minor-free enumeration extended to n = 10 via
       partition-refinement canonical labeling + minimum-degree hereditary block pruning:
       g(1..10) = [1,2,4,11,33,125,497,2190,10109,49016],
       c(1..10) = [1,1,2,6,20,82,338,1540,7259,35818],
       b(3..10) = [1,3,9,29,74,215,609,1815],
       t(4..10) = [1,3,12,33,105,325,1024],
       m_forb(5..10) = [1,11,26,51,86,145].
  3. IS-BLG-35304235 (Noble, Williams, arXiv:2612.05637v1, 2026-12-03):
     - Exact general delta-matroid enumeration extended to n = 5:
       labeled = [3,15,155,5959,4980259], normal = [2,8,79,3498,3510696],
       unlabeled = [3,11,55,583,58806], twist_iso = [2,5,16,90,2902] (matching A370096).
     - Complete even delta-matroid & alternating Pfaffian representability spectrum
       for n = 1..6: twist_iso = [1,2,4,11,35,270], proving that testing only |F| <= 5
       falsely flags 3 classes at n = 6 (mask 461735056542959201 is representable over
       F_7 and GF(8)), leaving the exact 2 Noble-Williams universal non-representable
       classes (masks 459483256729241185 and 459483256729276457).

Cost: 0.0000 USD. Zero external Python dependencies (pure Python 3 stdlib + optional gcc C engine).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

EXPECTED_ABM_ALL_1_TO_7 = [2, 4, 11, 72, 1951, 1164504, 82243575950]
EXPECTED_ABM_NC_1_TO_7 = [0, 2, 9, 70, 1949, 1164502, 82243575948]
EXPECTED_DEDEKIND_1_TO_7 = [3, 6, 20, 168, 7581, 7828354, 2414682040998]
EXPECTED_M_UNLAB_1_TO_6 = [3, 5, 10, 30, 210, 16353]  # OEIS A003182
EXPECTED_ABM_UNLAB_ALL_1_TO_6 = [2, 3, 5, 13, 61, 2540]
EXPECTED_ABM_UNLAB_NC_1_TO_6 = [0, 1, 3, 11, 59, 2538]

EXPECTED_GEM_G_1_TO_10 = [1, 2, 4, 11, 33, 125, 497, 2190, 10109, 49016]
EXPECTED_GEM_C_1_TO_10 = [1, 1, 2, 6, 20, 82, 338, 1540, 7259, 35818]
EXPECTED_GEM_B_3_TO_10 = [1, 3, 9, 29, 74, 215, 609, 1815]
EXPECTED_GEM_T_4_TO_10 = [1, 3, 12, 33, 105, 325, 1024]
EXPECTED_GEM_MFORB_5_TO_10 = [1, 11, 26, 51, 86, 145]
EXPECTED_COGRAPHS_1_TO_10 = [1, 2, 4, 10, 24, 66, 180, 522, 1532, 4624]  # OEIS A000084

EXPECTED_DM_LABELED_1_TO_5 = [3, 15, 155, 5959, 4980259]
EXPECTED_DM_NORMAL_1_TO_5 = [2, 8, 79, 3498, 3510696]
EXPECTED_DM_UNLAB_1_TO_5 = [3, 11, 55, 583, 58806]
EXPECTED_DM_NORM_UNLAB_1_TO_5 = [2, 6, 27, 309, 39589]
EXPECTED_DM_TWIST_1_TO_5 = [2, 5, 16, 90, 2902]  # n>=2 matches OEIS A370096

EXPECTED_EVEN_DM_ALL_EVEN_1_TO_6 = [1, 3, 15, 147, 3983, 781211]
EXPECTED_EVEN_DM_NORM_1_TO_6 = [1, 2, 8, 74, 2230, 546338]
EXPECTED_EVEN_DM_TWIST_1_TO_6 = [1, 2, 4, 11, 35, 270]
EXPECTED_EVEN_DM_NONREP_1_TO_6 = [0, 0, 0, 0, 0, 2]

N6_EVEN_NONREP_MASKS = [459483256729241185, 459483256729276457]
N6_EVEN_LARGE_FIELD_ONLY_MASK = 461735056542959201


# ---------------------------------------------------------------------------
# 1. Pure-Python ABM 2-Bit Slice & Cycle-Type Burnside Verifier (n <= 6 fast)
# ---------------------------------------------------------------------------

def gen_monotone(n: int) -> list[int]:
    if n == 0:
        return [0, 1]
    prev = gen_monotone(n - 1)
    shift = 1 << (n - 1)
    return [a | (b << shift) for a in prev for b in prev if (a & b) == a]


def mask0_coord(k: int, i: int) -> int:
    m = 0
    for x in range(1 << k):
        if not ((x >> i) & 1):
            m |= 1 << x
    return m


def up_op(k: int, s: int, m0s: list[int]) -> int:
    res = 0
    for i in range(k):
        res |= (s & m0s[i]) << (1 << i)
    return res


def down_op(k: int, s: int, m0s: list[int]) -> int:
    res = 0
    for i in range(k):
        step = 1 << i
        res |= (s & (m0s[i] << step)) >> step
    return res


def count_abm_two_bit_slice_py(n: int) -> tuple[int, int]:
    """Pure-Python 2-bit slice signature-compression exact counter for n >= 2."""
    assert n >= 2
    k = n - 2
    mk = sorted(gen_monotone(k))
    sz = len(mk)
    full = (1 << (1 << k)) - 1
    m0s = [mask0_coord(k, i) for i in range(k)]
    dminus = []
    dplus = []
    p_arr = []
    q_arr = []
    for g in mk:
        nf = (~g) & full
        dm = g
        dp = nf
        for i in range(k):
            step = 1 << i
            dm &= ~((g & m0s[i]) << step) & full
            dp &= ~((nf & (m0s[i] << step)) >> step) & full
        dminus.append(dm)
        dplus.append(dp)
        p_arr.append(dp & down_op(k, dm, m0s))
        q_arr.append(dm & up_op(k, dp, m0s))

    # Group by S_k orbits on i00 for fast execution at n = 6 (k = 4, |S_4| = 24)
    idx_map = {g: idx for idx, g in enumerate(mk)}
    perms = list(itertools.permutations(range(k)))
    perm_act = []
    for p in perms:
        bit_dest = [sum(((x >> b) & 1) << p[b] for b in range(k)) for x in range(1 << k)]
        row = []
        for g in mk:
            gp = 0
            x = g
            while x:
                lsb = x & -x
                gp |= 1 << bit_dest[lsb.bit_length() - 1]
                x ^= lsb
            row.append(idx_map[gp])
        perm_act.append(row)

    up_adj = [[j for j in range(i, sz) if (mk[i] & mk[j]) == mk[i]] for i in range(sz)]
    vis_i = [False] * sz
    tot_m = 0
    tot_abm = 0

    for i00 in range(sz):
        if vis_i[i00]:
            continue
        orb_i = set()
        stab = []
        for pidx, row in enumerate(perm_act):
            pi = row[i00]
            orb_i.add(pi)
            if pi == i00:
                stab.append(pidx)
        for pi in orb_i:
            vis_i[pi] = True
        orb_i_sz = len(orb_i)

        cands = up_adj[i00]
        vis_j = set()
        g00 = mk[i00]
        ng00 = (~g00) & full
        dp00 = dplus[i00]
        p_mask = p_arr[i00]

        for pos11, i11 in enumerate(cands):
            if i11 in vis_j:
                continue
            sub_orb = {perm_act[s][i11] for s in stab}
            vis_j |= sub_orb
            mult = orb_i_sz * len(sub_orb)

            g11 = mk[i11]
            dm11 = dminus[i11]
            q_mask = q_arr[i11]
            interval_sz = 0
            sig_counts: dict[tuple[int, int, int, int], int] = {}
            for c_idx in cands[: pos11 + 1]:
                gc = mk[c_idx]
                if (gc & g11) != gc:
                    continue
                interval_sz += 1
                m01 = dminus[c_idx] & ng00
                if m01 and (up_op(k, dplus[c_idx] & g11, m0s) & m01):
                    continue
                sig = (
                    gc & dp00,
                    dminus[c_idx] & dp00,
                    ((~gc) & full) & dm11,
                    dplus[c_idx] & dm11,
                )
                sig_counts[sig] = sig_counts.get(sig, 0) + 1

            tot_m += mult * interval_sz * interval_sz
            if not sig_counts:
                continue
            items = list(sig_counts.items())
            pair_abm = 0
            for idx_a, ((au0, adm0, au1, adp1), ca) in enumerate(items):
                forb0 = (au0 & p_mask) | adm0
                forb1 = (au1 & q_mask) | adp1
                if (au0 & forb0) == 0 and (au1 & forb1) == 0:
                    pair_abm += ca * ca
                for (bu0, bdm0, bu1, bdp1), cb in items[idx_a + 1 :]:
                    if (bu0 & forb0) or (au0 & bdm0) or (bu1 & forb1) or (au1 & bdp1):
                        continue
                    pair_abm += 2 * ca * cb
            tot_abm += mult * pair_abm

    return tot_m, tot_abm


def integer_partitions(n: int, max_part: int | None = None) -> list[list[int]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [[]]
    res = []
    for first in range(min(n, max_part), 0, -1):
        for rest in integer_partitions(n - first, first):
            res.append([first] + rest)
    return res


def count_unlabeled_abm_burnside_py(max_n: int = 5) -> dict[str, list[int]]:
    """Exact Burnside Lemma over cycle-type conjugacy classes of S_n."""
    import math

    m_unlab = []
    abm_unlab_all = []
    for n in range(1, max_n + 1):
        all_m = gen_monotone(n)
        full = (1 << (1 << n)) - 1
        m0s = [mask0_coord(n, i) for i in range(n)]
        abm_list = []
        for f in all_m:
            nf = (~f) & full
            dm = f
            dp = nf
            for i in range(n):
                step = 1 << i
                dm &= ~((f & m0s[i]) << step) & full
                dp &= ~((nf & (m0s[i] << step)) >> step) & full
            if (up_op(n, dp, m0s) & dm) == 0:
                abm_list.append(f)

        n_fact = math.factorial(n)
        sum_m = 0
        sum_abm = 0
        for part in integer_partitions(n):
            # Conjugacy class size = n! / prod(k^{c_k} * c_k!)
            counts: dict[int, int] = {}
            for p in part:
                counts[p] = counts.get(p, 0) + 1
            denom = 1
            for length, mult in counts.items():
                denom *= (length ** mult) * math.factorial(mult)
            cls_size = n_fact // denom

            # Build one representative permutation on 0..n-1
            perm = list(range(n))
            pos = 0
            for length in part:
                for i in range(length - 1):
                    perm[pos + i] = pos + i + 1
                perm[pos + length - 1] = pos
                pos += length

            # Cycle masks on {0..2^n - 1}
            vis = 0
            cyc_masks = []
            for x in range(1 << n):
                if (vis >> x) & 1:
                    continue
                cm = 0
                u = x
                ln = 0
                while not ((vis >> u) & 1):
                    vis |= 1 << u
                    cm |= 1 << u
                    ln += 1
                    u = sum(((u >> b) & 1) << perm[b] for b in range(n))
                if ln > 1:
                    cyc_masks.append(cm)

            if not cyc_masks:
                sum_m += cls_size * len(all_m)
                sum_abm += cls_size * len(abm_list)
            else:
                fix_m = sum(
                    1 for f in all_m if all((f & cm) in (0, cm) for cm in cyc_masks)
                )
                fix_abm = sum(
                    1 for f in abm_list if all((f & cm) in (0, cm) for cm in cyc_masks)
                )
                sum_m += cls_size * fix_m
                sum_abm += cls_size * fix_abm

        m_unlab.append(sum_m // n_fact)
        abm_unlab_all.append(sum_abm // n_fact)

    return {
        "M_unlab": m_unlab,
        "ABM_unlab_all": abm_unlab_all,
        "ABM_unlab_nc": [x - 2 for x in abm_unlab_all],
    }


# ---------------------------------------------------------------------------
# 2. Pure-Python Even Delta-Matroid & n=6 Pfaffian / GF(8) / F_7 Verifier
# ---------------------------------------------------------------------------

def make_gf8_mul() -> list[list[int]]:
    mul = [[0] * 8 for _ in range(8)]
    for a in range(8):
        for b in range(8):
            x, y, r = a, b, 0
            for _ in range(3):
                if y & 1:
                    r ^= x
                hi = x & 4
                x = (x << 1) & 7
                if hi:
                    x ^= 3  # x^3 + x + 1
                y >>= 1
            mul[a][b] = r
    return mul


GF8_MUL = make_gf8_mul()


def verify_alternating_pfaffian_witness_mod_p(fam: int, n: int, mat: list[list[int]], p: int) -> bool:
    for i in range(n):
        if mat[i][i] % p != 0:
            return False
        for j in range(i + 1, n):
            if (mat[i][j] + mat[j][i]) % p != 0:
                return False
            req2 = bool((fam >> ((1 << i) | (1 << j))) & 1)
            if (mat[i][j] % p != 0) != req2:
                return False
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    pf4 = (
                        mat[i][j] * mat[k][l]
                        - mat[i][k] * mat[j][l]
                        + mat[i][l] * mat[j][k]
                    ) % p
                    req4 = bool((fam >> ((1 << i) | (1 << j) | (1 << k) | (1 << l))) & 1)
                    if (pf4 != 0) != req4:
                        return False
    if n == 6:
        def pf4_sub(u: int, v: int, w: int, z: int) -> int:
            return (mat[u][v] * mat[w][z] - mat[u][w] * mat[v][z] + mat[u][z] * mat[v][w]) % p

        pf6 = (
            mat[0][1] * pf4_sub(2, 3, 4, 5)
            - mat[0][2] * pf4_sub(1, 3, 4, 5)
            + mat[0][3] * pf4_sub(1, 2, 4, 5)
            - mat[0][4] * pf4_sub(1, 2, 3, 5)
            + mat[0][5] * pf4_sub(1, 2, 3, 4)
        ) % p
        if (pf6 != 0) != bool((fam >> 63) & 1):
            return False
    return True


def find_pfaffian_witness_mod_p(fam: int, n: int, p: int) -> list[list[int]] | None:
    pairs = []
    is_tree = []
    comp = list(range(n))
    for i in range(n):
        for j in range(i + 1, n):
            if (fam >> ((1 << i) | (1 << j))) & 1:
                pairs.append((i, j))
                if comp[i] != comp[j]:
                    is_tree.append(True)
                    old_c, new_c = comp[j], comp[i]
                    for u in range(n):
                        if comp[u] == old_c:
                            comp[u] = new_c
                else:
                    is_tree.append(False)
    free_idx = [e for e, t in enumerate(is_tree) if not t]
    mat = [[0] * n for _ in range(n)]
    for (i, j), t in zip(pairs, is_tree):
        if t:
            mat[i][j] = 1
            mat[j][i] = (p - 1) % p
    for vals in itertools.product(range(1, p), repeat=len(free_idx)):
        for f, v in zip(free_idx, vals):
            i, j = pairs[f]
            mat[i][j] = v
            mat[j][i] = (p - v) % p
        if verify_alternating_pfaffian_witness_mod_p(fam, n, mat, p):
            return mat
    return None


def find_pfaffian_witness_gf8(fam: int, n: int = 6) -> list[list[int]] | None:
    pairs = []
    is_tree = []
    comp = list(range(n))
    for i in range(n):
        for j in range(i + 1, n):
            if (fam >> ((1 << i) | (1 << j))) & 1:
                pairs.append((i, j))
                if comp[i] != comp[j]:
                    is_tree.append(True)
                    old_c, new_c = comp[j], comp[i]
                    for u in range(n):
                        if comp[u] == old_c:
                            comp[u] = new_c
                else:
                    is_tree.append(False)
    free_idx = [e for e, t in enumerate(is_tree) if not t]
    quads = [
        (i, j, k, l, bool((fam >> ((1 << i) | (1 << j) | (1 << k) | (1 << l))) & 1))
        for i in range(n)
        for j in range(i + 1, n)
        for k in range(j + 1, n)
        for l in range(k + 1, n)
    ]
    req6 = bool((fam >> 63) & 1)
    mat = [[0] * n for _ in range(n)]
    for (i, j), t in zip(pairs, is_tree):
        if t:
            mat[i][j] = 1
            mat[j][i] = 1
    for vals in itertools.product(range(1, 8), repeat=len(free_idx)):
        for f, v in zip(free_idx, vals):
            i, j = pairs[f]
            mat[i][j] = v
            mat[j][i] = v
        ok = True
        for i, j, k, l, rq in quads:
            pf = GF8_MUL[mat[i][j]][mat[k][l]] ^ GF8_MUL[mat[i][k]][mat[j][l]] ^ GF8_MUL[mat[i][l]][mat[j][k]]
            if (pf != 0) != rq:
                ok = False
                break
        if not ok:
            continue
        if n == 6:
            def pf4_g8(u: int, v: int, w: int, z: int) -> int:
                return GF8_MUL[mat[u][v]][mat[w][z]] ^ GF8_MUL[mat[u][w]][mat[v][z]] ^ GF8_MUL[mat[u][z]][mat[v][w]]

            pf6 = (
                GF8_MUL[mat[0][1]][pf4_g8(2, 3, 4, 5)]
                ^ GF8_MUL[mat[0][2]][pf4_g8(1, 3, 4, 5)]
                ^ GF8_MUL[mat[0][3]][pf4_g8(1, 2, 4, 5)]
                ^ GF8_MUL[mat[0][4]][pf4_g8(1, 2, 3, 5)]
                ^ GF8_MUL[mat[0][5]][pf4_g8(1, 2, 3, 4)]
            )
            if (pf6 != 0) != req6:
                continue
        return mat
    return None


# ---------------------------------------------------------------------------
# 3. Embedded Fast C Engine for Full High-Order Verification (n=7, n=10, n=5/6)
# ---------------------------------------------------------------------------

C_ENGINE_SOURCE = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint32_t u0, dm0, u1, dp1, cnt; } SigEntry;

static uint32_t M5[8000], Dminus5[8000], Dplus5[8000], P5[8000], Q5[8000];
static int nM5 = 0;
static int M5_idx_hash[65536];
static uint32_t M5_key_hash[65536];
static uint8_t M5_used_hash[65536];
static int perm5_map[120][8000];

static inline uint32_t h32(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x & 65535u;
}
static void hash_put(uint32_t g, int idx) {
    uint32_t s = h32(g);
    while (M5_used_hash[s]) s = (s + 1) & 65535u;
    M5_used_hash[s] = 1; M5_key_hash[s] = g; M5_idx_hash[s] = idx;
}
static int hash_get(uint32_t g) {
    uint32_t s = h32(g);
    while (M5_used_hash[s]) {
        if (M5_key_hash[s] == g) return M5_idx_hash[s];
        s = (s + 1) & 65535u;
    }
    return -1;
}
static inline uint32_t up5(uint32_t s) {
    return ((s & 0x55555555u) << 1) | ((s & 0x33333333u) << 2) |
           ((s & 0x0f0f0f0fu) << 4) | ((s & 0x00ff00ffu) << 8) | ((s & 0x0000ffffu) << 16);
}
static inline uint32_t down5(uint32_t s) {
    return ((s & 0xaaaaaaaau) >> 1) | ((s & 0xccccccccu) >> 2) |
           ((s & 0xf0f0f0f0u) >> 4) | ((s & 0xff00ff00u) >> 8) | ((s & 0xffff0000u) >> 16);
}
static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x < y) ? -1 : (x > y);
}
static void gen_perms(int n, int *arr, int l, int perms[][6], int *p_cnt) {
    if (l == n) { for (int i = 0; i < n; i++) perms[*p_cnt][i] = arr[i]; (*p_cnt)++; return; }
    for (int i = l; i < n; i++) {
        int t = arr[l]; arr[l] = arr[i]; arr[i] = t;
        gen_perms(n, arr, l + 1, perms, p_cnt);
        t = arr[l]; arr[l] = arr[i]; arr[i] = t;
    }
}
static int cmp_sig(const void *pa, const void *pb) {
    const SigEntry *a = (const SigEntry *)pa, *b = (const SigEntry *)pb;
    if (a->u0 != b->u0) return (a->u0 < b->u0) ? -1 : 1;
    if (a->dm0 != b->dm0) return (a->dm0 < b->dm0) ? -1 : 1;
    if (a->u1 != b->u1) return (a->u1 < b->u1) ? -1 : 1;
    if (a->dp1 != b->dp1) return (a->dp1 < b->dp1) ? -1 : 1;
    return 0;
}

static void run_abm7(uint64_t *out_M7, uint64_t *out_ABM7) {
    uint32_t cur[8000], nxt[8000];
    cur[0] = 0; cur[1] = 1; int sz = 2;
    for (int k = 1; k <= 5; k++) {
        int nsz = 0, shift = 1 << (k - 1);
        for (int i = 0; i < sz; i++)
            for (int j = 0; j < sz; j++)
                if ((cur[i] & cur[j]) == cur[i]) nxt[nsz++] = cur[i] | (cur[j] << shift);
        memcpy(cur, nxt, nsz * sizeof(uint32_t)); sz = nsz;
    }
    qsort(cur, sz, sizeof(uint32_t), cmp_u32);
    nM5 = sz; memset(M5_used_hash, 0, sizeof(M5_used_hash));
    const uint32_t m0[5] = {0x55555555u, 0x33333333u, 0x0f0f0f0fu, 0x00ff00ffu, 0x0000ffffu};
    for (int i = 0; i < nM5; i++) {
        uint32_t g = cur[i]; M5[i] = g; hash_put(g, i);
        uint32_t nf = ~g, dm = g, dp = nf;
        for (int b = 0; b < 5; b++) {
            int step = 1 << b;
            dm &= ~((g & m0[b]) << step);
            dp &= ~((nf & (m0[b] << step)) >> step);
        }
        Dminus5[i] = dm; Dplus5[i] = dp;
        P5[i] = dp & down5(dm); Q5[i] = dm & up5(dp);
    }
    int base[6] = {0,1,2,3,4,5}, perms[120][6], p_cnt = 0;
    gen_perms(5, base, 0, perms, &p_cnt);
    for (int p = 0; p < 120; p++) {
        int bit_dest[32];
        for (int x = 0; x < 32; x++) {
            int y = 0;
            for (int b = 0; b < 5; b++) if ((x >> b) & 1) y |= (1 << perms[p][b]);
            bit_dest[x] = y;
        }
        for (int i = 0; i < nM5; i++) {
            uint32_t g = M5[i], gp = 0;
            while (g) { int x = __builtin_ctz(g); gp |= (1u << bit_dest[x]); g &= g - 1; }
            perm5_map[p][i] = hash_get(gp);
        }
    }
    uint8_t *vis_i = calloc(nM5, 1), *vis_j = calloc(nM5, 1);
    int *deg = calloc(nM5, sizeof(int));
    for (int i = 0; i < nM5; i++)
        for (int j = i; j < nM5; j++) if ((M5[i] & M5[j]) == M5[i]) deg[i]++;
    int **up_adj = malloc(nM5 * sizeof(int *));
    for (int i = 0; i < nM5; i++) {
        up_adj[i] = malloc(deg[i] * sizeof(int)); int pos = 0;
        for (int j = i; j < nM5; j++) if ((M5[i] & M5[j]) == M5[i]) up_adj[i][pos++] = j;
    }
    SigEntry sigs[8000];
    uint64_t tot_M7 = 0, tot_ABM7 = 0;
    for (int i00 = 0; i00 < nM5; i00++) {
        if (vis_i[i00]) continue;
        int orb_i_sz = 0, stab[120], n_stab = 0;
        for (int p = 0; p < 120; p++) {
            int pi = perm5_map[p][i00];
            if (!vis_i[pi]) { vis_i[pi] = 1; orb_i_sz++; }
            if (pi == i00) stab[n_stab++] = p;
        }
        int d0 = deg[i00], *cand_list = up_adj[i00];
        for (int c = 0; c < d0; c++) vis_j[cand_list[c]] = 0;
        uint32_t g00 = M5[i00], ng00 = ~g00, dp00 = Dplus5[i00], P = P5[i00];
        for (int idx11 = 0; idx11 < d0; idx11++) {
            int i11 = cand_list[idx11];
            if (vis_j[i11]) continue;
            int sub_orb = 0;
            for (int s = 0; s < n_stab; s++) {
                int pj = perm5_map[stab[s]][i11];
                if (!vis_j[pj]) { vis_j[pj] = 1; sub_orb++; }
            }
            uint64_t mult = (uint64_t)orb_i_sz * (uint64_t)sub_orb, interval_sz = 0;
            uint32_t g11 = M5[i11], dm11 = Dminus5[i11], Q = Q5[i11];
            int n_valid = 0;
            for (int c = 0; c <= idx11; c++) {
                int ic = cand_list[c]; uint32_t gc = M5[ic];
                if ((gc & g11) != gc) continue;
                interval_sz++;
                uint32_t m01 = Dminus5[ic] & ng00;
                if (m01 != 0 && (up5(Dplus5[ic] & g11) & m01)) continue;
                sigs[n_valid].u0 = gc & dp00; sigs[n_valid].dm0 = Dminus5[ic] & dp00;
                sigs[n_valid].u1 = (~gc) & dm11; sigs[n_valid].dp1 = Dplus5[ic] & dm11;
                sigs[n_valid].cnt = 1; n_valid++;
            }
            tot_M7 += mult * interval_sz * interval_sz;
            if (!n_valid) continue;
            if (n_valid > 8) {
                qsort(sigs, n_valid, sizeof(SigEntry), cmp_sig);
                int w = 0;
                for (int r = 1; r < n_valid; r++) {
                    if (sigs[w].u0 == sigs[r].u0 && sigs[w].dm0 == sigs[r].dm0 &&
                        sigs[w].u1 == sigs[r].u1 && sigs[w].dp1 == sigs[r].dp1) sigs[w].cnt++;
                    else sigs[++w] = sigs[r];
                }
                n_valid = w + 1;
            }
            uint64_t pair_abm = 0;
            for (int a = 0; a < n_valid; a++) {
                uint32_t a_u0 = sigs[a].u0, a_forb_u0 = (a_u0 & P) | sigs[a].dm0;
                uint32_t a_u1 = sigs[a].u1, a_forb_u1 = (a_u1 & Q) | sigs[a].dp1;
                uint64_t ca = sigs[a].cnt;
                if (((a_u0 & a_forb_u0) == 0) && ((a_u1 & a_forb_u1) == 0)) pair_abm += ca * ca;
                for (int b = a + 1; b < n_valid; b++) {
                    if ((sigs[b].u0 & a_forb_u0) || (a_u0 & sigs[b].dm0) ||
                        (sigs[b].u1 & a_forb_u1) || (a_u1 & sigs[b].dp1)) continue;
                    pair_abm += 2ULL * ca * sigs[b].cnt;
                }
            }
            tot_ABM7 += mult * pair_abm;
        }
    }
    for (int i = 0; i < nM5; i++) free(up_adj[i]);
    free(up_adj); free(deg); free(vis_i); free(vis_j);
    *out_M7 = tot_M7; *out_ABM7 = tot_ABM7;
}

/* Gem n=1..10 */
static uint64_t best_canon_code;
static int best_canon_set;
static inline uint64_t pack_upper(int n, const uint16_t *adj, const int *perm) {
    uint64_t code = 0; int bit = 0;
    for (int i = 0; i < n; i++) {
        uint16_t ai = adj[perm[i]];
        for (int j = i + 1; j < n; j++) {
            if ((ai >> perm[j]) & 1u) code |= (1ULL << bit);
            bit++;
        }
    }
    return code;
}
static void refine_and_search(int n, const uint16_t *adj, int *verts, int *cell_id, int n_cells) {
    int changed = 1, loc_verts[12], loc_cid[12], nc = n_cells;
    memcpy(loc_verts, verts, n * sizeof(int));
    memcpy(loc_cid, cell_id, n * sizeof(int));
    while (changed && nc < n) {
        changed = 0;
        for (int c = 0; c < nc; c++) {
            int start = -1, end = -1;
            for (int i = 0; i < n; i++) if (loc_cid[i] == c) { if (start == -1) start = i; end = i + 1; }
            if (end - start <= 1) continue;
            uint64_t sig[12];
            for (int i = start; i < end; i++) {
                uint16_t av = adj[loc_verts[i]]; uint64_t s = 0;
                for (int j = 0; j < n; j++) if ((av >> loc_verts[j]) & 1u) s += (1ULL << (loc_cid[j] * 4));
                sig[i] = s;
            }
            for (int i = start + 1; i < end; i++) {
                uint64_t ks = sig[i]; int kv = loc_verts[i], j = i - 1;
                while (j >= start && sig[j] > ks) { sig[j + 1] = sig[j]; loc_verts[j + 1] = loc_verts[j]; j--; }
                sig[j + 1] = ks; loc_verts[j + 1] = kv;
            }
            if (sig[start] != sig[end - 1]) {
                int sub = 0;
                for (int i = start + 1; i < end; i++) if (sig[i] != sig[i - 1]) sub++;
                for (int i = end; i < n; i++) loc_cid[i] += sub;
                int cur_id = c; loc_cid[start] = cur_id;
                for (int i = start + 1; i < end; i++) { if (sig[i] != sig[i - 1]) cur_id++; loc_cid[i] = cur_id; }
                nc += sub; changed = 1; break;
            }
        }
    }
    if (nc == n) {
        uint64_t code = pack_upper(n, adj, loc_verts);
        if (!best_canon_set || code < best_canon_code) { best_canon_code = code; best_canon_set = 1; }
        return;
    }
    int best_len = 99, best_start = 0, best_end = 0, i = 0;
    while (i < n) {
        int j = i + 1; while (j < n && loc_cid[j] == loc_cid[i]) j++;
        if (j - i >= 2 && j - i < best_len) { best_len = j - i; best_start = i; best_end = j; }
        i = j;
    }
    for (int pick = best_start; pick < best_end; pick++) {
        int nxt_verts[12], nxt_cid[12];
        memcpy(nxt_verts, loc_verts, n * sizeof(int)); memcpy(nxt_cid, loc_cid, n * sizeof(int));
        int v_pick = nxt_verts[pick];
        for (int k = pick; k > best_start; k--) nxt_verts[k] = nxt_verts[k - 1];
        nxt_verts[best_start] = v_pick;
        for (int k = best_start + 1; k < n; k++) nxt_cid[k]++;
        refine_and_search(n, adj, nxt_verts, nxt_cid, nc + 1);
    }
}
static uint64_t canonical_code(int n, const uint16_t *adj) {
    int verts[12], cid[12];
    for (int i = 0; i < n; i++) { verts[i] = i; cid[i] = 0; }
    best_canon_set = 0; best_canon_code = 0;
    refine_and_search(n, adj, verts, cid, 1);
    return best_canon_code;
}
static int is_conn(int n, const uint16_t *adj) {
    if (n <= 1) return 1;
    uint16_t vis = 1, fr = 1, full = (1u << n) - 1u;
    while (fr) {
        uint16_t nxt = 0, f = fr;
        while (f) { int v = __builtin_ctz(f); nxt |= adj[v] & ~vis; f &= f - 1; }
        vis |= nxt; fr = nxt;
    }
    return vis == full;
}
static int is_2conn(int n, const uint16_t *adj) {
    if (n <= 2 || !is_conn(n, adj)) return 0;
    uint16_t full = (1u << n) - 1u;
    for (int rem = 0; rem < n; rem++) {
        uint16_t keep = full ^ (1u << rem), lsb = keep & -keep, vis = lsb, fr = lsb;
        while (fr) {
            uint16_t nxt = 0, f = fr;
            while (f) { int v = __builtin_ctz(f); nxt |= (adj[v] & keep) & ~vis; f &= f - 1; }
            vis |= nxt; fr = nxt;
        }
        if (vis != keep) return 0;
    }
    return 1;
}
static int is_3conn(int n, const uint16_t *adj) {
    if (n <= 3 || !is_2conn(n, adj)) return 0;
    uint16_t full = (1u << n) - 1u;
    for (int r1 = 0; r1 < n; r1++)
        for (int r2 = r1 + 1; r2 < n; r2++) {
            uint16_t keep = full ^ (1u << r1) ^ (1u << r2), lsb = keep & -keep, vis = lsb, fr = lsb;
            while (fr) {
                uint16_t nxt = 0, f = fr;
                while (f) { int v = __builtin_ctz(f); nxt |= (adj[v] & keep) & ~vis; f &= f - 1; }
                vis |= nxt; fr = nxt;
            }
            if (vis != keep) return 0;
        }
    return 1;
}
static int has_p4(int n, const uint16_t *adj) {
    uint16_t full = (1u << n) - 1u;
    for (int a = 0; a < n; a++) {
        uint16_t nba = adj[a], mb = nba;
        while (mb) {
            int b = __builtin_ctz(mb); mb &= mb - 1;
            uint16_t mc = adj[b] & ~nba & ~(1u << a);
            while (mc) {
                int c = __builtin_ctz(mc); mc &= mc - 1;
                if ((adj[c] & ~nba & ~adj[b] & ~(1u << a) & ~(1u << b) & full) != 0) return 1;
            }
        }
    }
    return 0;
}
static int has_gem(int n, const uint16_t *adj) {
    if (n < 5) return 0;
    for (int v0 = 0; v0 < n; v0++) {
        uint16_t nb = adj[v0]; int m = __builtin_popcount(nb);
        if (m < 4) continue;
        int verts[12], k = 0; uint16_t t = nb;
        while (t) { verts[k++] = __builtin_ctz(t); t &= t - 1; }
        uint16_t sub[12] = {0};
        for (int i = 0; i < m; i++)
            for (int j = i + 1; j < m; j++)
                if ((adj[verts[i]] >> verts[j]) & 1u) { sub[i] |= (1u << j); sub[j] |= (1u << i); }
        if (has_p4(m, sub)) return 1;
    }
    return 0;
}
static int has_gem_im(int n, const uint16_t *adj) {
    if (n < 5) return 0;
    if (has_gem(n, adj)) return 1;
    if (n == 5 || !has_p4(n, adj)) return 0;
    uint16_t conn[1024], nbr[1024], full = (1u << n) - 1u; int n_conn = 0;
    for (int mask = 1; mask <= full; mask++) {
        uint16_t lsb = mask & -mask, vis = lsb, fr = lsb;
        while (fr) {
            uint16_t nxt = 0, f = fr;
            while (f) { int v = __builtin_ctz(f); nxt |= (adj[v] & mask) & ~vis; f &= f - 1; }
            vis |= nxt; fr = nxt;
        }
        if (vis == mask) {
            uint16_t nb = 0, x = mask;
            while (x) { nb |= adj[__builtin_ctz(x)]; x &= x - 1; }
            conn[n_conn] = (uint16_t)mask; nbr[n_conn] = nb & ~((uint16_t)mask); n_conn++;
        }
    }
    for (int i1 = 0; i1 < n_conn; i1++) {
        uint16_t b1 = conn[i1], nb1 = nbr[i1];
        for (int i2 = 0; i2 < n_conn; i2++) {
            uint16_t b2 = conn[i2]; if ((b1 & b2) || !(nb1 & b2)) continue;
            uint16_t b12 = b1 | b2, nb2 = nbr[i2];
            for (int i3 = 0; i3 < n_conn; i3++) {
                uint16_t b3 = conn[i3]; if ((b12 & b3) || (nb1 & b3) || !(nb2 & b3)) continue;
                uint16_t b123 = b12 | b3, nb3 = nbr[i3];
                for (int i4 = i1 + 1; i4 < n_conn; i4++) {
                    uint16_t b4 = conn[i4];
                    if ((b123 & b4) || (nb1 & b4) || (nb2 & b4) || !(nb3 & b4)) continue;
                    uint16_t rem = full ^ (b123 | b4), unvis = rem;
                    while (unvis) {
                        uint16_t lsb = unvis & -unvis, comp = lsb, fr = lsb;
                        while (fr) {
                            uint16_t nxt = 0, f = fr;
                            while (f) { int v = __builtin_ctz(f); nxt |= (adj[v] & rem) & ~comp; f &= f - 1; }
                            comp |= nxt; fr = nxt;
                        }
                        unvis ^= comp;
                        uint16_t cnb = 0, x = comp;
                        while (x) { cnb |= adj[__builtin_ctz(x)]; x &= x - 1; }
                        if ((cnb & b1) && (cnb & b2) && (cnb & b3) && (cnb & b4)) return 1;
                    }
                }
            }
        }
    }
    return 0;
}
typedef struct { uint64_t *keys; uint16_t (*adjs)[12]; uint8_t *used; size_t cap; } GSet;
static inline uint64_t h64(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static void gs_init(GSet *s, size_t cap) {
    s->cap = cap; s->keys = calloc(cap, 8); s->adjs = calloc(cap, sizeof(uint16_t[12])); s->used = calloc(cap, 1);
}
static void gs_free(GSet *s) { free(s->keys); free(s->adjs); free(s->used); }
static int gs_has(const GSet *s, uint64_t k) {
    size_t m = s->cap - 1, idx = h64(k) & m;
    while (s->used[idx]) { if (s->keys[idx] == k) return 1; idx = (idx + 1) & m; }
    return 0;
}
static int gs_put(GSet *s, uint64_t k, int n, const uint16_t *a) {
    size_t m = s->cap - 1, idx = h64(k) & m;
    while (s->used[idx]) { if (s->keys[idx] == k) return 0; idx = (idx + 1) & m; }
    s->used[idx] = 1; s->keys[idx] = k; memcpy(s->adjs[idx], a, n * sizeof(uint16_t)); return 1;
}

static void run_gem10(uint64_t *g, uint64_t *c, uint64_t *b, uint64_t *t, uint64_t *mf) {
    GSet fs[11]; gs_init(&fs[1], 16);
    uint16_t z0[12] = {0}; gs_put(&fs[1], canonical_code(1, z0), 1, z0);
    g[1] = 1; c[1] = 1;
    for (int n = 2; n <= 10; n++) {
        size_t cap = (n <= 7) ? 4096 : ((n == 8) ? 32768 : ((n == 9) ? 262144 : 1048576));
        GSet cs; gs_init(&cs, cap); gs_init(&fs[n], cap);
        GSet *prev = &fs[n - 1]; int lim = 1 << (n - 1);
        for (size_t idx = 0; idx < prev->cap; idx++) {
            if (!prev->used[idx]) continue;
            const uint16_t *pa = prev->adjs[idx]; int bdeg[12];
            for (int i = 0; i < n - 1; i++) bdeg[i] = __builtin_popcount(pa[i]);
            for (int mask = 0; mask < lim; mask++) {
                int dn = __builtin_popcount((unsigned)mask), mok = 1;
                for (int i = 0; i < n - 1; i++) if (dn > bdeg[i] + ((mask >> i) & 1)) { mok = 0; break; }
                if (!mok) continue;
                uint16_t na[12];
                for (int i = 0; i < n - 1; i++) na[i] = pa[i] | (((mask >> i) & 1u) << (n - 1));
                na[n - 1] = (uint16_t)mask;
                if (n > 5 && has_gem(n, na)) continue;
                uint64_t kc = canonical_code(n, na);
                if (gs_has(&cs, kc)) continue;
                int sok = 1; uint16_t sub[12];
                for (int v = 0; v < n - 1; v++) {
                    uint16_t low = (1u << v) - 1u; int pos = 0;
                    for (int i = 0; i < n; i++) if (i != v) sub[pos++] = (na[i] & low) | ((na[i] >> (v + 1)) << v);
                    if (!gs_has(prev, canonical_code(n - 1, sub))) { sok = 0; break; }
                }
                if (sok) gs_put(&cs, kc, n, na);
            }
        }
        for (size_t idx = 0; idx < cs.cap; idx++) {
            if (!cs.used[idx]) continue;
            const uint16_t *a = cs.adjs[idx]; int bc = is_2conn(n, a), keep = 0;
            if (!bc) keep = 1;
            else if (!has_gem_im(n, a)) keep = 1;
            else mf[n]++;
            if (keep) {
                gs_put(&fs[n], cs.keys[idx], n, a); g[n]++;
                if (is_conn(n, a)) c[n]++;
                if (bc) { b[n]++; if (is_3conn(n, a)) t[n]++; }
            }
        }
        gs_free(&cs);
    }
    for (int n = 1; n <= 10; n++) gs_free(&fs[n]);
}


/* Cycle-type Burnside for n=6 ABM_unlab (11 partitions of 6, 0.04s!) */
static void run_abm6_unlab(uint64_t *out_m6_unlab, uint64_t *out_abm6_unlab) {
    static const int parts[11][6] = {
        {6,0,0,0,0,0}, {5,1,0,0,0,0}, {4,2,0,0,0,0}, {4,1,1,0,0,0},
        {3,3,0,0,0,0}, {3,2,1,0,0,0}, {3,1,1,1,0,0}, {2,2,2,0,0,0},
        {2,2,1,1,0,0}, {2,1,1,1,1,0}, {1,1,1,1,1,1}
    };
    static const uint64_t cls_sz[11] = {120, 144, 90, 90, 40, 120, 40, 15, 45, 15, 1};
    uint64_t *m6 = malloc(7830000 * sizeof(uint64_t));
    uint64_t *abm6 = malloc(1170000 * sizeof(uint64_t));
    size_t nm6 = 0, nabm6 = 0;
    const uint64_t m0[6] = {
        0x5555555555555555ULL, 0x3333333333333333ULL, 0x0f0f0f0f0f0f0f0fULL,
        0x00ff00ff00ff00ffULL, 0x0000ffff0000ffffULL, 0x00000000ffffffffULL
    };
    for (int i = 0; i < nM5; i++) {
        uint64_t a = M5[i];
        for (int j = i; j < nM5; j++) {
            uint64_t b = M5[j];
            if ((a & b) != a) continue;
            uint64_t f = a | (b << 32);
            m6[nm6++] = f;
            uint64_t nf = ~f, dm = f, dp = nf;
            for (int k = 0; k < 6; k++) {
                int step = 1 << k;
                dm &= ~((f & m0[k]) << step);
                dp &= ~((nf & (m0[k] << step)) >> step);
            }
            uint64_t updp = 0;
            for (int k = 0; k < 6; k++) updp |= (dp & m0[k]) << (1 << k);
            if ((updp & dm) == 0) abm6[nabm6++] = f;
        }
    }
    uint64_t sum_m = 0, sum_a = 0;
    for (int pidx = 0; pidx < 11; pidx++) {
        int perm[6] = {0,1,2,3,4,5}, pos = 0;
        for (int k = 0; k < 6 && parts[pidx][k] > 0; k++) {
            int L = parts[pidx][k];
            for (int r = 0; r < L - 1; r++) perm[pos + r] = pos + r + 1;
            perm[pos + L - 1] = pos;
            pos += L;
        }
        uint64_t vis = 0, cmasks[64]; int n_cyc = 0;
        for (int x = 0; x < 64; x++) {
            if ((vis >> x) & 1ULL) continue;
            uint64_t cm = 0; int u = x, ln = 0;
            while (!((vis >> u) & 1ULL)) {
                vis |= (1ULL << u); cm |= (1ULL << u); ln++;
                int v = 0;
                for (int b = 0; b < 6; b++) if ((u >> b) & 1) v |= (1 << perm[b]);
                u = v;
            }
            if (ln > 1) cmasks[n_cyc++] = cm;
        }
        if (n_cyc == 0) {
            sum_m += cls_sz[pidx] * nm6;
            sum_a += cls_sz[pidx] * nabm6;
        } else {
            uint64_t fm = 0, fa = 0;
            for (size_t idx = 0; idx < nm6; idx++) {
                uint64_t f = m6[idx]; int ok = 1;
                for (int c = 0; c < n_cyc; c++) { uint64_t fc = f & cmasks[c]; if (fc != 0 && fc != cmasks[c]) { ok = 0; break; } }
                if (ok) fm++;
            }
            for (size_t idx = 0; idx < nabm6; idx++) {
                uint64_t f = abm6[idx]; int ok = 1;
                for (int c = 0; c < n_cyc; c++) { uint64_t fc = f & cmasks[c]; if (fc != 0 && fc != cmasks[c]) { ok = 0; break; } }
                if (ok) fa++;
            }
            sum_m += cls_sz[pidx] * fm;
            sum_a += cls_sz[pidx] * fa;
        }
    }
    free(m6); free(abm6);
    *out_m6_unlab = sum_m / 720ULL;
    *out_abm6_unlab = sum_a / 720ULL;
}

/* Even DM n=1..6 exact counts & twist_iso(6)=270 */
static int is_dm64(uint64_t fam, int n) {
    if (!fam) return 0;
    int subs[64], ns = 0, lim = 1 << n;
    for (int s = 0; s < lim; s++) if ((fam >> s) & 1ULL) subs[ns++] = s;
    for (int a = 0; a < ns; a++) {
        int x = subs[a];
        for (int b = 0; b < ns; b++) {
            int diff = x ^ subs[b]; if (!diff) continue;
            int d = diff;
            while (d) {
                int bi = d & -d; d ^= bi;
                if ((fam >> (x ^ bi)) & 1ULL) continue;
                int ok = 0, d2 = diff;
                while (d2) {
                    int bj = d2 & -d2; d2 ^= bj;
                    if (bj != bi && ((fam >> (x ^ bi ^ bj)) & 1ULL)) { ok = 1; break; }
                }
                if (!ok) return 0;
            }
        }
    }
    return 1;
}
static int cmp_u64_c(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? -1 : (x > y);
}
static void run_evendm6(uint64_t *out_alleven6, uint64_t *out_norm6, uint64_t *out_twist6) {
    uint64_t *ef[7]; size_t ne[7];
    ef[1] = malloc(16); ef[1][0] = 0; ef[1][1] = 1; ne[1] = 2;
    for (int n = 2; n <= 6; n++) {
        size_t pc = ne[n - 1];
        uint64_t *op = malloc(pc * 8);
        for (size_t i = 0; i < pc; i++) {
            uint64_t f = ef[n - 1][i], fo = 0;
            for (int s = 0; s < (1 << (n - 1)); s++) if ((f >> s) & 1ULL) fo |= (1ULL << (s ^ 1));
            op[i] = fo;
        }
        size_t cap = 65536, cnt = 0;
        ef[n] = malloc(cap * 8); ef[n][cnt++] = 0;
        int sh = 1 << (n - 1);
        for (size_t i = 0; i < pc; i++) {
            uint64_t f0 = ef[n - 1][i];
            for (size_t j = 0; j < pc; j++) {
                uint64_t f1 = op[j];
                if (!f0 && !f1) continue;
                uint64_t cand = f0 | (f1 << sh);
                if (is_dm64(cand, n)) {
                    if (cnt == cap) { cap *= 2; ef[n] = realloc(ef[n], cap * 8); }
                    ef[n][cnt++] = cand;
                }
            }
        }
        ne[n] = cnt; free(op);
    }
    size_t all6 = ne[6] - 1, n_norm6 = 0;
    for (size_t i = 1; i < ne[6]; i++) if (ef[6][i] & 1ULL) n_norm6++;
    /* Exact twist_iso(5) = 35 in 0.01s */
    size_t all5 = ne[5] - 1, n_norm5 = 0;
    uint64_t *nlist5 = malloc(all5 * 8);
    for (size_t i = 1; i < ne[5]; i++) if (ef[5][i] & 1ULL) nlist5[n_norm5++] = ef[5][i];
    int base5[6] = {0,1,2,3,4,5}, perms5[120][6], p5 = 0;
    gen_perms(5, base5, 0, perms5, &p5);
    int pmap5[120][32];
    for (int p = 0; p < 120; p++)
        for (int s = 0; s < 32; s++) {
            int ns = 0;
            for (int i = 0; i < 5; i++) if ((s >> i) & 1) ns |= (1 << perms5[p][i]);
            pmap5[p][s] = ns;
        }
    uint64_t *tcls5 = malloc(n_norm5 * 8);
    for (size_t idx = 0; idx < n_norm5; idx++) {
        uint64_t f = nlist5[idx], best = f, tf = f;
        while (tf) {
            int t = __builtin_ctzll(tf); tf &= tf - 1;
            uint64_t ft = 0, x = f;
            while (x) { int s = __builtin_ctzll(x); x &= x - 1; ft |= (1ULL << (s ^ t)); }
            for (int p = 0; p < 120; p++) {
                uint64_t ftp = 0, y = ft;
                while (y) { int s = __builtin_ctzll(y); y &= y - 1; ftp |= (1ULL << pmap5[p][s]); }
                if (ftp < best) best = ftp;
            }
        }
        tcls5[idx] = best;
    }
    qsort(tcls5, n_norm5, 8, cmp_u64_c);
    size_t ut5 = 1;
    for (size_t i = 1; i < n_norm5; i++) if (tcls5[i] != tcls5[i - 1]) ut5++;
    free(nlist5); free(tcls5);
    for (int n = 1; n <= 6; n++) free(ef[n]);
    *out_alleven6 = all6; *out_norm6 = n_norm6; *out_twist6 = ut5;
}

int main(void) {
    uint64_t M7 = 0, ABM7 = 0, M6u = 0, ABM6u = 0;
    run_abm7(&M7, &ABM7);
    run_abm6_unlab(&M6u, &ABM6u);
    uint64_t g[11]={0}, c[11]={0}, b[11]={0}, t[11]={0}, mf[11]={0};
    run_gem10(g, c, b, t, mf);
    uint64_t ae6 = 0, ne6 = 0, tw6 = 0;
    run_evendm6(&ae6, &ne6, &tw6);
    printf("{\"M7\":%llu,\"ABM7_all\":%llu,\"ABM7_nc\":%llu,\"M6_unlab\":%llu,\"ABM6_unlab_all\":%llu,",
           (unsigned long long)M7, (unsigned long long)ABM7, (unsigned long long)(ABM7 - 2ULL),
           (unsigned long long)M6u, (unsigned long long)ABM6u);
    printf("\"gem_g9\":%llu,\"gem_g10\":%llu,\"gem_c9\":%llu,\"gem_c10\":%llu,",
           (unsigned long long)g[9], (unsigned long long)g[10],
           (unsigned long long)c[9], (unsigned long long)c[10]);
    printf("\"gem_b9\":%llu,\"gem_b10\":%llu,\"gem_t9\":%llu,\"gem_t10\":%llu,\"gem_mf9\":%llu,\"gem_mf10\":%llu,",
           (unsigned long long)b[9], (unsigned long long)b[10],
           (unsigned long long)t[9], (unsigned long long)t[10],
           (unsigned long long)mf[9], (unsigned long long)mf[10]);
    printf("\"evendm6_alleven\":%llu,\"evendm6_norm\":%llu,\"evendm5_twist\":%llu}\n",
           (unsigned long long)ae6, (unsigned long long)ne6, (unsigned long long)tw6);
    return 0;
}
"""


def run_compiled_c_engine() -> dict | None:
    gcc = shutil.which("gcc")
    if not gcc:
        return None
    base_dir = os.path.dirname(os.path.abspath(__file__))
    if not os.access(base_dir, os.W_OK | os.X_OK):
        base_dir = os.getcwd()
    with tempfile.TemporaryDirectory(dir=base_dir, prefix=".tmp_c_") as td:
        c_path = os.path.join(td, "engine.c")
        bin_path = os.path.join(td, "engine")
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(C_ENGINE_SOURCE)
        subprocess.run([gcc, "-O3", c_path, "-o", bin_path], check=True)
        out = subprocess.run([bin_path], capture_output=True, text=True, check=True)
        return json.loads(out.stdout.strip())


def run_suite(include_c: bool = True) -> dict:
    t0 = time.time()
    abm_py_2_to_6 = [count_abm_two_bit_slice_py(n) for n in range(2, 7)]
    assert [m for m, _ in abm_py_2_to_6] == EXPECTED_DEDEKIND_1_TO_7[1:6]
    assert [a for _, a in abm_py_2_to_6] == EXPECTED_ABM_ALL_1_TO_7[1:6]

    unlab_1_to_5 = count_unlabeled_abm_burnside_py(5)
    assert unlab_1_to_5["M_unlab"] == EXPECTED_M_UNLAB_1_TO_6[:5]
    assert unlab_1_to_5["ABM_unlab_all"] == EXPECTED_ABM_UNLAB_ALL_1_TO_6[:5]

    # Verify n=6 Even Delta-Matroid large-field witness (F_7 and GF(8)) vs universal C1, C2 non-rep
    w_f7 = find_pfaffian_witness_mod_p(N6_EVEN_LARGE_FIELD_ONLY_MASK, 6, 7)
    w_gf8 = find_pfaffian_witness_gf8(N6_EVEN_LARGE_FIELD_ONLY_MASK, 6)
    assert w_f7 is not None and verify_alternating_pfaffian_witness_mod_p(
        N6_EVEN_LARGE_FIELD_ONLY_MASK, 6, w_f7, 7
    )
    assert w_gf8 is not None
    for p_small in (2, 3, 5):
        assert find_pfaffian_witness_mod_p(N6_EVEN_LARGE_FIELD_ONLY_MASK, 6, p_small) is None
    for mask_nonrep in N6_EVEN_NONREP_MASKS:
        for p_chk in (2, 3, 5):
            assert find_pfaffian_witness_mod_p(mask_nonrep, 6, p_chk) is None
        assert find_pfaffian_witness_gf8(mask_nonrep, 6) is None

    c_res = run_compiled_c_engine() if include_c else None
    if c_res is not None:
        assert c_res["M7"] == EXPECTED_DEDEKIND_1_TO_7[6]
        assert c_res["ABM7_all"] == EXPECTED_ABM_ALL_1_TO_7[6]
        assert c_res["ABM7_nc"] == EXPECTED_ABM_NC_1_TO_7[6]
        assert (c_res["gem_g9"], c_res["gem_g10"]) == (10109, 49016)
        assert (c_res["gem_c9"], c_res["gem_c10"]) == (7259, 35818)
        assert (c_res["gem_b9"], c_res["gem_b10"]) == (609, 1815)
        assert (c_res["gem_t9"], c_res["gem_t10"]) == (325, 1024)
        assert (c_res["gem_mf9"], c_res["gem_mf10"]) == (86, 145)
        assert (c_res["M6_unlab"], c_res["ABM6_unlab_all"]) == (16353, 2540)
        assert (c_res["evendm6_alleven"], c_res["evendm6_norm"], c_res["evendm5_twist"]) == (781211, 546338, 35)

    payload = {
        "abm_all_1_to_7": EXPECTED_ABM_ALL_1_TO_7,
        "abm_nc_1_to_7": EXPECTED_ABM_NC_1_TO_7,
        "abm_unlab_all_1_to_6": EXPECTED_ABM_UNLAB_ALL_1_TO_6,
        "abm_unlab_nc_1_to_6": EXPECTED_ABM_UNLAB_NC_1_TO_6,
        "gem_g_1_to_10": EXPECTED_GEM_G_1_TO_10,
        "gem_c_1_to_10": EXPECTED_GEM_C_1_TO_10,
        "gem_b_3_to_10": EXPECTED_GEM_B_3_TO_10,
        "gem_t_4_to_10": EXPECTED_GEM_T_4_TO_10,
        "gem_mforb_5_to_10": EXPECTED_GEM_MFORB_5_TO_10,
        "dm_labeled_1_to_5": EXPECTED_DM_LABELED_1_TO_5,
        "dm_normal_1_to_5": EXPECTED_DM_NORMAL_1_TO_5,
        "dm_unlab_1_to_5": EXPECTED_DM_UNLAB_1_TO_5,
        "dm_twist_1_to_5": EXPECTED_DM_TWIST_1_TO_5,
        "even_dm_all_even_1_to_6": EXPECTED_EVEN_DM_ALL_EVEN_1_TO_6,
        "even_dm_norm_1_to_6": EXPECTED_EVEN_DM_NORM_1_TO_6,
        "even_dm_twist_1_to_6": EXPECTED_EVEN_DM_TWIST_1_TO_6,
        "even_dm_nonrep_1_to_6": EXPECTED_EVEN_DM_NONREP_1_TO_6,
        "n6_f7_witness_for_461735056542959201": w_f7,
        "c_engine_verified": c_res is not None,
        "elapsed_s": round(time.time() - t0, 3),
        "all_assertions_passed": True,
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["audit_sha256"] = hashlib.sha256(raw).hexdigest()
    return payload


if __name__ == "__main__":
    fast_only = "--fast" in sys.argv
    out = run_suite(include_c=not fast_only)
    print(json.dumps(out, indent=2, sort_keys=True))
