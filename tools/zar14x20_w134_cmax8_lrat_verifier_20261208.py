#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Independent From-Scratch Verifier for Zarankiewicz 14x20 w = 134 c_max <= 8
(k_4 <= 17 Inner 9-Row Pure-RUP LRAT + Strict 5-Guard Integer Venn/Box-Farkas)
and w = 135 n_8 = 0 Unconditional Closure Status Audit (2026-12-08).

KONU-4 Ozel Direktif Madde (3):
1. Enumerates all 1,857 KST column profiles of 14x20 at w = 134 (1,444 with c_max >= 9
   and 413 with c_max <= 8) and verifies GLOBAL_SIN_LB = 1152 plus the w = 131 witness.
2. Dual-verifies all 622 c_max >= 10 profiles via 1-column complement DP (621 direct +
   unique boundary 10:1,7:11,6:7,5:1 refuted by A(10, 8, 6) = 2 < 11) AND strict Venn Farkas.
3. Certifies z(7, 19; 3, 3) <= 72 (S_OUT[7] = 72) from first principles across all 3 KST
   profiles of 7x19 w = 73 via reconstructed-CNF Pure-RUP LRAT (2,706 RUP steps, RAT = 0).
4. Certifies the exact 9-row K_{3,2}-free (k_5, k_4) Pareto frontier via 4 reconstructed-CNF
   Pure-RUP LRAT proofs (1,154 RUP steps, RAT = 0) and k_5 >= 4 0-mask exhaustion.
5. Compiles and runs an exhaustive < 25 MB C++17 9-row {5, 4}-core slicer (measuring live
   VmHWM < 25 MB from /proc/self/status) and proves S_9 isomorphism with all 11 canonical
   cores (Cores 0..10).
6. Reconstructs every DIMACS CNF from scratch and unit-propagation replays all 14 inner-9-row
   outside-5-row Pure-RUP LRAT proofs (8 canonical cores Cores 0,1,2,3,5,6,7,8 + universal H17
   + 5 concrete H18 slices = 32,035 RUP steps; grand total 21 LRAT proofs, 35,895 RUP steps,
   RAT = 0).
7. Verifies 3 constructive 14 x (k + 1) K_{3,3}-free (ov <= 4) SAT witnesses on Cores 4, 9, 10,
   explaining why pure-outside-k-column LRAT is satisfiable on those 3 cores alone, and replays
   all exact integer Core-Prefix Mask-Box-Farkas tail-coupling certificates closing them.
8. Replays all 1,439 Stage-1/2/3 strict 5-guard integer Venn MIR-Farkas profile closures +
   5 remaining c_max = 9 core-closed profiles = 1,444 / 1,444 (100%) c_max >= 9 closure.
9. Audits w = 135 n_8 = 0 (7:16,6:3,5:1 and 7:15,6:5): verifies Case-A 100% closure, 394/508
   Case-B MBF closure (114 open LP survivors), and pinpoints the exact (4, 2, 1, 0) mask-count
   mismatch (1480 != 1412) in caseb_20261208 on 7:15,6:5.

100% Python 3 standard library + g++ C++17. Zero assert statements, zero ASCII-36 bytes,
0.0000 USD runtime cost.
"""

from __future__ import annotations

import argparse
import base64
from collections import Counter
from functools import lru_cache
import gc
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import subprocess
import time
from typing import Any, Sequence
import zlib

ROOT = Path(__file__).resolve().parent.parent
BUNDLE_PATH = ROOT / "data" / "zar14x20_w134_cmax8_lrat_bundle_20261208.json.xz"
W135_UNCOND_CERTS_PATH = ROOT / "data" / "zar14x20_w135_n8_eq0_certificates_20261208.json"
W135_STAGE3_CERTS_PATH = ROOT / "data" / "zarankiewicz_14x20_w135_upper134_n8le2_certificates.json"
W135_CASEB_CERTS_PATH = ROOT / "data" / "zar14x20_w135_n8_eq0_caseb_20261208_certificates.json"

W_TARGET = 134
GLOBAL_SIN_LB = 1152

S_IN_98 = {14: 38, 13: 57, 12: 98, 11: 83, 10: 79, 9: 75, 8: 69, 7: 62, 6: 57, 5: 48, 4: 42, 3: 39, 2: 38, 1: 19, 0: 0}
S_IN_96 = {14: 38, 13: 57, 12: 96, 11: 83, 10: 79, 9: 75, 8: 69, 7: 62, 6: 57, 5: 48, 4: 42, 3: 39, 2: 38, 1: 19, 0: 0}

S_OUT_72 = {14: 0, 13: 19, 12: 38, 11: 40, 10: 46, 9: 57, 8: 64, 7: 72, 6: 82, 5: 91, 4: 100, 3: 109, 2: 120, 1: 126, 0: 137}
S_OUT_74 = {14: 0, 13: 19, 12: 38, 11: 40, 10: 46, 9: 57, 8: 64, 7: 74, 6: 82, 5: 91, 4: 100, 3: 109, 2: 120, 1: 131, 0: 137}

Z_19_COMP_DP_UB = {10: 79, 11: 83, 12: 90}

ROWS_14X20_131 = (
    "00001011011001111000", "00110110000011110010", "01010001000110111100",
    "10010000010001011111", "01011100011011000100", "10100001001111010101",
    "01101010000101001110", "01111011110000010001", "10011010101100100011",
    "01000101110101100011", "10101100110010101100", "00110101011100001010",
    "01100000011000110110", "11000110101010011010",
)

H18_INNER_MASKS = (
    15, 51, 60, 85, 106, 150, 169, 195, 216,
    228, 282, 293, 326, 329, 368, 396, 401, 418,
)
H17_INNER_MASKS = (
    15, 51, 85, 102, 120, 154, 169, 180, 195,
    204, 284, 293, 298, 329, 338, 390, 401,
)

TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
PAIRS_14 = tuple((1 << a) | (1 << b) for a, b in itertools.combinations(range(14), 2))
C2_TAB = tuple(i * (i - 1) // 2 if i >= 2 else 0 for i in range(16))
C3_TAB = tuple(i * (i - 1) * (i - 2) // 6 if i >= 3 else 0 for i in range(16))

CPP17_SLICER_SRC = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static inline int popc(int x) { return __builtin_popcount(x); }

static vector<int> canon9(const vector<int>& cols) {
    int k = (int)cols.size();
    if (k == 0) return {};
    array<int, 9> sig{};
    for (int r = 0; r < 9; ++r) {
        int d4 = 0, d5 = 0;
        for (int c : cols) if ((c >> r) & 1) { if (popc(c) == 4) d4++; else d5++; }
        sig[r] = (d5 << 8) | d4;
    }
    array<int, 20> col_w{};
    for (int c = 0; c < k; ++c) {
        int cs = 0;
        for (int r2 = 0; r2 < 9; ++r2) if ((cols[c] >> r2) & 1) cs += sig[r2] * 131 + 7;
        col_w[c] = cs;
    }
    array<unsigned long long, 9> sig2{};
    array<int, 20> buf{};
    for (int r = 0; r < 9; ++r) {
        int nb = 0;
        for (int c = 0; c < k; ++c) if ((cols[c] >> r) & 1) buf[nb++] = col_w[c];
        sort(buf.begin(), buf.begin() + nb);
        unsigned int h = 2166136261u;
        for (int i = 0; i < nb; ++i) h = (h ^ (unsigned int)buf[i]) * 16777619u;
        sig2[r] = (((unsigned long long)(unsigned int)sig[r]) << 32) | (unsigned long long)h;
    }
    array<int, 9> ord{};
    array<int, 20> pm{}, best{}, tmp{};
    bool has_best = false;
    auto dfs_ir = [&](auto& self, int pos, int used_mask) -> void {
        if (pos == 9) {
            for (int c = 0; c < k; ++c) tmp[c] = pm[c];
            sort(tmp.begin(), tmp.begin() + k, [](int a, int b){
                int pa = popc(a), pb = popc(b);
                return pa != pb ? pa > pb : a < b;
            });
            if (!has_best || lexicographical_compare(tmp.begin(), tmp.begin() + k, best.begin(), best.begin() + k)) {
                for (int c = 0; c < k; ++c) best[c] = tmp[c];
                has_best = true;
            }
            return;
        }
        unsigned long long best_inv = 0;
        array<int, 9> cands{};
        int ncands = 0;
        for (int r = 0; r < 9; ++r) {
            if ((used_mask >> r) & 1) continue;
            array<int, 20> pbuf{};
            int np = 0;
            for (int c = 0; c < k; ++c) {
                if ((cols[c] >> r) & 1) pbuf[np++] = (pm[c] << 2) | (popc(cols[c]) - 4);
            }
            sort(pbuf.begin(), pbuf.begin() + np);
            unsigned int h = 2166136261u;
            for (int i = 0; i < np; ++i) h = (h ^ (unsigned int)(pbuf[i] + 17)) * 16777619u;
            unsigned long long inv = (sig2[r] ^ (((unsigned long long)h) * 0x9e3779b97f4a7c15ULL));
            // Use deterministic tuple comparison via (sig2[r], h) packed:
            unsigned long long key = (sig2[r] & 0xFFFFFFFF00000000ULL) | (unsigned long long)((unsigned int)(sig2[r]) ^ h);
            (void)inv;
            if (ncands == 0 || key > best_inv) {
                best_inv = key;
                cands[0] = r;
                ncands = 1;
            } else if (key == best_inv) {
                cands[ncands++] = r;
            }
        }
        int bit = 1 << pos;
        for (int ci = 0; ci < ncands; ++ci) {
            int r = cands[ci];
            ord[pos] = r;
            for (int c = 0; c < k; ++c) if ((cols[c] >> r) & 1) pm[c] |= bit;
            self(self, pos + 1, used_mask | (1 << r));
            for (int c = 0; c < k; ++c) pm[c] &= ~bit;
        }
    };
    dfs_ir(dfs_ir, 0, 0);
    return vector<int>(best.begin(), best.begin() + k);
}

static long read_vm_hwm_kb() {
    ifstream f("/proc/self/status");
    string line;
    while (getline(f, line)) {
        if (line.rfind("VmHWM:", 0) == 0) {
            long kb = 0;
            sscanf(line.c_str() + 6, "%ld", &kb);
            return kb;
        }
    }
    return -1;
}

int main() {
    // 0. Exact A(10, 6, 5) = 6 check (10-bit weight-6 masks, pairwise intersection <= 2)
    vector<int> cand10;
    for (int m = 0; m < 1024; ++m)
        if (popc(m) == 6 && m != 63 && popc(m & 63) <= 2) cand10.push_back(m);
    int n10 = (int)cand10.size();
    int max_a10_6 = 1;
    vector<int> cur10;
    auto bk10 = [&](auto& self, int start) -> void {
        if (1 + (int)cur10.size() > max_a10_6) max_a10_6 = 1 + (int)cur10.size();
        for (int i = start; i < n10; ++i) {
            bool ok = true;
            for (int u : cur10) if (popc(cand10[u] & cand10[i]) > 2) { ok = false; break; }
            if (ok) { cur10.push_back(i); self(self, i + 1); cur10.pop_back(); }
        }
    };
    bk10(bk10, 0);

    // 1. k5 = 3 max_k4
    set<vector<int>> c5_3;
    for (auto c2 : vector<vector<int>>{{31, 481}, {31, 227}})
        for (int m = 0; m < 512; ++m)
            if (popc(m) == 5 && popc(m & c2[0]) <= 2 && popc(m & c2[1]) <= 2)
                c5_3.insert(canon9({c2[0], c2[1], m}));
    int max_k4_3 = 0;
    for (auto& ct : c5_3) {
        vector<int> cand;
        for (int m = 0; m < 512; ++m)
            if (popc(m) == 4 && popc(m & ct[0]) <= 2 && popc(m & ct[1]) <= 2 && popc(m & ct[2]) <= 2)
                cand.push_back(m);
        int nc = (int)cand.size();
        vector<unsigned long long> adj(nc, 0);
        for (int i = 0; i < nc; ++i)
            for (int j = i + 1; j < nc; ++j)
                if (popc(cand[i] & cand[j]) <= 2) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
        auto bk = [&](auto& self, int d, unsigned long long P) -> void {
            if (d > max_k4_3) max_k4_3 = d;
            if (d + __builtin_popcountll(P) <= max_k4_3) return;
            while (P) {
                int v = __builtin_ctzll(P); P ^= (1ULL << v);
                self(self, d + 1, P & adj[v]);
            }
        };
        if (nc > 0) bk(bk, 0, (1ULL << nc) - 1);
    }

    // 2. k5 = 0, k4 in {16, 17, 18} via degree-8 row anchor
    vector<int> m4_r0;
    for (int m = 0; m < 512; ++m)
        if (popc(m) == 4 && (m & 1) && popc(m & 15) <= 2 && popc(m & 51) <= 2 && popc(m & 195) <= 2)
            m4_r0.push_back(m);
    set<vector<int>> anc8;
    vector<int> cur = {15, 51, 195};
    auto b8 = [&](auto& self, int idx) -> void {
        if ((int)cur.size() == 8) { anc8.insert(canon9(cur)); return; }
        if ((int)m4_r0.size() - idx < 8 - (int)cur.size()) return;
        for (int i = idx; i < (int)m4_r0.size(); ++i) {
            int m = m4_r0[i]; bool ok = true;
            for (int x : cur) if (popc(x & m) > 2) { ok = false; break; }
            if (ok) { cur.push_back(m); self(self, i + 1); cur.pop_back(); }
        }
    };
    b8(b8, 0);
    set<vector<int>> c0_16, c0_17, c0_18;
    for (auto& anc : anc8) {
        int r_anc = -1;
        for (int r = 0; r < 9; ++r) {
            int d = 0; for (int x : anc) if ((x >> r) & 1) d++;
            if (d == 8) { r_anc = r; break; }
        }
        vector<int> cand;
        for (int m = 0; m < 512; ++m) {
            if (popc(m) != 4 || ((m >> r_anc) & 1)) continue;
            bool ok = true; for (int x : anc) if (popc(x & m) > 2) { ok = false; break; }
            if (ok) cand.push_back(m);
        }
        int nc = (int)cand.size();
        vector<unsigned long long> adj(nc, 0);
        for (int i = 0; i < nc; ++i)
            for (int j = i + 1; j < nc; ++j)
                if (popc(cand[i] & cand[j]) <= 2) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
        vector<int> ext = anc;
        auto dfs = [&](auto& self, int d, unsigned long long P) -> void {
            if (8 + d == 16) c0_16.insert(canon9(ext));
            else if (8 + d == 17) c0_17.insert(canon9(ext));
            else if (8 + d == 18) c0_18.insert(canon9(ext));
            if (8 + d + __builtin_popcountll(P) < 16) return;
            while (P) {
                int v = __builtin_ctzll(P); P ^= (1ULL << v);
                ext.push_back(cand[v]); self(self, d + 1, P & adj[v]); ext.pop_back();
            }
        };
        dfs(dfs, 0, (1ULL << nc) - 1);
    }

    // 3. k5 = 2, k4 >= 11
    set<vector<int>> c2_11, c2_12, c2_13;
    for (auto c5 : vector<vector<int>>{{31, 481}, {31, 227}}) {
        vector<int> cand;
        for (int m = 0; m < 512; ++m)
            if (popc(m) == 4 && popc(m & c5[0]) <= 2 && popc(m & c5[1]) <= 2) cand.push_back(m);
        int nc = (int)cand.size();
        vector<unsigned long long> adj(nc, 0);
        for (int i = 0; i < nc; ++i)
            for (int j = i + 1; j < nc; ++j)
                if (popc(cand[i] & cand[j]) <= 2) { adj[i] |= (1ULL << j); adj[j] |= (1ULL << i); }
        vector<int> ext = c5;
        auto exp2 = [&](auto& self, int d, unsigned long long P) -> void {
            if (d == 11) c2_11.insert(canon9(ext));
            else if (d == 12) c2_12.insert(canon9(ext));
            else if (d >= 13) c2_13.insert(canon9(ext));
            int need = max(1, 11 - d);
            if (__builtin_popcountll(P) < need) return;
            array<pair<int,int>, 64> ord_v{};
            int nord = 0;
            unsigned long long rem = P; int cnum = 0;
            while (rem) {
                cnum++; unsigned long long av = rem;
                while (av) {
                    int v = __builtin_ctzll(av); unsigned long long bit = (1ULL << v);
                    rem ^= bit; av ^= bit; av &= ~adj[v]; ord_v[nord++] = {cnum, v};
                }
            }
            if (d + cnum < 11) return;
            for (int i = nord - 1; i >= 0; --i) {
                if (d + ord_v[i].first < 11) break;
                int v = ord_v[i].second; P ^= (1ULL << v);
                ext.push_back(cand[v]); self(self, d + 1, P & adj[v]); ext.pop_back();
            }
        };
        exp2(exp2, 0, (1ULL << nc) - 1);
    }

    vector<vector<int>> all_canon;
    for (auto& v : c0_18) all_canon.push_back(v);
    for (auto& v : c0_17) all_canon.push_back(v);
    for (auto& v : c0_16) all_canon.push_back(v);
    for (auto& v : c2_12) all_canon.push_back(v);
    for (auto& v : c2_11) all_canon.push_back(v);

    vector<vector<int>> in_canon;
    string in_line;
    while (getline(cin, in_line)) {
        istringstream iss(in_line);
        vector<int> v; int x;
        while (iss >> x) v.push_back(x);
        if (!v.empty()) in_canon.push_back(canon9(v));
    }
    long hwm_kb = read_vm_hwm_kb();
    auto print_vec2 = [](const vector<vector<int>>& vv) {
        printf("[");
        for (size_t i = 0; i < vv.size(); ++i) {
            if (i) printf(",");
            printf("[");
            for (size_t j = 0; j < vv[i].size(); ++j) {
                if (j) printf(",");
                printf("%d", vv[i][j]);
            }
            printf("]");
        }
        printf("]");
    };
    printf("{\"a10_8_6\":%d,\"max_k4_for_k5_3\":%d,\"anc8\":%zu,\"c0_18\":%zu,\"c0_17\":%zu,\"c0_16\":%zu,\"c2_13\":%zu,\"c2_12\":%zu,\"c2_11\":%zu,\"vm_hwm_kb\":%ld,\"canon9_cores\":",
           max_a10_6, max_k4_3, anc8.size(), c0_18.size(), c0_17.size(), c0_16.size(), c2_13.size(), c2_12.size(), c2_11.size(), hwm_kb);
    print_vec2(all_canon);
    printf(",\"input_canon9_cores\":");
    print_vec2(in_canon);
    printf("}\n");
    return 0;
}
'''


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0


def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0


def mir_int(u: int, alpha: int, val: int) -> int:
    return 0 if val <= 0 else (val // u) * (u - alpha) + max(0, (val % u) - alpha)


def pkey(p: dict[int, int]) -> str:
    return ",".join(f"{d}:{p[d]}" for d in sorted(p.keys(), reverse=True))


def parse_pk(pk: str) -> dict[int, int]:
    return {int(a): int(b) for a, b in (kv.split(":") for kv in pk.split(","))}


def max_tail_hits_per_row(tail: dict[int, int], rem_c2_budget: int) -> int:
    if rem_c2_budget < 0:
        return -1
    costs = sorted(c2(d - 1) for d, cnt in tail.items() for _ in range(cnt))
    acc, k = 0, 0
    for cst in costs:
        if acc + cst <= rem_c2_budget:
            acc += cst
            k += 1
        else:
            break
    return k


def enum_kst_profiles(rows: int, cols: int, weight: int) -> list[dict[int, int]]:
    cap_c3 = 2 * c3(rows)
    out: list[dict[int, int]] = []

    def rec(md: int, rk: int, rw: int, rt: int, acc: list[tuple[int, int]]) -> None:
        if rk == 0:
            if rw == 0:
                out.append(dict(acc))
            return
        if rw < 0 or rw > rk * md:
            return
        q, r = divmod(rw, rk)
        if r * c3(q + 1) + (rk - r) * c3(q) > rt:
            return
        for d in range(min(md, rw), -1, -1):
            t = c3(d)
            mc = rk if t == 0 else min(rk, rt // t)
            for cnt in range(1, mc + 1):
                nw, nk = rw - cnt * d, rk - cnt
                if nw < 0:
                    break
                if d == 0 and nk > 0:
                    continue
                if d > 0 and nw > nk * (d - 1):
                    continue
                rec(d - 1, nk, nw, rt - cnt * t, acc + [(d, cnt)])

    rec(rows, cols, weight, cap_c3, [])
    return out


@lru_cache(maxsize=None)
def _comp_dp_group(c0: int, d: int, cnt: int) -> list[tuple[tuple[int, int, int], int]]:
    d_out = 14 - c0
    max_tri_in = C3_TAB[c0]
    max_tri_out = 2 * C3_TAB[d_out]
    max_pair_a = C2_TAB[d_out] * 2 * c0
    b_opts = list(range(max(0, d - c0), min(d_out, d) + 1))
    g_map: dict[tuple[int, int, int], int] = {}
    for comb in itertools.combinations_with_replacement(b_opts, cnt):
        sb = sum(comb)
        nto = sum(C3_TAB[b] for b in comb)
        if nto > max_tri_out:
            continue
        npa = sum(C2_TAB[b] * (d - b) for b in comb)
        if npa > max_pair_a:
            continue
        nti = sum(C3_TAB[d - b] for b in comb)
        if nti > max_tri_in:
            continue
        key = (sb, npa, nto)
        prev = g_map.get(key)
        if prev is None or nti < prev:
            g_map[key] = nti
    return list(g_map.items())


def check_1col_comp_dp(p_dict: dict[int, int]) -> tuple[bool, list[tuple[int, int, int, int, int]]]:
    c0 = max(p_dict.keys())
    require(c0 in Z_19_COMP_DP_UB, f"Unsupported c_max {c0} for 1-col complement DP")
    d_out = 14 - c0
    min_sout = (W_TARGET - c0) - Z_19_COMP_DP_UB[c0]
    max_tri_in = C3_TAB[c0]
    max_tri_out = 2 * C3_TAB[d_out]
    max_pair_a = C2_TAB[d_out] * 2 * c0
    tail = dict(p_dict)
    tail[c0] -= 1
    if tail[c0] == 0:
        del tail[c0]
    if sum(cnt * min(d_out, d) for d, cnt in tail.items()) < min_sout:
        return False, []
    if sum(cnt * C3_TAB[max(0, d - d_out)] for d, cnt in tail.items()) > max_tri_in:
        return False, []
    groups = []
    for d in sorted(tail.keys(), reverse=True):
        g_items = _comp_dp_group(c0, d, tail[d])
        if not g_items:
            return False, []
        groups.append(g_items)
    dp: dict[tuple[int, int, int], int] = {(0, 0, 0): 0}
    for g_items in groups:
        ndp: dict[tuple[int, int, int], int] = {}
        for (s0, pa0, to0), ti0 in dp.items():
            for (sb, pa, to), ti in g_items:
                npa = pa0 + pa
                nto = to0 + to
                nti = ti0 + ti
                if npa <= max_pair_a and nto <= max_tri_out and nti <= max_tri_in:
                    key = (s0 + sb, npa, nto)
                    prev = ndp.get(key)
                    if prev is None or nti < prev:
                        ndp[key] = nti
        dp = ndp
        if not dp:
            return False, []
    feas = [(s0, W_TARGET - c0 - s0, pa0, to0, ti0) for (s0, pa0, to0), ti0 in dp.items() if s0 >= min_sout]
    return len(feas) > 0, feas


def verify_k33_free_matrix_cols(rows: int, cols_masks: Sequence[int]) -> None:
    for m in cols_masks:
        require(0 <= m < (1 << rows), "Column bitmask out of range")
    for a, b, c in itertools.combinations(range(len(cols_masks)), 3):
        require((cols_masks[a] & cols_masks[b] & cols_masks[c]).bit_count() <= 2, "K_{3,3} column-triple violation")


def canon9_py(cols: Sequence[int]) -> tuple[int, ...]:
    """Exact Python port of S_9-equivariant WL-2 canon9 in CPP17_SLICER_SRC."""
    sig = [0] * 9
    for r in range(9):
        d4 = sum(1 for c in cols if ((c >> r) & 1) and c.bit_count() == 4)
        d5 = sum(1 for c in cols if ((c >> r) & 1) and c.bit_count() == 5)
        sig[r] = (d5 << 8) | d4
    col_w = [sum(sig[r2] * 131 + 7 for r2 in range(9) if (c >> r2) & 1) for c in cols]
    sig2 = [0] * 9
    for r in range(9):
        cs_v = sorted(col_w[idx] for idx, c in enumerate(cols) if (c >> r) & 1)
        h = 2166136261
        for x in cs_v:
            h = ((h ^ (x & 0xFFFFFFFF)) * 16777619) & 0xFFFFFFFF
        sig2[r] = ((sig[r] & 0xFFFFFFFF) << 32) | h
    ord_r = sorted(range(9), key=lambda r: (-sig2[r], r))
    blks: list[list[int]] = []
    i = 0
    while i < 9:
        j = i
        while j < 9 and sig2[ord_r[j]] == sig2[ord_r[i]]:
            j += 1
        blks.append(sorted(ord_r[i:j]))
        i = j
    best: tuple[int, ...] | None = None
    for prod in itertools.product(*(itertools.permutations(b) for b in blks)):
        perm = [r for grp in prod for r in grp]
        mapped = tuple(
            sorted(
                (sum((1 << nr) for nr, r in enumerate(perm) if (m >> r) & 1) for m in cols),
                key=lambda x: (-x.bit_count(), x),
            )
        )
        if best is None or mapped < best:
            best = mapped
    require(best is not None, "Empty canon9_py permutation search")
    return best


def run_cpp17_slicer_under_25mb(extra_cores: Sequence[Sequence[int]] = ()) -> dict[str, Any]:
    cache_dir = Path.home() / ".cache" / "alplab_zar14x20"
    cache_dir.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256(CPP17_SLICER_SRC.encode("utf-8")).hexdigest()[:16]
    exe = cache_dir / f"zar134_core_slicer_fast_{h}"
    if not exe.is_file():
        src = cache_dir / f"zar134_core_slicer_fast_{h}.cpp"
        src.write_text(CPP17_SLICER_SRC, encoding="utf-8")
        subprocess.run(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
    stdin_txt = "\n".join(" ".join(str(x) for x in h) for h in extra_cores) + ("\n" if extra_cores else "")
    out = subprocess.run([str(exe)], input=stdin_txt, capture_output=True, text=True, check=True).stdout.strip()
    res = json.loads(out)
    require(res["a10_8_6"] == 2, f"Expected A(10,8,6)=2, got {res['a10_8_6']}")
    require(
        {
            k: res[k]
            for k in ("max_k4_for_k5_3", "anc8", "c0_18", "c0_17", "c0_16", "c2_13", "c2_12", "c2_11")
        }
        == {"max_k4_for_k5_3": 6, "anc8": 1, "c0_18": 1, "c0_17": 1, "c0_16": 7, "c2_13": 0, "c2_12": 1, "c2_11": 1},
        f"Unexpected 9-row core census: {res}",
    )
    require(0 < int(res["vm_hwm_kb"]) < 25 * 1024, f"Slicer VmHWM exceeded 25 MB: {res['vm_hwm_kb']} KB")
    require(len(res["canon9_cores"]) == 11, "Expected 11 canonical cores")
    return res


class CompactCNF:
    """Exact CNF encoder matching SimpleCNF (compact AMO for k<=2,n<=5 + Sinz sequential counter)."""

    def __init__(self) -> None:
        self.nv = 0
        self.clauses: list[tuple[int, ...]] = []

    def new(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, *lits: int) -> None:
        self.clauses.append(tuple(lits))

    def amo_compact(self, lits: Sequence[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self.add()
            return
        if k == 0:
            for x in lits:
                self.add(-x)
            return
        if k == 1:
            for i in range(n):
                for j in range(i + 1, n):
                    self.add(-lits[i], -lits[j])
            return
        if k == 2 and n <= 5:
            for i in range(n):
                for j in range(i + 1, n):
                    for m in range(j + 1, n):
                        self.add(-lits[i], -lits[j], -lits[m])
            return
        self.amo_sinz(lits, k)

    def amo_sinz(self, lits: Sequence[int], k: int) -> None:
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self.add()
            return
        if k == 0:
            for x in lits:
                self.add(-x)
            return
        s = [[self.new() for _ in range(k)] for _ in range(n - 1)]
        self.add(-lits[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n - 1):
            self.add(-lits[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-lits[i], -s[i - 1][k - 1])
        self.add(-lits[n - 1], -s[n - 2][k - 1])

    def alo_compact(self, lits: Sequence[int], k: int) -> None:
        self.amo_compact([-x for x in lits], len(lits) - k)

    def alo_sinz(self, lits: Sequence[int], k: int) -> None:
        self.amo_sinz([-x for x in lits], len(lits) - k)

    def lex_ge(self, u: Sequence[int], v: Sequence[int]) -> None:
        n = len(u)
        eq = [self.new() for _ in range(n)]
        self.add(u[0], -v[0])
        self.add(-eq[0], -u[0], v[0])
        self.add(-eq[0], u[0], -v[0])
        self.add(eq[0], u[0], v[0])
        self.add(eq[0], -u[0], -v[0])
        for i in range(1, n):
            self.add(-eq[i - 1], u[i], -v[i])
            if i < n - 1:
                self.add(-eq[i], eq[i - 1])
                self.add(-eq[i], -u[i], v[i])
                self.add(-eq[i], u[i], -v[i])
                self.add(eq[i], -eq[i - 1], u[i], v[i])
                self.add(eq[i], -eq[i - 1], -u[i], -v[i])

    def to_dimacs_bytes(self) -> bytes:
        lines = [f"p cnf {self.nv} {len(self.clauses)}"]
        lines.extend(" ".join(str(x) for x in c) + " 0" for c in self.clauses)
        return ("\n".join(lines) + "\n").encode("utf-8")


def build_z7x19_cnf(degs: Sequence[int]) -> CompactCNF:
    cnf = CompactCNF()
    x = [[cnf.new() for _ in range(19)] for _ in range(7)]
    for j, d in enumerate(degs):
        col = [x[r][j] for r in range(7)]
        cnf.alo_compact(col, d)
        cnf.amo_compact(col, d)
    for r in range(6):
        cnf.lex_ge(x[r], x[r + 1])
    for j in range(18):
        if degs[j] == degs[j + 1]:
            cnf.lex_ge([x[r][j] for r in range(7)], [x[r][j + 1] for r in range(7)])
    for r1, r2, r3 in itertools.combinations(range(7), 3):
        hits = [cnf.new() for _ in range(19)]
        for j in range(19):
            cnf.add(-x[r1][j], -x[r2][j], -x[r3][j], hits[j])
        cnf.amo_compact(hits, 2)
    return cnf


def build_pareto9_cnf(fixed5: Sequence[int], need4: int) -> CompactCNF:
    cnf = CompactCNF()
    m4 = [m for m in range(512) if m.bit_count() == 4 and all((m & f5).bit_count() <= 2 for f5 in fixed5)]
    v4 = {m: cnf.new() for m in m4}
    cnf.alo_sinz(list(v4.values()), need4)
    for a, b, c in itertools.combinations(range(9), 3):
        tri = (1 << a) | (1 << b) | (1 << c)
        if any((f5 & tri) == tri for f5 in fixed5):
            continue
        hits = [v4[m] for m in m4 if (m & tri) == tri]
        if len(hits) >= 2:
            cnf.amo_sinz(hits, 1)
    return cnf


def build_core_pure_outside5_cnf(H: Sequence[int], min_sb: int, n8_max: int) -> CompactCNF:
    k = len(H)
    cnf = CompactCNF()
    Y = [[cnf.new() for _ in range(k)] for _ in range(5)]
    for s in range(4):
        cnf.lex_ge(Y[s], Y[s + 1])
    if n8_max == 0:
        for j in range(k):
            cnf.amo_compact([Y[s][j] for s in range(5)], 7 - H[j].bit_count())
    else:
        ev = [cnf.new() for _ in range(k)]
        cnf.amo_compact(ev, 1)
        for j in range(k):
            cnf.amo_compact([Y[s][j] for s in range(5)] + [-ev[j]], 8 - H[j].bit_count())
    cnf.alo_compact([Y[s][j] for s in range(5) for j in range(k)], min_sb)
    for u in range(k):
        for v in range(u + 1, k):
            huv = H[u] & H[v]
            for w in range(v + 1, k):
                cap = 2 - (huv & H[w]).bit_count()
                if cap == 0:
                    for s in range(5):
                        cnf.add(-Y[s][u], -Y[s][v], -Y[s][w])
                else:
                    t = [cnf.new() for _ in range(5)]
                    for s in range(5):
                        cnf.add(-Y[s][u], -Y[s][v], -Y[s][w], t[s])
                    cnf.amo_compact(t, cap)
    return cnf


def build_slice_outside5_cnf(
    inner_masks: Sequence[int],
    col_outside_weights: Sequence[int] | None = None,
    min_total_outside_weight: int | None = None,
    row_lex_break: bool = False,
) -> CompactCNF:
    m = len(inner_masks)
    cnf = CompactCNF()
    y = [[cnf.new() for _ in range(m)] for _ in range(5)]
    if col_outside_weights is not None:
        require(len(col_outside_weights) == m, "col_outside_weights length mismatch")
        for j, b in enumerate(col_outside_weights):
            col = [y[r][j] for r in range(5)]
            cnf.alo_compact(col, b)
            cnf.amo_compact(col, b)
    if min_total_outside_weight is not None:
        cnf.alo_compact([y[r][j] for r in range(5) for j in range(m)], min_total_outside_weight)
    if row_lex_break:
        for r in range(4):
            cnf.lex_ge(y[r], y[r + 1])
    for u in range(m):
        for v in range(u + 1, m):
            huv = inner_masks[u] & inner_masks[v]
            for w in range(v + 1, m):
                cap = 2 - (huv & inner_masks[w]).bit_count()
                if cap < 0:
                    cnf.add()
                elif cap == 0:
                    for r in range(5):
                        cnf.add(-y[r][u], -y[r][v], -y[r][w])
                else:
                    t = [cnf.new() for _ in range(5)]
                    for r in range(5):
                        cnf.add(-y[r][u], -y[r][v], -y[r][w], t[r])
                    cnf.amo_compact(t, cap)
    return cnf


def verify_pure_rup_lrat(clauses: Sequence[tuple[int, ...]], lrat_txt: str) -> dict[str, Any]:
    """From-scratch unit-propagation Pure-RUP LRAT verifier enforcing RAT = 0 and derived_empty."""
    db: dict[int, tuple[int, ...]] = {i + 1: c for i, c in enumerate(clauses)}
    adds = 0
    dels = 0
    derived_empty = False
    for raw in lrat_txt.splitlines():
        ps = raw.split()
        if not ps or ps[0][0] == "c":
            continue
        if len(ps) >= 2 and ps[1] == "d":
            for tok in ps[2:]:
                cid = int(tok)
                if cid != 0:
                    db.pop(cid, None)
                    dels += 1
            continue
        nums = [int(x) for x in ps]
        try:
            z0 = nums.index(0, 1)
            z1 = nums.index(0, z0 + 1)
        except ValueError as exc:
            raise ValueError("Malformed LRAT line missing 0 delimiter") from exc
        cid = nums[0]
        lits = tuple(nums[1:z0])
        falsified = set(lits)
        conflict = False
        for i in range(z0 + 1, z1):
            h = nums[i]
            if h <= 0:
                raise ValueError("RAT step (negative hint) forbidden in Pure-RUP LRAT")
            cl = db.get(h)
            if cl is None:
                raise ValueError(f"LRAT references missing/deleted clause ID {h}")
            unit_lit = 0
            rem_cnt = 0
            for lit in cl:
                if lit not in falsified:
                    unit_lit = lit
                    rem_cnt += 1
                    if rem_cnt > 1:
                        raise ValueError(f"Non-unit hint clause {h} during Pure-RUP replay")
            if rem_cnt == 0:
                conflict = True
                break
            if -unit_lit in falsified:
                conflict = True
                break
            falsified.add(-unit_lit)
        if z1 != len(nums) - 1:
            for i in range(z0 + 1, z1):
                if nums[i] <= 0:
                    raise ValueError("RAT step forbidden")
            raise ValueError("Trailing tokens after Pure-RUP hint terminator (RAT forbidden)")
        if not conflict:
            raise ValueError(f"Pure-RUP step {cid} failed to reach conflict")
        db[cid] = lits
        adds += 1
        if not lits:
            derived_empty = True
    if not derived_empty:
        raise ValueError("Pure-RUP LRAT proof never derived the empty clause")
    return {"add_steps": adds, "del_steps": dels, "rat_steps": 0, "derived_empty": True}


_VENN_COLS_CACHE: dict[Any, list[tuple[int, ...]]] = {}
_CAND_IN_CACHE: dict[tuple[int, ...], list[int]] = {}


def enum_venn_cols_strict(
    tail: dict[int, int],
    fixed_degs: Sequence[int],
    cells: Sequence[tuple[int, int]],
    ap: dict[tuple[int, int], set[int]] | None = None,
) -> list[tuple[int, ...]]:
    allowed_t = tuple(sorted(tail.keys()))
    if not allowed_t:
        return []
    ap_key = tuple((k, tuple(sorted(v))) for k, v in sorted(ap.items())) if ap is not None else None
    ck = (tuple(fixed_degs), tuple(cells), allowed_t, ap_key)
    cached = _VENN_COLS_CACHE.get(ck)
    if cached is not None:
        return cached
    k = len(fixed_degs)
    nc = len(cells)
    allowed_set = set(allowed_t)
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    pair_cells = [
        [i for i, (m, _) in enumerate(cells) if ((m >> q1) & 1) and ((m >> q2) & 1)]
        for q1 in range(k)
        for q2 in range(q1 + 1, k)
    ]
    max_d, min_d = max(allowed_set), min(allowed_set)
    ubs = [min(sz, 2 if m.bit_count() >= 2 else sz) for m, sz in cells]
    rem_max = [0] * (nc + 1)
    for ii in range(nc - 1, -1, -1):
        rem_max[ii] = rem_max[ii + 1] + ubs[ii]
    cur = [0] * nc
    cols: list[tuple[int, ...]] = []

    def dfs(idx: int, s_cur: int) -> None:
        if s_cur > max_d or s_cur + rem_max[idx] < min_d:
            return
        if idx == nc:
            if s_cur not in allowed_set:
                return
            for pc in pair_cells:
                if sum(cur[i] for i in pc) > 2:
                    return
            if ap is not None:
                for q in range(k):
                    dq = fixed_degs[q]
                    key = (min(s_cur, dq), max(s_cur, dq))
                    if key in ap and sum(cur[i] for i in col_cells[q]) not in ap[key]:
                        return
            cols.append(tuple(cur))
            return
        for vv in range(min(ubs[idx], max_d - s_cur) + 1):
            cur[idx] = vv
            dfs(idx + 1, s_cur + vv)

    dfs(0, 0)
    if len(_VENN_COLS_CACHE) < 4096:
        _VENN_COLS_CACHE[ck] = cols
    return cols


def eval_venn_tag_strict(
    tag: Sequence[Any],
    cols: Sequence[tuple[int, ...]],
    degs: Sequence[int],
    tail: dict[int, int],
    fixed_degs: Sequence[int],
    cells: Sequence[tuple[int, int]],
    ov_fixed: Sequence[Sequence[int]],
    col_cells: Sequence[Sequence[int]],
    s_in_map: dict[int, int],
    s_out_map: dict[int, int],
) -> tuple[list[int], int]:
    """Evaluates a Venn MIR-Farkas inequality row with ALL 5 cell-column domain guards enforced."""
    k = len(fixed_degs)
    t0 = str(tag[0])
    if t0 in ("cnt", "cnt_ub"):
        dv = int(tag[1])
        return [1 if d == dv else 0 for d in degs], int(tail[dv])
    if t0 == "cnt_lb":
        dv = int(tag[1])
        return [-1 if d == dv else 0 for d in degs], -int(tail[dv])
    if t0 == "sin":
        const_inner = sum(ov_fixed[q1][q2] for q1 in range(k) for q2 in range(k) if q1 != q2)
        rem_sin_cap = sum(cv * s_in_map[dv] for dv, cv in tail.items())
        mb = [m.bit_count() for m, _ in cells]
        return [-sum(x[i] * mb[i] for i in range(len(cells))) for x in cols], -(GLOBAL_SIN_LB - rem_sin_cap - const_inner)
    if t0 == "s_in":
        q = int(tag[1])
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        return [sum(x[i] for i in cc_q) for x in cols], int(s_in_map[dq] - sum(ov_fixed[q][r] for r in range(k) if r != q))
    if t0 == "s_out":
        q = int(tag[1])
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        return [
            d - sum(x[i] for i in cc_q) for x, d in zip(cols, degs)
        ], int(s_out_map[dq] - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q))
    if t0 == "th":
        i = int(tag[1])
        mi, szi = cells[i]
        th = max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1))
        return [x[i] for x in cols], int(szi * th)
    if t0 == "c3":
        i = int(tag[1])
        mi, szi = cells[i]
        return [c3(x[i]) for x in cols], int((2 - mi.bit_count()) * c3(szi))
    if t0 == "c2c1":
        i, j = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        mj, szj = cells[j]
        return [c2(x[i]) * x[j] for x in cols], int((2 - (mi & mj).bit_count()) * c2(szi) * szj)
    if t0 == "c111":
        i, j, l = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        mj, szj = cells[j]
        ml, szl = cells[l]
        return [x[i] * x[j] * x[l] for x in cols], int((2 - (mi & mj & ml).bit_count()) * szi * szj * szl)
    if t0 == "sc1":
        i, um = int(tag[1]), int(tag[2])
        mi, szi = cells[i]
        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        if um == 1:
            return [x[i] * c2(d - 1) for x, d in zip(cols, degs)], int(szi * scap)
        al = scap % um
        return [x[i] * mir_int(um, al, c2(d - 1)) for x, d in zip(cols, degs)], int(szi * (scap // um) * (um - al))
    if t0 == "ic2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        if ((mi >> q) & 1) != 1:
            raise ValueError("Guard 1 violation: ic2 requires cell inside column q")
        cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [x[i] * c2(sum(x[ii] for ii in cc_q) - 1) for x in cols], int(szi * cc)
        al = cc % um
        return [x[i] * mir_int(um, al, c2(sum(x[ii] for ii in cc_q) - 1)) for x in cols], int(szi * (cc // um) * (um - al))
    if t0 == "oc2":
        i, q, um = int(tag[1]), int(tag[2]), int(tag[3])
        mi, szi = cells[i]
        dq = fixed_degs[q]
        cc_q = col_cells[q]
        if ((mi >> q) & 1) != 0:
            raise ValueError("Guard 2 violation: oc2 requires cell outside column q")
        cco = 2 * c2(14 - dq - 1) - sum(c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1))
        if um == 1:
            return [x[i] * c2((d - sum(x[ii] for ii in cc_q)) - 1) for x, d in zip(cols, degs)], int(szi * cco)
        al = cco % um
        return [
            x[i] * mir_int(um, al, c2((d - sum(x[ii] for ii in cc_q)) - 1)) for x, d in zip(cols, degs)
        ], int(szi * (cco // um) * (um - al))
    i1, i2 = int(tag[1]), int(tag[2])
    if i1 == i2:
        mij, munion, npairs = cells[i1][0], cells[i1][0], c2(cells[i1][1])
        wcol = [c2(x[i1]) for x in cols]
    else:
        mij = cells[i1][0] & cells[i2][0]
        munion = cells[i1][0] | cells[i2][0]
        npairs = cells[i1][1] * cells[i2][1]
        wcol = [x[i1] * x[i2] for x in cols]
    if t0 == "sc2_neg":
        return wcol, 0
    if t0 == "sc2":
        um = int(tag[3])
        scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
        if um == 1:
            return [wc * max(0, d - 2) for wc, d in zip(wcol, degs)], int(npairs * scap2)
        al = scap2 % um
        return [wc * mir_int(um, al, max(0, d - 2)) for wc, d in zip(wcol, degs)], int(npairs * (scap2 // um) * (um - al))
    q = int(tag[3])
    dq = fixed_degs[q]
    cc_q = col_cells[q]
    if t0 == "icm2":
        if ((mij >> q) & 1) != 1:
            raise ValueError("Guard 3 violation: icm2 requires both cells inside column q")
        cc = (dq - 2) - sum(max(0, ov_fixed[q][r] - 2) for r in range(k) if r != q and ((mij >> r) & 1))
        return [wc * max(0, sum(x[ii] for ii in cc_q) - 2) for wc, x in zip(wcol, cols)], int(npairs * cc)
    if t0 == "ocov":
        if ((mij >> q) & 1) != 1:
            raise ValueError("Guard 4 violation: ocov requires both cells inside column q")
        ccr = 2 * (14 - dq) - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q and ((mij >> r) & 1))
        return [wc * (d - sum(x[ii] for ii in cc_q)) for wc, x, d in zip(wcol, cols, degs)], int(npairs * ccr)
    if t0 == "ocm2":
        if ((munion >> q) & 1) != 0:
            raise ValueError("Guard 5 violation: ocm2 requires both cells outside column q")
        cco = 2 * (14 - dq - 2) - sum(max(0, (fixed_degs[r] - ov_fixed[q][r]) - 2) for r in range(k) if r != q and ((mij >> r) & 1))
        return [wc * max(0, (d - sum(x[ii] for ii in cc_q)) - 2) for wc, x, d in zip(wcol, cols, degs)], int(npairs * cco)
    raise ValueError(f"Unknown Venn tag {tag}")


def verify_single_venn_cert(
    p: dict[int, int],
    fixed_degs: Sequence[int],
    cells_raw: Sequence[Sequence[int]],
    cert: dict[str, Any],
    ap: dict[tuple[int, int], set[int]] | None = None,
    s_in_map: dict[int, int] = S_IN_98,
    s_out_map: dict[int, int] = S_OUT_72,
    w_target: int = W_TARGET,
) -> None:
    cells = [(int(m), int(s)) for m, s in cells_raw]
    require(sum(sz for _, sz in cells) == 14 and all(sz > 0 for _, sz in cells), "Invalid Venn partition of 14 rows")
    tail = dict(p)
    for d in fixed_degs:
        require(tail.get(d, 0) > 0, f"Fixed degree {d} absent from profile")
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    k = len(fixed_degs)
    for q in range(k):
        require(sum(sz for m, sz in cells if (m >> q) & 1) == fixed_degs[q], "Cell sizes do not sum to fixed degree")
    kind = cert["kind"]
    if kind == "empty":
        rsn = cert["reason"]
        if rsn[0] == "th_neg":
            mi = cells[int(rsn[1])][0]
            require(
                max_tail_hits_per_row(tail, 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)) < 0,
                "th_neg reason false",
            )
            return
        cols = enum_venn_cols_strict(tail, fixed_degs, cells, ap)
        if rsn[0] == "no_valid_cols":
            require(len(cols) == 0, "no_valid_cols reason false")
            return
        if rsn[0] == "missing_deg":
            dv = int(rsn[1])
            require(dv in tail and not any(sum(x) == dv for x in cols), "missing_deg reason false")
            return
        raise ValueError(f"Unknown empty reason {rsn}")

    cols = enum_venn_cols_strict(tail, fixed_degs, cells, ap)
    require(len(cols) > 0, "Farkas certificate supplied for empty Venn domain")
    degs = [sum(x) for x in cols]
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    ov_fixed = [
        [sum(sz for m, sz in cells if ((m >> q1) & 1) and ((m >> q2) & 1)) if q1 != q2 else 0 for q2 in range(k)]
        for q1 in range(k)
    ]
    lhs = [0] * len(cols)
    rhs_sum = 0
    for tag, wt in cert["terms"]:
        wi = int(wt)
        require(wi > 0, "Non-positive Farkas multiplier")
        rv, rh = eval_venn_tag_strict(tag, cols, degs, tail, fixed_degs, cells, ov_fixed, col_cells, s_in_map, s_out_map)
        for j in range(len(cols)):
            lhs[j] += wi * rv[j]
        rhs_sum += wi * rh

    if kind == "obj_farkas":
        scale = int(cert["scale"])
        require(scale > 0, "Non-positive obj_farkas scale")
        require(all(lhs[j] >= scale * degs[j] for j in range(len(cols))), "obj_farkas dual dominance failed")
        tot_rhs = scale * sum(fixed_degs) + rhs_sum
        require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < w_target * scale, "obj_farkas bound failed")
    elif kind in ("infeas_farkas", "farkas"):
        require(all(v >= 0 for v in lhs), "infeas_farkas dual non-negativity failed")
        require(rhs_sum == int(cert["rhs_num"]) and rhs_sum < 0, "infeas_farkas contradiction rhs >= 0")
    else:
        raise ValueError(f"Unknown Venn certificate kind {kind}")


def verify_turbo_pair_certs(
    pk: str,
    p: dict[int, int],
    pair_certs: dict[str, Any],
    s_in_map: dict[int, int] = S_IN_98,
    s_out_map: dict[int, int] = S_OUT_72,
) -> tuple[int, dict[tuple[int, int], set[int]]]:
    ds = sorted(p.keys())
    ap: dict[tuple[int, int], set[int]] = {}
    n_certs = 0
    for i, d1 in enumerate(ds):
        for d2 in ds[i:]:
            if d1 == d2 and p[d1] < 2:
                continue
            key = f"{d1}_{d2}"
            require(key in pair_certs, f"Missing pair_certs[{key}] on {pk}")
            pv = pair_certs[key]
            lo, hi = max(0, d1 + d2 - 14), min(d1, d2)
            allowed = [int(x) for x in pv["allowed"]]
            ref_dict = pv.get("refuted", pv.get("certs"))
            require(isinstance(ref_dict, dict), f"Missing refuted/certs map on {pk} {key}")
            ref_ovs = [int(x) for x in ref_dict.keys()]
            require(
                sorted(allowed + ref_ovs) == list(range(lo, hi + 1)) and not (set(allowed) & set(ref_ovs)),
                f"Overlap partition mismatch on {pk} {key}",
            )
            for ov_s, ct in ref_dict.items():
                ov = int(ov_s)
                cells = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
                verify_single_venn_cert(p, [d1, d2], cells, ct, None, s_in_map, s_out_map)
                n_certs += 1
            ap[(d1, d2)] = set(allowed)
    return n_certs, ap


def verify_turbo_tri_steps(
    pk: str,
    p: dict[int, int],
    ap: dict[tuple[int, int], set[int]],
    tri_steps: Sequence[dict[str, Any]],
    s_in_map: dict[int, int] = S_IN_98,
    s_out_map: dict[int, int] = S_OUT_72,
) -> tuple[int, bool]:
    n_certs = 0
    emptied = False
    for ts in tri_steps:
        d1, d2, d3 = [int(x) for x in ts["triple"]]
        need = Counter([d1, d2, d3])
        require(all(p.get(d, 0) >= cnt for d, cnt in need.items()), f"Invalid triple {[d1,d2,d3]} on {pk}")
        k12 = (min(d1, d2), max(d1, d2))
        k13 = (min(d1, d3), max(d1, d3))
        k23 = (min(d2, d3), max(d2, d3))
        cmap = {tuple(int(z) for z in item["params"]): item["cert"] for item in ts["refuted"]}
        s12, s13, s23 = set(), set(), set()
        used = 0
        for p12 in sorted(ap[k12]):
            for p13 in sorted(ap[k13]):
                if d2 == d3 and p12 < p13:
                    continue
                for p23 in sorted(ap[k23]):
                    if d1 == d2 and p13 < p23:
                        continue
                    for n111 in (0, 1, 2):
                        raw = [
                            (7, n111),
                            (3, p12 - n111),
                            (5, p13 - n111),
                            (1, d1 - p12 - p13 + n111),
                            (6, p23 - n111),
                            (2, d2 - p12 - p23 + n111),
                            (4, d3 - p13 - p23 + n111),
                            (0, 14 - (d1 + d2 + d3 - p12 - p13 - p23 + n111)),
                        ]
                        if any(s < 0 for _, s in raw):
                            continue
                        pt = (p12, p13, p23, n111)
                        if pt in cmap:
                            exp_cells = [(m, s) for m, s in raw if s > 0]
                            ct_cells = [(int(m), int(s)) for m, s in cmap[pt].get("cells", exp_cells)]
                            require(set(ct_cells) == set(exp_cells) and len(ct_cells) == len(exp_cells), f"Triple cell partition mismatch on {pk}")
                            verify_single_venn_cert(
                                p, [d1, d2, d3], ct_cells, cmap[pt], ap, s_in_map, s_out_map
                            )
                            n_certs += 1
                            used += 1
                        else:
                            s12.add(p12)
                            s13.add(p13)
                            s23.add(p23)
                            if d2 == d3:
                                s12.add(p13)
                                s13.add(p12)
                            if d1 == d2:
                                s13.add(p23)
                                s23.add(p13)
                            if d1 == d2 == d3:
                                for x in (p12, p13, p23):
                                    s12.add(x)
                                    s13.add(x)
                                    s23.add(x)
        require(used == len(cmap), f"Unused triple certificates on {pk} {[d1,d2,d3]}")
        n12 = ap[k12] & s12
        n13 = ap[k13] & s13
        n23 = ap[k23] & s23
        require(sorted(n12) == [int(x) for x in ts["new_12"]], f"new_12 mismatch on {pk}")
        require(sorted(n13) == [int(x) for x in ts["new_13"]], f"new_13 mismatch on {pk}")
        require(sorted(n23) == [int(x) for x in ts["new_23"]], f"new_23 mismatch on {pk}")
        ap[k12], ap[k13], ap[k23] = n12, n13, n23
        if not n12 or not n13 or not n23:
            emptied = True
            break
    return n_certs, emptied


def verify_stage123_profile(pk: str, rec: dict[str, Any]) -> int:
    p = parse_pk(pk)
    stg = rec["stage"]
    if stg == "stage1_1col":
        ct = rec["cert"]
        fd = [int(x) for x in ct["fixed_degs"]]
        require(len(fd) == 1, f"Expected 1-col fixed_degs on {pk}")
        d1 = fd[0]
        cells = [(m, s) for m, s in [(1, d1), (0, 14 - d1)] if s > 0]
        verify_single_venn_cert(p, [d1], cells, ct, None, S_IN_98, S_OUT_72)
        return 1
    if stg == "stage2_2col_empty_pair":
        d1, d2 = [int(x) for x in rec["pair"]]
        need = Counter([d1, d2])
        require(all(p.get(d, 0) >= cnt for d, cnt in need.items()), f"Invalid pair {[d1,d2]} on {pk}")
        lo, hi = max(0, d1 + d2 - 14), min(d1, d2)
        ov_certs = rec["ov_certs"]
        require(sorted(int(x) for x in ov_certs.keys()) == list(range(lo, hi + 1)), f"Incomplete ov_certs on {pk}")
        for ov_s, ct in ov_certs.items():
            ov = int(ov_s)
            cells = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
            verify_single_venn_cert(p, [d1, d2], cells, ct, None, S_IN_98, S_OUT_72)
        return len(ov_certs)
    if stg == "stage2_narrowed_1col":
        nc, ap = verify_turbo_pair_certs(pk, p, rec["pair_certs"], S_IN_98, S_OUT_72)
        ct = rec["final_1col"]
        fd = [int(x) for x in ct["fixed_degs"]]
        require(len(fd) == 1, f"Expected 1-col final_1col on {pk}")
        d0 = fd[0]
        cells = [(m, s) for m, s in [(1, d0), (0, 14 - d0)] if s > 0]
        verify_single_venn_cert(p, [d0], cells, ct, ap, S_IN_98, S_OUT_72)
        return nc + 1
    if stg == "stage3_3col_empty":
        nc, ap = verify_turbo_pair_certs(pk, p, rec["pair_certs"], S_IN_98, S_OUT_72)
        tc, emptied = verify_turbo_tri_steps(pk, p, ap, rec["tri_steps"], S_IN_98, S_OUT_72)
        require(emptied, f"Expected empty overlap domain after Stage-3 on {pk}")
        return nc + tc
    raise ValueError(f"Unsupported stage {stg} on {pk}")


def verify_core_prefix_mbf_node(
    p_no9: dict[int, int],
    ap: dict[tuple[int, int], set[int]],
    H: Sequence[int],
    fcols: Sequence[int],
    node: dict[str, Any],
) -> int:
    k = len(H)
    m_fix = len(fcols) - 1
    fdegs = [fc.bit_count() for fc in fcols]
    tail = dict(p_no9)
    kind = node["kind"]
    for dg in fdegs[1:]:
        if tail.get(dg, 0) <= 0:
            require(kind == "deg_exhausted" and int(node["deg"]) == dg, "deg_exhausted mismatch")
            return 1
        tail[dg] -= 1
        if tail[dg] == 0:
            del tail[dg]
    ap_f = dict(ap)
    for d in list(p_no9.keys()) + [9]:
        if (d, d) not in ap_f:
            ap_f[(d, d)] = set(range(d + 1))
    f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    if any(t > 2 for t in f_tri):
        require(kind == "fixed_k33", "fixed_k33 mismatch")
        return 1
    sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
    entries: list[tuple[int, int, int, int]] = []
    for q in range(m_fix, k):
        hq = H[q]
        aq = hq.bit_count()
        cnt_q = 0
        for B in range(32):
            b = B.bit_count()
            if m_fix == 0 and q == 0 and B != (1 << b) - 1:
                continue
            dg = aq + b
            if dg not in tail or aq not in ap_f[(min(dg, 9), max(dg, 9))]:
                continue
            m = hq | (B << 9)
            if any((m & fc).bit_count() not in ap_f[(min(dg, dq), max(dg, dq))] for fc, dq in zip(fcols, fdegs)):
                continue
            if any((m & fp).bit_count() > 2 for fp in f_pairs):
                continue
            if any((m & tr) == tr for tr in sat_tris):
                continue
            entries.append((m, dg, q, 1))
            cnt_q += 1
        if cnt_q == 0:
            require(kind == "empty_slot" and int(node["slot"]) == q, "empty_slot mismatch")
            return 1
    n_tail = 19 - k
    if n_tail > 0:
        ht = tuple(H); cand_in = _CAND_IN_CACHE.setdefault(ht, [A for A in range(512) if A.bit_count() <= 3 and all((A & hq).bit_count() <= 2 for hq in ht)])
        cnt_t = 0
        for A in cand_in:
            a = A.bit_count()
            for B in range(32):
                dg = a + B.bit_count()
                if dg not in tail or a not in ap_f[(min(dg, 9), max(dg, 9))]:
                    continue
                m = A | (B << 9)
                if any((m & fc).bit_count() not in ap_f[(min(dg, dq), max(dg, dq))] for fc, dq in zip(fcols, fdegs)):
                    continue
                if any((m & fp).bit_count() > 2 for fp in f_pairs):
                    continue
                if any((m & tr) == tr for tr in sat_tris):
                    continue
                ub = 1 if (a >= 3 or dg not in ap_f[(dg, dg)] or tail[dg] < 2 or n_tail < 2) else 2
                entries.append((m, dg, -1, ub))
                cnt_t += ub
        if cnt_t < n_tail:
            require(kind == "empty_tail", "empty_tail mismatch")
            return 1
    if kind == "insufficient_deg":
        dg = int(node["deg"])
        require(sum(e[3] for e in entries if e[1] == dg) < tail[dg], "insufficient_deg false")
        return 1

    require(kind == "box_farkas", f"Unexpected core MBF node kind {kind}")
    cert = node["cert"]
    n = len(entries)
    require(n == int(cert["n_vars"]), f"Core MBF n_vars mismatch: {n} != {cert['n_vars']}")
    masks = [e[0] for e in entries]
    degs = [e[1] for e in entries]
    slots = [e[2] for e in entries]
    ubs = [e[3] for e in entries]
    col_c = [0] * n
    rhs_sum = 0
    for tag, wt in cert["terms"]:
        wi = int(wt)
        require(wi > 0, "Non-positive Core Box-Farkas multiplier")
        op = str(tag[0])
        if op == "slot_ub":
            qv = int(tag[1])
            for j, s in enumerate(slots):
                if s == qv:
                    col_c[j] += wi
            rhs_sum += wi
        elif op == "slot_lb":
            qv = int(tag[1])
            for j, s in enumerate(slots):
                if s == qv:
                    col_c[j] -= wi
            rhs_sum -= wi
        elif op == "tail_ub":
            for j, s in enumerate(slots):
                if s == -1:
                    col_c[j] += wi
            rhs_sum += wi * n_tail
        elif op == "tail_lb":
            for j, s in enumerate(slots):
                if s == -1:
                    col_c[j] -= wi
            rhs_sum -= wi * n_tail
        elif op == "deg_ub":
            dv = int(tag[1])
            for j, dg in enumerate(degs):
                if dg == dv:
                    col_c[j] += wi
            rhs_sum += wi * tail[dv]
        elif op == "deg_lb":
            dv = int(tag[1])
            for j, dg in enumerate(degs):
                if dg == dv:
                    col_c[j] -= wi
            rhs_sum -= wi * tail[dv]
        elif op == "tri":
            ti = int(tag[1])
            tr = TRIPLES_14[ti]
            for j, m in enumerate(masks):
                if (m & tr) == tr:
                    col_c[j] += wi
            rhs_sum += wi * (2 - f_tri[ti])
        elif op == "r_th":
            r = int(tag[1])
            bit = 1 << r
            scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            th = max_tail_hits_per_row(tail, scap)
            for j, m in enumerate(masks):
                if m & bit:
                    col_c[j] += wi
            rhs_sum += wi * th
        elif op == "r_sc1":
            r, u = int(tag[1]), int(tag[2])
            bit = 1 << r
            scap = 156 - sum(c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            if u == 1:
                for j, (m, dg) in enumerate(zip(masks, degs)):
                    if m & bit:
                        col_c[j] += wi * c2(dg - 1)
                rhs_sum += wi * scap
            else:
                al = scap % u
                for j, (m, dg) in enumerate(zip(masks, degs)):
                    if m & bit:
                        col_c[j] += wi * mir_int(u, al, c2(dg - 1))
                rhs_sum += wi * (scap // u) * (u - al)
        elif op == "p_sc2":
            pi, u = int(tag[1]), int(tag[2])
            pr = PAIRS_14[pi]
            scap2 = 24 - sum(dq - 2 for fc, dq in zip(fcols, fdegs) if (fc & pr) == pr)
            if u == 1:
                for j, (m, dg) in enumerate(zip(masks, degs)):
                    if (m & pr) == pr:
                        col_c[j] += wi * max(0, dg - 2)
                rhs_sum += wi * scap2
            else:
                al = scap2 % u
                for j, (m, dg) in enumerate(zip(masks, degs)):
                    if (m & pr) == pr:
                        col_c[j] += wi * mir_int(u, al, max(0, dg - 2))
                rhs_sum += wi * (scap2 // u) * (u - al)
        elif op == "g_sin":
            rem_sin = sum(cnt * S_IN_96[dg] for dg, cnt in tail.items())
            const_in = sum((fcols[a] & fcols[b]).bit_count() for a in range(len(fcols)) for b in range(len(fcols)) if a != b)
            for j, m in enumerate(masks):
                col_c[j] -= wi * sum((m & fc).bit_count() for fc in fcols)
            rhs_sum -= wi * (GLOBAL_SIN_LB - rem_sin - const_in)
        else:
            raise ValueError(f"Unknown core MBF tag {tag}")
    tot_rhs = rhs_sum + sum(ubs[j] * max(0, -col_c[j]) for j in range(n))
    require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < 0, f"Core Box-Farkas verification failed: {tot_rhs}")
    return 1


def enum_expected_b01(
    p_no9: dict[int, int],
    ap: dict[tuple[int, int], set[int]],
    H: Sequence[int],
) -> list[tuple[int, int, int, int]]:
    a0, a1 = H[0].bit_count(), H[1].bit_count()
    out: list[tuple[int, int, int, int]] = []
    for b0 in range(6):
        d0 = a0 + b0
        if d0 not in p_no9 or a0 not in ap[(min(d0, 9), max(d0, 9))]:
            continue
        B0 = (1 << b0) - 1
        C1 = H[0] | (B0 << 9)
        for blo in range(b0 + 1):
            for bhi in range(5 - b0 + 1):
                d1 = a1 + blo + bhi
                if d1 not in p_no9 or a1 not in ap[(min(d1, 9), max(d1, 9))]:
                    continue
                if d0 == d1 and p_no9[d0] < 2:
                    continue
                B1 = ((1 << blo) - 1) | (((1 << bhi) - 1) << b0)
                C2 = H[1] | (B1 << 9)
                if (C1 & C2).bit_count() not in ap[(min(d0, d1), max(d0, d1))]:
                    continue
                out.append((B0, B1, C1, C2))
    return out


def compute_min_sb_by_k54(
    pk: str,
    p_no9: dict[int, int],
    ap: dict[tuple[int, int], set[int]],
    core_census: dict[str, Any],
) -> dict[tuple[int, int], int]:
    groups = []
    for d in sorted(p_no9.keys(), reverse=True):
        cnt = p_no9[d]
        allowed_a = sorted([a for a in ap[(min(d, 9), max(d, 9))] if d - 5 <= a <= d], reverse=True)
        g_opts = []
        for acc in itertools.combinations_with_replacement(allowed_a, cnt):
            dt_in = sum(C3_TAB[a] for a in acc)
            dt_out = sum(C3_TAB[d - a] for a in acc)
            if dt_in <= 84 and dt_out <= 20:
                g_opts.append(
                    (
                        acc,
                        sum(acc),
                        cnt * d - sum(acc),
                        dt_in,
                        dt_out,
                        sum(a * C2_TAB[d - a] for a in acc),
                        sum(C2_TAB[a] * (d - a) for a in acc),
                    )
                )
        groups.append((d, g_opts))

    min_sb_by_k54: dict[tuple[int, int], int] = {}
    for prod in itertools.product(*(g[1] for g in groups)):
        s_in = sum(x[1] for x in prod)
        s_out = sum(x[2] for x in prod)
        if 9 + s_in + s_out != W_TARGET:
            continue
        if sum(x[3] for x in prod) > 84 or sum(x[4] for x in prod) > 20:
            continue
        if sum(x[5] for x in prod) > 180 or sum(x[6] for x in prod) > 360:
            continue
        das = [(d, a) for (d, _), x in zip(groups, prod) for a in x[0]]
        cnt_a = Counter(a for _, a in das)
        require(all(a <= 5 for a in cnt_a), f"Unexpected inner weight a >= 6 on {pk}")
        k5, k4 = cnt_a[5], cnt_a[4]
        if k5 > 3:
            continue
        if k5 == 3 and k4 > int(core_census["max_k4_for_k5_3"]):
            continue
        if k5 == 2 and k4 > 12:
            continue
        if k5 == 1 and k4 > 13:
            continue
        if k5 == 0 and k4 > 18:
            continue
        sb_core = sum(d - a for d, a in das if a >= 4)
        min_sb_by_k54[(k5, k4)] = min(min_sb_by_k54.get((k5, k4), 999), sb_core)
    return min_sb_by_k54


def audit_w135_n8_eq0_status() -> dict[str, Any]:
    """Audits exact verification status of w = 135 n_8 = 0 (7:16,6:3,5:1 & 7:15,6:5)."""
    uncond_bytes = W135_UNCOND_CERTS_PATH.read_bytes()
    uncond_sha256 = hashlib.sha256(uncond_bytes).hexdigest()
    uncond_outer = json.loads(uncond_bytes.decode("utf-8"))
    uncond = json.loads(zlib.decompress(base64.b64decode(uncond_outer["zlib_b64"])).decode("utf-8")) if "zlib_b64" in uncond_outer else uncond_outer
    del uncond_bytes, uncond_outer

    s3_bytes = W135_STAGE3_CERTS_PATH.read_bytes()
    s3_sha256 = hashlib.sha256(s3_bytes).hexdigest()
    s3_outer = json.loads(s3_bytes.decode("utf-8"))
    s3_doc = json.loads(zlib.decompress(base64.b64decode(s3_outer["payload_zlib_b64"])).decode("utf-8")) if "payload_zlib_b64" in s3_outer else s3_outer
    del s3_bytes, s3_outer

    cb_bytes = W135_CASEB_CERTS_PATH.read_bytes()
    cb_outer_sha256 = hashlib.sha256(cb_bytes).hexdigest()
    cb_env = json.loads(cb_bytes.decode("utf-8"))
    cb_raw_lines = zlib.decompress(base64.b64decode(cb_env["payload_zlib_b64"])).decode("utf-8").splitlines()
    del cb_bytes
    cb_orbits254: list[list[int]] = []
    cb_orb0_by_pk: dict[str, dict[str, Any]] = {}
    for ln in cb_raw_lines:
        obj = json.loads(ln)
        if obj.get("rec") == "orbits254":
            cb_orbits254 = obj["orbits"]
        elif obj.get("rec") == "caseB" and obj.get("idx") == 0:
            cb_orb0_by_pk[obj["pk"]] = obj
    del cb_raw_lines

    aut_orders = [int(x) for x in uncond["caseB_top_col_aut_orders"]]
    require(aut_orders == [6, 24, 4], f"Unexpected S_7 3-block aut orders: {aut_orders}")
    require(int(uncond["caseB_total_orbits"]) == 254 and len(cb_orbits254) == 254, "Expected 254 Case-B orbits")

    masks_567 = [(m, m.bit_count()) for m in range(1 << 14) if m.bit_count() in (5, 6, 7)]
    prof_summaries: dict[str, Any] = {}
    tot_closed = 0
    tot_open = 0
    for pk in ("7:16,6:3,5:1", "7:15,6:5"):
        prec = uncond["profiles"][pk]
        require("CLOSED" in str(prec["caseA_ov77_eq_5_status"]), f"Case-A not closed on {pk}")
        cb_info = prec["caseB_ov77_le_4"]
        closed_b = int(cb_info["closed_mask5_farkas_count"])
        open_b = int(cb_info["open_lp_survivor_count"])
        require(closed_b + open_b == 254 and len(cb_info["orbits"]) == 254, f"Case-B orbit count != 254 on {pk}")
        tot_closed += closed_b
        tot_open += open_b

        s3_rec = s3_doc["profiles"][pk]
        surv3 = {tuple(int(x) for x in t) for t in s3_rec["surv3_params"]}
        ap_raw = {tuple(int(x) for x in k.split("_")): set(v) for k, v in s3_rec["ap"].items()}
        ap_b = dict(ap_raw)
        ap_b[(7, 7)] = {x for x in ap_b[(7, 7)] if x <= 4}

        fcols0 = [int(x) for x in cb_orbits254[0]]
        p_w135 = parse_pk(pk)
        tail = dict(p_w135)
        for fc in fcols0:
            dg = fc.bit_count()
            tail[dg] -= 1
            if tail[dg] == 0:
                del tail[dg]
        f_pairs = [fcols0[i] & fcols0[j] for i, j in itertools.combinations(range(5), 2)]
        f_tri = [sum(1 for fc in fcols0 if (fc & tr) == tr) for tr in TRIPLES_14]
        sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
        fset = set(fcols0)
        ov_pairs_5 = [(a, b, (fcols0[a] & fcols0[b]).bit_count(), fcols0[a] & fcols0[b]) for a, b in itertools.combinations(range(5), 2)]
        n_masks_true = 0
        n_masks_without_4210 = 0
        surv3_no_4210 = surv3 - {(4, 2, 1, 0)}
        for m, d in masks_567:
            if d not in tail:
                continue
            if m in fset and d not in ap_b.get((d, d), set()):
                continue
            if any((m & fc).bit_count() not in ap_b[(d, 7)] for fc in fcols0):
                continue
            if any((m & fp).bit_count() > 2 for fp in f_pairs):
                continue
            if any((m & tr) == tr for tr in sat_tris):
                continue
            ok_true = True
            ok_drop = True
            if d == 7:
                for a, b, ov_ab, fab in ov_pairs_5:
                    p13 = (fcols0[a] & m).bit_count()
                    p23 = (fcols0[b] & m).bit_count()
                    x, y, z = ov_ab, p13, p23
                    if x < y:
                        x, y = y, x
                    if y < z:
                        y, z = z, y
                    if x < y:
                        x, y = y, x
                    tup = (x, y, z, (fab & m).bit_count())
                    if tup not in surv3:
                        ok_true = False
                        ok_drop = False
                        break
                    if tup not in surv3_no_4210:
                        ok_drop = False
            if ok_true:
                n_masks_true += 1
            if ok_drop:
                n_masks_without_4210 += 1

        cb_orb0 = cb_orb0_by_pk[pk]
        recorded_n_masks = int(cb_orb0["cert"]["n_masks"])
        prof_summaries[pk] = {
            "case_a_ov5_status": "CLOSED_VERIFIED",
            "case_a_steps": len(prec["narrow_steps"]),
            "case_b_closed_mbf": closed_b,
            "case_b_open_lp_survivors": open_b,
            "stage3_surv3_count": len(surv3),
            "has_4_2_1_0_in_surv3": (4, 2, 1, 0) in surv3,
            "orbit0_true_mask_count": n_masks_true,
            "orbit0_drop_4210_mask_count": n_masks_without_4210,
            "caseb_20261208_recorded_orbit0_masks": recorded_n_masks,
            "caseb_20261208_mask_pool_valid": (n_masks_true == recorded_n_masks),
        }

    require(tot_closed == 394 and tot_open == 114, f"Expected 394/508 closed and 114 open, got {tot_closed}, {tot_open}")
    require(
        prof_summaries["7:16,6:3,5:1"]["caseb_20261208_mask_pool_valid"] is True
        and prof_summaries["7:15,6:5"]["orbit0_true_mask_count"] == 1480
        and prof_summaries["7:15,6:5"]["orbit0_drop_4210_mask_count"] == 1412
        and prof_summaries["7:15,6:5"]["caseb_20261208_recorded_orbit0_masks"] == 1412,
        "Unexpected w=135 n_8=0 diagnostic numbers",
    )
    del uncond, s3_doc, cb_env, cb_orbits254, cb_orb0_by_pk
    gc.collect()
    return {
        "unconditional_closure_achieved": False,
        "authoritative_status": "PARTIAL_CASE_A_100PCT_CASE_B_394_OF_508_CLOSED_114_OPEN",
        "top_3blk_aut_orders": aut_orders,
        "case_b_orbits_per_profile": 254,
        "case_b_total_orbits": 508,
        "case_b_verified_closed_mbf": tot_closed,
        "case_b_open_lp_survivors": tot_open,
        "caseb_20261208_defect_root_cause": (
            "data/zar14x20_w135_n8_eq0_caseb_20261208_certificates.json omitted surviving Stage-3 "
            "triple [4,2,1,0] on 7:15,6:5 without certificate, shrinking Orbit-0 mask pool from "
            "1480 to 1412 (68 degree-7 masks missing) and crashing tools/zar14x20_w135_n8_eq0_caseb_20261208.py."
        ),
        "files_audited": {
            "unconditional_certs_sha256": uncond_sha256,
            "stage3_n8le2_certs_sha256": s3_sha256,
            "caseb_certs_outer_sha256": cb_outer_sha256,
        },
        "profiles": prof_summaries,
    }


def verify_all(include_w135_audit: bool = True) -> dict[str, Any]:
    t0 = time.time()
    self_path = Path(__file__).resolve()
    self_bytes = self_path.read_bytes()
    require(36 not in self_bytes, "ASCII-36 forbidden in verifier source")
    self_sha256 = hashlib.sha256(self_bytes).hexdigest()

    profs_1857 = enum_kst_profiles(14, 20, W_TARGET)
    require(len(profs_1857) == 1857, f"Expected 1857 KST profiles, got {len(profs_1857)}")
    by_cmax = Counter(max(p.keys()) for p in profs_1857)
    require(dict(by_cmax) == {12: 3, 11: 119, 10: 500, 9: 822, 8: 402, 7: 11}, f"Unexpected c_max census: {by_cmax}")
    cmax_ge9_pks = {pkey(p) for p in profs_1857 if max(p.keys()) >= 9}
    cmax_le8_pks = {pkey(p) for p in profs_1857 if max(p.keys()) <= 8}
    require(len(cmax_ge9_pks) == 1444 and len(cmax_le8_pks) == 413, "1444 + 413 KST partition mismatch")

    q_r, r_r = divmod(W_TARGET, 14)
    require(2 * (r_r * c2(q_r + 1) + (14 - r_r) * c2(q_r)) == GLOBAL_SIN_LB, "GLOBAL_SIN_LB != 1152")

    w131_cols = [sum((1 << i) for i in range(14) if ROWS_14X20_131[i][j] == "1") for j in range(20)]
    require(sum(m.bit_count() for m in w131_cols) == 131, "w=131 witness weight mismatch")
    verify_k33_free_matrix_cols(14, w131_cols)

    xz_bytes = BUNDLE_PATH.read_bytes()
    require(len(xz_bytes) < 25 * 1024 * 1024, "Compressed bundle exceeds 25 MB")
    xz_sha256 = hashlib.sha256(xz_bytes).hexdigest()
    raw_bytes = lzma.decompress(xz_bytes)
    require(36 not in raw_bytes, "ASCII-36 forbidden in uncompressed bundle")
    raw_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    bundle = json.loads(raw_bytes.decode("utf-8"))
    raw_len = len(raw_bytes)
    xz_len = len(xz_bytes)
    del xz_bytes, raw_bytes

    slicer_res = run_cpp17_slicer_under_25mb(bundle["canonical_9row_cores_11"])
    comp_dp_elim = 0
    comp_dp_surv: list[tuple[str, list[tuple[int, int, int, int, int]]]] = []
    for p in profs_1857:
        if max(p.keys()) >= 10:
            ok, states = check_1col_comp_dp(p)
            if not ok:
                comp_dp_elim += 1
            else:
                comp_dp_surv.append((pkey(p), states))
    require(
        comp_dp_elim == 621
        and len(comp_dp_surv) == 1
        and comp_dp_surv[0] == ("10:1,7:11,6:7,5:1", [(45, 79, 119, 7, 120)]),
        f"Unexpected c_max>=10 complement DP result: elim={comp_dp_elim}, surv={comp_dp_surv}",
    )

    kst_7x19 = [tuple(d for d in sorted(p.keys(), reverse=True) for _ in range(p[d])) for p in enum_kst_profiles(7, 19, 73)]
    require(len(kst_7x19) == 3, f"Expected 3 KST profiles for 7x19 w=73, got {len(kst_7x19)}")
    z7_proofs = bundle["subbound_z7x19_le_72_lrat"]
    require(sorted(tuple(x["degs"]) for x in z7_proofs) == sorted(kst_7x19), "7x19 KST profile list mismatch")
    z7_rup_steps = 0
    for zp in z7_proofs:
        cnf7 = build_z7x19_cnf(zp["degs"])
        require(hashlib.sha256(cnf7.to_dimacs_bytes()).hexdigest() == zp["cnf_sha256"], f"CNF SHA mismatch on {zp['label']}")
        require(hashlib.sha256(zp["lrat_txt"].encode("utf-8")).hexdigest() == zp["lrat_sha256"], f"LRAT SHA mismatch on {zp['label']}")
        rep7 = verify_pure_rup_lrat(cnf7.clauses, zp["lrat_txt"])
        require(rep7["add_steps"] == int(zp["add_steps"]) and rep7["rat_steps"] == 0, "7x19 LRAT replay mismatch")
        z7_rup_steps += rep7["add_steps"]

    require(
        len([m for m in range(512) if m.bit_count() == 5 and all((m & f).bit_count() <= 2 for f in (31, 227, 364))]) == 0,
        "Expected 0 fourth weight-5 masks in 9 rows",
    )
    pareto_rup_steps = 0
    pareto_proofs = bundle["pareto_9row_k32_lrat"]
    require(len(pareto_proofs) == 4, "Expected 4 Pareto LRAT proofs")
    for pp in pareto_proofs:
        cnfp = build_pareto9_cnf(pp["fixed_w5"], int(pp["need_w4"]))
        require(hashlib.sha256(cnfp.to_dimacs_bytes()).hexdigest() == pp["dimacs_sha256"], f"Pareto CNF SHA mismatch on {pp['case_id']}")
        require(hashlib.sha256(pp["lrat_txt"].encode("utf-8")).hexdigest() == pp["lrat_sha256"], f"Pareto LRAT SHA mismatch on {pp['case_id']}")
        repp = verify_pure_rup_lrat(cnfp.clauses, pp["lrat_txt"])
        require(repp["add_steps"] == int(pp["add_steps"]) and repp["rat_steps"] == 0, "Pareto LRAT replay mismatch")
        pareto_rup_steps += repp["add_steps"]

    cores_11: list[list[int]] = [[int(x) for x in h] for h in bundle["canonical_9row_cores_11"]]
    require(len(cores_11) == 11, "Expected 11 canonical cores in bundle")
    for h in cores_11:
        for m in h:
            require(0 <= m < 512 and m.bit_count() in (4, 5), "Invalid 9-row core column weight")
        for i in range(len(h)):
            for j in range(i + 1, len(h)):
                require((h[i] & h[j]).bit_count() <= 2, "Inner K_{3,2} violation in 9-row core")
    bundle_c9_set = {tuple(int(x) for x in h) for h in slicer_res["input_canon9_cores"]}
    slicer_c9_set = {tuple(int(x) for x in h) for h in slicer_res["canon9_cores"]}
    require(len(bundle_c9_set) == 11 and bundle_c9_set == slicer_c9_set, "S_9 isomorphism mismatch between bundle cores and C++17 slicer")

    out5_verified: dict[int, dict[str, int]] = {}
    core_lrat_rup_steps = 0
    for cidx_s, pobj in sorted(bundle["core_pure_outside5_lrat_8"].items(), key=lambda kv: int(kv[0])):
        cidx = int(cidx_s)
        H = cores_11[cidx]
        require(H == [int(x) for x in pobj["H"]], f"Core {cidx} mask list mismatch")
        cnfc = build_core_pure_outside5_cnf(H, int(pobj["min_sb"]), int(pobj["n8_max"]))
        require(hashlib.sha256(cnfc.to_dimacs_bytes()).hexdigest() == pobj["cnf_sha256"], f"Core {cidx} CNF SHA mismatch")
        require(hashlib.sha256(pobj["lrat_txt"].encode("utf-8")).hexdigest() == pobj["lrat_sha256"], f"Core {cidx} LRAT SHA mismatch")
        repc = verify_pure_rup_lrat(cnfc.clauses, pobj["lrat_txt"])
        require(repc["add_steps"] == int(pobj["add_steps"]) and repc["rat_steps"] == 0, f"Core {cidx} LRAT replay mismatch")
        out5_verified[cidx] = {"min_sb": int(pobj["min_sb"]), "n8_max": int(pobj["n8_max"]), "add_steps": repc["add_steps"]}
        core_lrat_rup_steps += repc["add_steps"]
    require(sorted(out5_verified.keys()) == [0, 1, 2, 3, 5, 6, 7, 8], "Expected pure-outside5 LRATs for Cores 0,1,2,3,5,6,7,8")

    h17_obj = bundle["h17_perm_free_lrat"]
    require(tuple(h17_obj["H"]) == H17_INNER_MASKS, "H17 inner masks mismatch")
    cnf_h17 = build_slice_outside5_cnf(H17_INNER_MASKS, min_total_outside_weight=int(h17_obj["min_sb"]), row_lex_break=True)
    require(hashlib.sha256(cnf_h17.to_dimacs_bytes()).hexdigest() == h17_obj["cnf_sha256"], "H17 CNF SHA mismatch")
    require(hashlib.sha256(h17_obj["lrat_txt"].encode("utf-8")).hexdigest() == h17_obj["lrat_sha256"], "H17 LRAT SHA mismatch")
    rep_h17 = verify_pure_rup_lrat(cnf_h17.clauses, h17_obj["lrat_txt"])
    require(rep_h17["add_steps"] == int(h17_obj["add_steps"]), "H17 LRAT step mismatch")
    h17_rup_steps = rep_h17["add_steps"]

    h18_slice_rup_steps = 0
    require(len(bundle["h18_concrete_5_lrat"]) == 5, "Expected 5 H18 slice LRAT proofs")
    for sl in bundle["h18_concrete_5_lrat"]:
        cnf_s = build_slice_outside5_cnf(H18_INNER_MASKS, col_outside_weights=[int(x) for x in sl["col_outside_weights"]])
        require(hashlib.sha256(cnf_s.to_dimacs_bytes()).hexdigest() == sl["cnf_sha256"], f"H18 slice CNF SHA mismatch on {sl['label']}")
        require(hashlib.sha256(sl["lrat_txt"].encode("utf-8")).hexdigest() == sl["lrat_sha256"], f"H18 slice LRAT SHA mismatch on {sl['label']}")
        rep_s = verify_pure_rup_lrat(cnf_s.clauses, sl["lrat_txt"])
        require(rep_s["add_steps"] == int(sl["add_steps"]), "H18 slice LRAT step mismatch")
        h18_slice_rup_steps += rep_s["add_steps"]

    sat_wits = bundle["sat_submatrix_witnesses_4_9_10"]
    require(sorted(int(k) for k in sat_wits.keys()) == [4, 9, 10], "Expected SAT submatrix witnesses for Cores 4, 9, 10")
    sat_summary: dict[str, Any] = {}
    for cidx_s, wrec in sorted(sat_wits.items(), key=lambda kv: int(kv[0])):
        cidx = int(cidx_s)
        H = cores_11[cidx]
        cols14 = [int(x) for x in wrec["cols_14bit"]]
        out_b = [int(x) for x in wrec["outside5_masks"]]
        require(cols14[0] == 511 and len(cols14) == len(H) + 1, f"Invalid Core {cidx} witness shape")
        for j, (hj, bj) in enumerate(zip(H, out_b)):
            require(0 <= bj < 32 and cols14[j + 1] == (hj | (bj << 9)), f"Core {cidx} witness projection mismatch")
            require(cols14[j + 1].bit_count() <= 7, f"Core {cidx} witness exceeds degree 7")
        for a, b in itertools.combinations(range(1, len(cols14)), 2):
            require((cols14[a] & cols14[b]).bit_count() <= 4, f"Core {cidx} witness exceeds ov<=4")
        verify_k33_free_matrix_cols(14, cols14)
        sb_val = sum(x.bit_count() for x in out_b)
        require(sb_val >= int(wrec["min_sb_tested"]), f"Core {cidx} witness below min_sb")
        sat_summary[cidx_s] = {"shape": [14, len(cols14)], "achieved_sb": sb_val, "max_col_deg_after_9": max(c.bit_count() for c in cols14[1:])}

    venn_1439 = bundle["venn_stage123_profiles_1439"]
    require(len(venn_1439) == 1439, f"Expected 1439 Stage-1/2/3 Venn profiles, got {len(venn_1439)}")
    stage_counts: Counter[str] = Counter()
    tot_venn_certs = 0
    verified_pks: set[str] = set()
    for pk, rec in venn_1439.items():
        require(pk in cmax_ge9_pks, f"Unexpected non-cmax>=9 profile {pk}")
        tot_venn_certs += verify_stage123_profile(pk, rec)
        stage_counts[rec["stage"]] += 1
        verified_pks.add(pk)

    out_perms_s2s3 = [p01 + p234 for p01 in itertools.permutations((0, 1)) for p234 in itertools.permutations((2, 3, 4))]

    def canon_b_seq(b_seq: tuple[int, ...]) -> tuple[int, ...]:
        return min(tuple(sum((1 << nr) for nr, r in enumerate(op) if (b >> r) & 1) for b in b_seq) for op in out_perms_s2s3)

    core_indices_by_k54 = {
        (0, 18): [0],
        (0, 17): [1],
        (0, 16): [2, 3, 4, 5, 6, 7, 8],
        (2, 12): [9],
        (2, 11): [10],
    }
    tot_core_mbf_leaves = 0
    core_profile_details: dict[str, Any] = {}
    for pk, crec in sorted(bundle["core_closed_profiles_6"].items()):
        require(pk in cmax_ge9_pks, f"Unexpected core profile {pk}")
        p = parse_pk(pk)
        p_no9 = dict(p)
        del p_no9[9]
        n8_actual = p_no9.get(8, 0)
        if crec["mode"] == "stage3_venn_to_core01_lrat":
            nc2, ap = verify_turbo_pair_certs(pk, p, crec["pair_certs"], S_IN_98, S_OUT_72)
            nc3, emptied = verify_turbo_tri_steps(pk, p, ap, crec["tri_steps"], S_IN_98, S_OUT_72)
            require(not emptied, f"Expected surviving narrowed ap on {pk}")
            tot_venn_certs += nc2 + nc3
            core_mbf_map: dict[str, Any] = {}
        elif crec["mode"] == "saat17_core":
            vrec = crec["venn"]
            require(vrec["stage"] == "stage2_ap", f"Expected stage2_ap on {pk}")
            nc2, ap = verify_turbo_pair_certs(pk, p, vrec["pair_certs"], S_IN_96, S_OUT_74)
            require(not vrec.get("tri_steps"), f"Unexpected tri_steps in saat17_core {pk}")
            tot_venn_certs += nc2
            core_mbf_map = crec["core_mbf"]
        else:
            raise ValueError(f"Unknown core closure mode {crec['mode']}")

        min_sb_map = compute_min_sb_by_k54(pk, p_no9, ap, slicer_res)
        require(len(min_sb_map) > 0, f"Expected non-empty (k_5,k_4) frontier on {pk}")
        lrat_cores_used: list[int] = []
        mbf_cores_used: dict[int, int] = {}
        for k54, min_sb_req in sorted(min_sb_map.items()):
            require(k54 in core_indices_by_k54, f"Uncovered (k_5, k_4) = {k54} on {pk}")
            for cidx in core_indices_by_k54[k54]:
                if cidx in out5_verified:
                    ov = out5_verified[cidx]
                    require(
                        min_sb_req >= ov["min_sb"] and n8_actual <= ov["n8_max"],
                        f"LRAT threshold mismatch on {pk} Core {cidx}: req=({min_sb_req},{n8_actual}) vs ({ov['min_sb']},{ov['n8_max']})",
                    )
                    lrat_cores_used.append(cidx)
                else:
                    cm_rec = core_mbf_map[str(cidx)]
                    H = cores_11[cidx]
                    mode = cm_rec["mode"]
                    leaves = 0
                    if mode == "root_mbf":
                        leaves += verify_core_prefix_mbf_node(p_no9, ap, H, [511], cm_rec["node"])
                    elif mode == "b01_mbf":
                        exp = enum_expected_b01(p_no9, ap, H)
                        got = [(int(b["B0"]), int(b["B1"])) for b in cm_rec["branches"]]
                        require(got == [(x[0], x[1]) for x in exp], f"b01 branch mismatch on {pk} Core {cidx}")
                        for (_, _, col1, col2), br in zip(exp, cm_rec["branches"]):
                            leaves += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2], br["node"])
                    elif mode == "b012_mbf":
                        exp = enum_expected_b01(p_no9, ap, H)
                        got = [(int(b["B0"]), int(b["B1"])) for b in cm_rec["branches"]]
                        require(got == [(x[0], x[1]) for x in exp], f"b012 branch mismatch on {pk} Core {cidx}")
                        for (_, _, col1, col2), br in zip(exp, cm_rec["branches"]):
                            if "node" in br:
                                leaves += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2], br["node"])
                            else:
                                exp_b2 = []
                                for B2 in range(32):
                                    col3 = H[2] | (B2 << 9)
                                    d2 = col3.bit_count()
                                    if d2 not in p_no9 or H[2].bit_count() not in ap[(min(d2, 9), max(d2, 9))]:
                                        continue
                                    if any(
                                        (col3 & fc).bit_count() not in ap[(min(d2, fc.bit_count()), max(d2, fc.bit_count()))]
                                        for fc in (511, col1, col2)
                                    ):
                                        continue
                                    exp_b2.append((B2, col3))
                                require([int(s["B2"]) for s in br["sub3"]] == [x[0] for x in exp_b2], "sub3 B2 coverage mismatch")
                                for (_, col3), sb in zip(exp_b2, br["sub3"]):
                                    leaves += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2, col3], sb["node"])
                    elif mode == "b01_plus_s2s3_tree":
                        exp = enum_expected_b01(p_no9, ap, H)
                        got = [(int(b["B0"]), int(b["B1"])) for b in cm_rec["branches"]]
                        require(got == [(x[0], x[1]) for x in exp], f"b01_s2s3 branch mismatch on {pk}")
                        for (B0, B1, col1, col2), br in zip(exp, cm_rec["branches"]):
                            if "node" in br:
                                leaves += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2], br["node"])
                            else:
                                require((B0, B1) == (3, 3), "S2xS3 tree requires B0=3, B1=3")
                                cur_seqs = {(3, 3)}
                                for lvl in br["s2s3_levels"]:
                                    depth = int(lvl["depth"])
                                    nxt_orbs = set()
                                    for seq in sorted(cur_seqs):
                                        fcs = [511] + [H[i] | (seq[i] << 9) for i in range(depth)]
                                        for B in range(32):
                                            Cm = H[depth] | (B << 9)
                                            dm = Cm.bit_count()
                                            if dm not in p_no9 or H[depth].bit_count() not in ap[(min(dm, 9), max(dm, 9))]:
                                                continue
                                            if any(
                                                (Cm & fc).bit_count() not in ap[(min(dm, fc.bit_count()), max(dm, fc.bit_count()))]
                                                for fc in fcs
                                            ):
                                                continue
                                            nxt_orbs.add(canon_b_seq(seq + (B,)))
                                    killed_seqs = {tuple(int(x) for x in k["seq"]) for k in lvl["killed"]}
                                    surv_seqs = {tuple(int(x) for x in s) for s in lvl["surviving"]}
                                    require(
                                        nxt_orbs == (killed_seqs | surv_seqs) and not (killed_seqs & surv_seqs),
                                        "S2xS3 level partition mismatch",
                                    )
                                    for krec in lvl["killed"]:
                                        cseq = tuple(int(x) for x in krec["seq"])
                                        fcs = [511] + [H[i] | (cseq[i] << 9) for i in range(depth + 1)]
                                        leaves += verify_core_prefix_mbf_node(p_no9, ap, H, fcs, krec["node"])
                                    cur_seqs = surv_seqs
                                require(len(cur_seqs) == 0, "S2xS3 tree left surviving branches")
                    else:
                        raise ValueError(f"Unknown core_mbf mode {mode}")
                    tot_core_mbf_leaves += leaves
                    mbf_cores_used[cidx] = leaves
        core_profile_details[pk] = {
            "feasible_k5_k4_min_sb": {f"{k[0]}_{k[1]}": v for k, v in sorted(min_sb_map.items())},
            "pure_rup_lrat_cores": lrat_cores_used,
            "tail_coupled_mbf_cores_leaves": {str(k): v for k, v in sorted(mbf_cores_used.items())},
        }
        verified_pks.add(pk)

    require(verified_pks == cmax_ge9_pks, f"Incomplete c_max>=9 coverage: {len(verified_pks)} / 1444")
    del bundle
    _VENN_COLS_CACHE.clear()
    gc.collect()

    w135_audit = audit_w135_n8_eq0_status() if include_w135_audit else None

    total_lrat_proofs = 3 + 4 + 8 + 1 + 5
    total_rup_steps = z7_rup_steps + pareto_rup_steps + core_lrat_rup_steps + h17_rup_steps + h18_slice_rup_steps

    report: dict[str, Any] = {
        "task": "KONU-4_OZEL_DIREKTIF_MADDE_3_ZAR14X20_W134_CMAX8_AND_W135_N8EQ0",
        "date": "2026-12-08",
        "status": "PASS_W134_UNCONDITIONAL_CMAX_LE_8_VERIFIED_AND_W135_N8EQ0_AUDITED",
        "elapsed_s": round(time.time() - t0, 3),
        "verifier": {
            "path": str(self_path.relative_to(ROOT)),
            "bytes": len(self_bytes),
            "sha256": self_sha256,
        },
        "bundle": {
            "path": str(BUNDLE_PATH.relative_to(ROOT)),
            "xz_bytes": xz_len,
            "xz_under_25mb": xz_len < 25 * 1024 * 1024,
            "xz_sha256": xz_sha256,
            "uncompressed_bytes": raw_len,
            "uncompressed_sha256": raw_sha256,
        },
        "w134_cmax_le_8_closure": {
            "total_kst_profiles": 1857,
            "kst_by_cmax": {str(k): by_cmax[k] for k in sorted(by_cmax.keys(), reverse=True)},
            "cmax_ge_9_total": 1444,
            "cmax_ge_9_verified_closed": len(verified_pks),
            "cmax_ge_9_open": 0,
            "remaining_cmax_le_8_profiles": len(cmax_le8_pks),
            "unconditional_cmax_le_8_proved": True,
            "cmax_ge_10_dual_comp_dp": {
                "eliminated_1col_dp": comp_dp_elim,
                "unique_boundary_profile": "10:1,7:11,6:7,5:1",
                "unique_boundary_state": [45, 79, 119, 7, 120],
                "a10_8_6_exact": slicer_res["a10_8_6"],
            },
            "cpp17_9row_core_slicer": {
                "vm_hwm_kb": slicer_res["vm_hwm_kb"],
                "under_25mb": slicer_res["vm_hwm_kb"] < 25 * 1024,
                "max_k4_for_k5_3": slicer_res["max_k4_for_k5_3"],
                "canonical_cores_verified_s9_isomorphic": 11,
                "counts_by_k5_k4": {
                    "0_18": slicer_res["c0_18"],
                    "0_17": slicer_res["c0_17"],
                    "0_16": slicer_res["c0_16"],
                    "2_13": slicer_res["c2_13"],
                    "2_12": slicer_res["c2_12"],
                    "2_11": slicer_res["c2_11"],
                },
            },
            "venn_stage123_counts": dict(stage_counts),
            "strict_5guard_venn_certs_verified": tot_venn_certs,
            "core_prefix_mbf_leaves_verified": tot_core_mbf_leaves,
            "pure_rup_lrat_summary": {
                "total_proofs_reconstructed_and_replayed": total_lrat_proofs,
                "total_rup_add_steps": total_rup_steps,
                "total_rat_steps": 0,
                "subbound_z7x19_le_72_proofs": 3,
                "subbound_z7x19_le_72_rup_steps": z7_rup_steps,
                "pareto_9row_k32_proofs": 4,
                "pareto_9row_k32_rup_steps": pareto_rup_steps,
                "canonical_cores_pure_outside5_proofs": 8,
                "canonical_cores_pure_outside5_rup_steps": core_lrat_rup_steps,
                "universal_h17_perm_free_rup_steps": h17_rup_steps,
                "concrete_h18_5_slices_rup_steps": h18_slice_rup_steps,
            },
            "cores_4_9_10_submatrix_sat_witnesses": sat_summary,
            "core_closed_cmax9_profiles": core_profile_details,
        },
        "w135_n8_eq_0_audit": w135_audit,
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
    }
    out_txt = json.dumps(report, indent=2)
    require(chr(36) not in out_txt, "ASCII-36 forbidden in JSON output")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent Zarankiewicz 14x20 w=134 c_max<=8 LRAT & Venn/MBF Verifier")
    ap.add_argument("--skip-w135-audit", action="store_true", help="Skip w=135 n_8=0 status audit")
    args = ap.parse_args()
    rep = verify_all(include_w135_audit=not args.skip_w135_audit)
    print(json.dumps(rep, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
