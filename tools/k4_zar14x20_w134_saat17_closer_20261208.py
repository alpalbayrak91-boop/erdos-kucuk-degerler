#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Zarankiewicz 14x20 w = 134 Saat 17 Reproducible Frontier Closer & Verifier (2026-12-08).

Task: FLEX-202612081244-13D0EF (z(14, 20; 3, 3) <= 133 frontier).
Independently verifies 21 newly certified profile closures on 14x20 w = 134 using
100% exact integer arithmetic (Venn MIR-Farkas + Mask-Box Farkas) and step-by-step
unit-propagation Pure-RUP LRAT replay (RAT = 0, derived_empty = True):
  - Group A (5/5 remaining c_max = 9 profiles): proves UNCONDITIONAL c_max <= 8
    across all 1,857 KST profiles of 14x20 w = 134 (1,039 / 1,039 c_max >= 9 closed).
  - Group B (10 brand-new c_max = 8, n_8 = 6, n_7 in {4, 5, 6, 7} profiles): closes
    10/12 previously open n_8 = 6 profiles via Stage-2 Venn MIR-Farkas + Non-Hadamard
    Orbits 1..5 LRAT + Hadamard Orbit-0 / 7363 MBF + 5461 GL(3,2) Pure-RUP LRAT.
  - Group C (6 c_max = 8 audit-gap profiles from k4_zar14x20_w134_upper133_audit.py):
    supplies non-sampled exact integer Venn MIR-Farkas / S_7 / ORB0 MBF certificates.

Reduces the 100%-certified zero-sampling 14x20 w = 134 open frontier from 109
(upper133_audit) / 102 (after 7 n_8 = 7 slice_lrat closures) to 81 open profiles
(c_max >= 9: 0, c_max = 8: 71, c_max = 7: 10).

Zero ASCII-36 bytes. Runtime cost: 0.0000 USD.
"""

from __future__ import annotations

import base64
from collections import Counter
import hashlib
import itertools
import json
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import zlib
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import tools.k4_zar14x20_w134_cmax9_closer_and_audit_fix as cm9  # noqa: E402
import tools.k4_zar14x20_w134_upper133_audit as aud  # noqa: E402
import tools.zar14x20_w134_n8eq6_nonhadamard_lrat_20261208 as nh6  # noqa: E402
import tools.zar14x20_w134_slice_lrat_20261208 as sl7  # noqa: E402
import tools.zar14x20_w134_upper133_frontier_20261208 as fr  # noqa: E402
import tools.zar14x20_w135_open19_closer_20261207 as cl  # noqa: E402

BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_saat17_bundle_20261208.json.xz"
UPPER133_BUNDLE_PATH = ROOT / "data" / "k4_zar14x20_w134_upper133_bundle_20261208.json"

TRIPLES_14 = tuple((1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(14), 3))
PAIRS_14 = tuple((1 << a) | (1 << b) for a, b in itertools.combinations(range(14), 2))
C2 = tuple(i * (i - 1) // 2 if i >= 2 else 0 for i in range(15))
C3 = tuple(i * (i - 1) * (i - 2) // 6 if i >= 3 else 0 for i in range(15))

ORB0 = [255, 3855, 4080, 13107, 13260, 15420]

CMAX9_NEW5 = (
    "9:1,8:1,7:11,6:5,5:2",
    "9:1,8:1,7:9,6:9",
    "9:1,7:13,6:4,5:2",
    "9:1,7:12,6:6,5:1",
    "9:1,7:11,6:8",
)

CMAX8_N8EQ6_NEW10 = (
    "8:6,7:7,6:3,5:3,4:1",
    "8:6,7:7,6:2,5:5",
    "8:6,7:6,6:6,4:2",
    "8:6,7:6,6:5,5:2,4:1",
    "8:6,7:6,6:4,5:4",
    "8:6,7:5,6:8,3:1",
    "8:6,7:5,6:7,5:1,4:1",
    "8:6,7:5,6:6,5:3",
    "8:6,7:4,6:9,4:1",
    "8:6,7:4,6:8,5:2",
)

CMAX8_AUDIT_GAP6 = (
    "8:8,6:10,5:2",
    "8:6,7:8,5:6",
    "8:2,7:15,6:1,5:1,2:1",
    "8:2,7:15,6:1,4:1,3:1",
    "8:2,7:14,6:3,2:1",
    "8:1,7:17,4:1,3:1",
)

CPP17_CORE_AND_S7_VERIFIER = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <set>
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
    array<long long, 9> sig2{};
    for (int r = 0; r < 9; ++r) {
        long long s = ((long long)sig[r]) << 32;
        vector<int> cs_v;
        for (int c : cols) if ((c >> r) & 1) {
            int cs = 0;
            for (int r2 = 0; r2 < 9; ++r2) if ((c >> r2) & 1) cs += sig[r2] * 131 + 7;
            cs_v.push_back(cs);
        }
        sort(cs_v.begin(), cs_v.end());
        unsigned int h = 2166136261u;
        for (int x : cs_v) h = (h ^ (unsigned int)x) * 16777619u;
        sig2[r] = s | (long long)h;
    }
    array<int, 9> ord = {0,1,2,3,4,5,6,7,8};
    sort(ord.begin(), ord.end(), [&](int a, int b){ return sig2[a] != sig2[b] ? sig2[a] > sig2[b] : a < b; });
    vector<pair<int,int>> blks;
    for (int i = 0; i < 9; ) {
        int j = i;
        while (j < 9 && sig2[ord[j]] == sig2[ord[i]]) j++;
        blks.push_back({i, j});
        i = j;
    }
    vector<int> best, tmp(k);
    auto rec = [&](auto& self, int bi) -> void {
        if (bi == (int)blks.size()) {
            for (int c = 0; c < k; ++c) {
                int m = cols[c], nm = 0;
                for (int nr = 0; nr < 9; ++nr) if ((m >> ord[nr]) & 1) nm |= (1 << nr);
                tmp[c] = nm;
            }
            sort(tmp.begin(), tmp.end(), [](int a, int b){
                int pa = popc(a), pb = popc(b);
                return pa != pb ? pa > pb : a < b;
            });
            if (best.empty() || tmp < best) best = tmp;
            return;
        }
        auto [l, r] = blks[bi];
        sort(ord.begin() + l, ord.begin() + r);
        do { self(self, bi + 1); } while (next_permutation(ord.begin() + l, ord.begin() + r));
    };
    rec(rec, 0);
    return best;
}

int main() {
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
            vector<pair<int,int>> ord_v;
            unsigned long long rem = P; int cnum = 0;
            while (rem) {
                cnum++; unsigned long long av = rem;
                while (av) {
                    int v = __builtin_ctzll(av); unsigned long long bit = (1ULL << v);
                    rem ^= bit; av ^= bit; av &= ~adj[v]; ord_v.push_back({cnum, v});
                }
            }
            if (d + cnum < 11) return;
            for (int i = (int)ord_v.size() - 1; i >= 0; --i) {
                if (d + ord_v[i].first < 11) break;
                int v = ord_v[i].second; P ^= (1ULL << v);
                ext.push_back(cand[v]); self(self, d + 1, P & adj[v]); ext.pop_back();
            }
        };
        exp2(exp2, 0, (1ULL << nc) - 1);
    }
    printf("{\"max_k4_for_k5_3\":%d,\"anc8\":%zu,\"c0_18\":%zu,\"c0_17\":%zu,\"c0_16\":%zu,\"c2_13\":%zu,\"c2_12\":%zu,\"c2_11\":%zu}\n",
           max_k4_3, anc8.size(), c0_18.size(), c0_17.size(), c0_16.size(), c2_13.size(), c2_12.size(), c2_11.size());
    return 0;
}
'''


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def run_cpp17_core_census() -> dict[str, int]:
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "cores.cpp"
        exe = Path(td) / "cores"
        src.write_text(CPP17_CORE_AND_S7_VERIFIER, encoding="utf-8")
        subprocess.run(["g++", "-O1", "-std=c++17", str(src), "-o", str(exe)], check=True)
        out = subprocess.check_output([str(exe)], text=True).strip()
    res = json.loads(out)
    require(
        res == {"max_k4_for_k5_3": 6, "anc8": 1, "c0_18": 1, "c0_17": 1, "c0_16": 7, "c2_13": 0, "c2_12": 1, "c2_11": 1},
        f"Unexpected 9-row core census: {res}",
    )
    return res


def build_pure_outside5_cnf(H: list[int], min_sb: int, n8_max: int) -> cm9.SimpleCNF:
    k = len(H)
    cnf = cm9.SimpleCNF()
    Y = [[cnf.new() for _ in range(k)] for _ in range(5)]
    for s in range(4):
        cnf.lex_ge(Y[s], Y[s + 1])
    if n8_max == 0:
        for j in range(k):
            cnf.amo([Y[s][j] for s in range(5)], 7 - H[j].bit_count())
    else:
        ev = [cnf.new() for _ in range(k)]
        cnf.amo(ev, 1)
        for j in range(k):
            cnf.amo([Y[s][j] for s in range(5)] + [-ev[j]], 8 - H[j].bit_count())
    cnf.alo([Y[s][j] for s in range(5) for j in range(k)], min_sb)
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
                    cnf.amo(t, cap)
    return cnf


def verify_venn_record_stdlib(pk: str, venn_rec: dict[str, Any]) -> tuple[int, dict[tuple[int, int], set[int]] | None]:
    p = fr.parse_pk(pk)
    stg = venn_rec["stage"]
    if stg == "stage1_1col":
        d1 = int(venn_rec["d1"])
        cells = [(m, s) for m, s in [(1, d1), (0, 14 - d1)] if s > 0]
        fr.verify_venn_farkas_cert_stdlib(p, [d1], cells, venn_rec["cert"])
        return 1, None

    ds = sorted(p.keys())
    ap: dict[tuple[int, int], set[int]] = {}
    n_certs = 0
    pcerts = venn_rec["pair_certs"]
    for i, d1 in enumerate(ds):
        for d2 in ds[i:]:
            if d1 == d2 and p[d1] < 2:
                continue
            key = f"{d1}_{d2}"
            pv = pcerts[key]
            lo, hi = max(0, d1 + d2 - 14), min(d1, d2)
            allowed = [int(x) for x in pv["allowed"]]
            cert_ovs = [int(x) for x in pv["certs"].keys()]
            require(
                sorted(allowed + cert_ovs) == list(range(lo, hi + 1)) and not (set(allowed) & set(cert_ovs)),
                f"Stage-2 overlap partition mismatch on {pk} {key}",
            )
            for ov_s, ct in pv["certs"].items():
                ov = int(ov_s)
                cells = [(m, s) for m, s in [(3, ov), (1, d1 - ov), (2, d2 - ov), (0, 14 - d1 - d2 + ov)] if s > 0]
                fr.verify_venn_farkas_cert_stdlib(p, [d1, d2], cells, ct)
                n_certs += 1
            ap[(d1, d2)] = set(allowed)
            if stg == "stage2_empty_pair" and [d1, d2] == venn_rec["pair"]:
                require(len(allowed) == 0, f"Expected empty allowed set on {pk} {key}")
                return n_certs, None
    require(stg == "stage2_ap", f"Unexpected Venn stage {stg} on {pk}")
    for ts in venn_rec.get("tri_steps", []):
        d1, d2, d3 = [int(x) for x in ts["triple"]]
        require(d1 == 8 and d2 == 8, f"Unexpected tri_step triple on {pk}")
        cmap = {tuple(int(z) for z in it["params"]): it["cert"] for it in ts["certs"]}
        if d3 == 8:
            surv_88: set[int] = set()
            for p12 in sorted(ap[(8, 8)]):
                for p13 in sorted(ap[(8, 8)]):
                    if p12 < p13:
                        continue
                    for p23 in sorted(ap[(8, 8)]):
                        if p13 < p23:
                            continue
                        for n111 in (0, 1, 2):
                            raw = [
                                (7, n111), (3, p12 - n111), (5, p13 - n111), (1, 8 - p12 - p13 + n111),
                                (6, p23 - n111), (2, 8 - p12 - p23 + n111), (4, 8 - p13 - p23 + n111),
                                (0, 14 - (24 - p12 - p13 - p23 + n111)),
                            ]
                            if any(s < 0 for _, s in raw):
                                continue
                            pt = (p12, p13, p23, n111)
                            if pt in cmap:
                                fr.verify_venn_farkas_cert_stdlib(p, [8, 8, 8], [(m, s) for m, s in raw if s > 0], cmap[pt], ap)
                                n_certs += 1
                            else:
                                surv_88.update((p12, p13, p23))
            require(sorted(surv_88) == [int(x) for x in ts["new_allowed"]], f"[8,8,8] narrowing mismatch on {pk}")
            ap[(8, 8)] = surv_88
        else:
            require(ap.get((8, 8)) == {4}, f"Expected 8_8={{4}} before [8,8,{d3}] on {pk}")
            k13 = (min(d3, 8), 8)
            surv_d3: set[int] = set()
            for p13 in sorted(ap[k13]):
                for p23 in sorted(ap[k13]):
                    if p13 < p23:
                        continue
                    for n111 in (0, 1, 2):
                        raw = [
                            (7, n111), (3, 4 - n111), (5, p13 - n111), (1, 8 - 4 - p13 + n111),
                            (6, p23 - n111), (2, 8 - 4 - p23 + n111), (4, d3 - p13 - p23 + n111),
                            (0, 14 - (16 + d3 - 4 - p13 - p23 + n111)),
                        ]
                        if any(s < 0 for _, s in raw):
                            continue
                        pt = (4, p13, p23, n111)
                        if pt in cmap:
                            fr.verify_venn_farkas_cert_stdlib(p, [8, 8, d3], [(m, s) for m, s in raw if s > 0], cmap[pt], ap)
                            n_certs += 1
                        else:
                            surv_d3.add(p13)
                            surv_d3.add(p23)
            require(sorted(surv_d3) == [int(x) for x in ts["new_allowed"]], f"[8,8,{d3}] narrowing mismatch on {pk}")
            ap[k13] = surv_d3
    return n_certs, ap


def verify_core_prefix_mbf_node(p_no9: dict[int, int], ap: dict[tuple[int, int], set[int]], H: list[int], fcols: list[int], node: dict[str, Any]) -> int:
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
    entries = []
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
        cand_in = [A for A in range(512) if A.bit_count() <= 3 and all((A & hq).bit_count() <= 2 for hq in H)]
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
        require(wi > 0, "Non-positive Box-Farkas multiplier")
        op = tag[0]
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
            scap = 156 - sum(fr.c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            th = fr.max_tail_hits_per_row(tail, scap)
            for j, m in enumerate(masks):
                if m & bit:
                    col_c[j] += wi
            rhs_sum += wi * th
        elif op == "r_sc1":
            r, u = int(tag[1]), int(tag[2])
            bit = 1 << r
            scap = 156 - sum(fr.c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            if u == 1:
                for j, (m, dg) in enumerate(zip(masks, degs)):
                    if m & bit:
                        col_c[j] += wi * fr.c2(dg - 1)
                rhs_sum += wi * scap
            else:
                al = scap % u
                for j, (m, dg) in enumerate(zip(masks, degs)):
                    if m & bit:
                        col_c[j] += wi * fr.mir_int(u, al, fr.c2(dg - 1))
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
                        col_c[j] += wi * fr.mir_int(u, al, max(0, dg - 2))
                rhs_sum += wi * (scap2 // u) * (u - al)
        elif op == "g_sin":
            rem_sin = sum(cnt * fr.S_IN[dg] for dg, cnt in tail.items())
            const_in = sum((fcols[a] & fcols[b]).bit_count() for a in range(len(fcols)) for b in range(len(fcols)) if a != b)
            for j, m in enumerate(masks):
                col_c[j] -= wi * sum((m & fc).bit_count() for fc in fcols)
            rhs_sum -= wi * (fr.GLOBAL_SIN_LB - rem_sin - const_in)
        else:
            raise RuntimeError(f"Unknown core MBF tag {tag}")
    tot_rhs = rhs_sum + sum(ubs[j] * max(0, -col_c[j]) for j in range(n))
    require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < 0, f"Core Box-Farkas verification failed: {tot_rhs}")
    return 1


def verify_general_mbf_node(p: dict[int, int], ap: dict[tuple[int, int], set[int]], fcols: list[int], node: dict[str, Any]) -> int:
    ap_f = dict(ap)
    for d in p:
        if (d, d) not in ap_f:
            ap_f[(d, d)] = set(range(d + 1))
    fdegs = [fc.bit_count() for fc in fcols]
    tail = dict(p)
    for dg in fdegs:
        tail[dg] -= 1
        if tail[dg] == 0:
            del tail[dg]
    f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
    f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
    fcounts = Counter(fcols)
    sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
    keep, ubs = [], []
    for m in range(1 << 14):
        d = m.bit_count()
        if d not in tail:
            continue
        fc_cnt = fcounts.get(m, 0)
        if fc_cnt > 0 and d not in ap_f[(d, d)]:
            continue
        if fc_cnt >= 2:
            continue
        if any((m & fc).bit_count() not in ap_f[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
            continue
        if any((m & fp).bit_count() > 2 for fp in f_pairs):
            continue
        if any((m & tr) == tr for tr in sat_tris):
            continue
        ub = 1 if (fc_cnt > 0 or tail[d] == 1 or d not in ap_f[(d, d)]) else 2
        keep.append(m)
        ubs.append(ub)
    kind = node["kind"]
    if kind == "insufficient_deg":
        dg = int(node["deg"])
        require(sum(ub for m, ub in zip(keep, ubs) if m.bit_count() == dg) < tail[dg], "insufficient_deg false")
        return 1
    require(kind == "box_farkas", f"Unexpected general MBF kind {kind}")
    cert = node["cert"]
    n = len(keep)
    require(n == int(cert["n_vars"]), f"General MBF n_vars mismatch: {n} != {cert['n_vars']}")
    degs = [m.bit_count() for m in keep]
    col_c = [0] * n
    rhs_sum = 0
    for tag, wt in cert["terms"]:
        wi = int(wt)
        require(wi > 0, "Non-positive general MBF weight")
        op = tag[0]
        if op == "deg_ub":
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
            for j, m in enumerate(keep):
                if (m & tr) == tr:
                    col_c[j] += wi
            rhs_sum += wi * (2 - f_tri[ti])
        elif op == "r_sc1":
            r, u = int(tag[1]), int(tag[2])
            bit = 1 << r
            scap = 156 - sum(fr.c2(dq - 1) for fc, dq in zip(fcols, fdegs) if (fc & bit))
            if u == 1:
                for j, (m, dg) in enumerate(zip(keep, degs)):
                    if m & bit:
                        col_c[j] += wi * fr.c2(dg - 1)
                rhs_sum += wi * scap
            else:
                al = scap % u
                for j, (m, dg) in enumerate(zip(keep, degs)):
                    if m & bit:
                        col_c[j] += wi * fr.mir_int(u, al, fr.c2(dg - 1))
                rhs_sum += wi * (scap // u) * (u - al)
        elif op == "p_sc2":
            pi = int(tag[1])
            pr = PAIRS_14[pi]
            scap2 = 24 - sum(dq - 2 for fc, dq in zip(fcols, fdegs) if (fc & pr) == pr)
            for j, (m, dg) in enumerate(zip(keep, degs)):
                if (m & pr) == pr:
                    col_c[j] += wi * max(0, dg - 2)
            rhs_sum += wi * scap2
        elif op == "g_sin":
            rem_sin = sum(cnt * fr.S_IN[dg] for dg, cnt in tail.items())
            const_in = sum((fcols[a] & fcols[b]).bit_count() for a in range(len(fcols)) for b in range(len(fcols)) if a != b)
            for j, m in enumerate(keep):
                col_c[j] -= wi * sum((m & fc).bit_count() for fc in fcols)
            rhs_sum -= wi * (fr.GLOBAL_SIN_LB - rem_sin - const_in)
        else:
            raise RuntimeError(f"Unknown general MBF tag {tag}")
    tot_rhs = rhs_sum + sum(ubs[j] * max(0, -col_c[j]) for j in range(n))
    require(tot_rhs == int(cert["rhs_num"]) and tot_rhs < 0, f"General MBF rhs check failed: {tot_rhs}")
    return 1


def enum_Expected_b01(p_no9: dict[int, int], ap: dict[tuple[int, int], set[int]], H: list[int]) -> list[tuple[int, int, int, int]]:
    a0, a1 = H[0].bit_count(), H[1].bit_count()
    out = []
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


def verify_all_saat17() -> dict[str, Any]:
    t0 = time.time()
    self_path = Path(__file__).resolve()
    self_bytes = self_path.read_bytes()
    require(36 not in self_bytes, "ASCII-36 forbidden in verifier source")
    self_sha256 = hashlib.sha256(self_bytes).hexdigest()

    bundle_xz_bytes = BUNDLE_PATH.read_bytes()
    bundle_xz_sha256 = hashlib.sha256(bundle_xz_bytes).hexdigest()
    raw_bundle_bytes = lzma.decompress(bundle_xz_bytes)
    require(36 not in raw_bundle_bytes, "ASCII-36 forbidden in uncompressed bundle")
    raw_bundle_sha256 = hashlib.sha256(raw_bundle_bytes).hexdigest()
    bundle = json.loads(raw_bundle_bytes.decode("utf-8"))

    # 1. Baseline KST space + upper133_audit + slice_lrat + n8eq6_nonhadamard_lrat reconciliation
    kst_all = aud.enumerate_kst_profiles(14, 20, 134)
    require(len(kst_all) == 1857, "Expected 1857 KST profiles")
    kst_pk_set = {aud.fmt_profile(p) for p in kst_all}

    up_env = json.loads(UPPER133_BUNDLE_PATH.read_bytes().decode("utf-8"))
    up_inner = json.loads(zlib.decompress(base64.b64decode(up_env["zlib_b64"])).decode("utf-8"))
    cores_11 = [[int(x) for x in k.split()] for k in up_inner["aut_H"].keys()]
    require(len(cores_11) == 11, "Expected 11 canonical 9-row {5,4}-cores")
    for h in cores_11:
        for m in h:
            require(m.bit_count() in (4, 5), "Invalid core edge weight")
        for i in range(len(h)):
            for j in range(i + 1, len(h)):
                require((h[i] & h[j]).bit_count() <= 2, "Inner K_{3,2} violation in canonical core")

    open_aud_lp = {aud.fmt_profile(tuple(x)) for x in up_inner["farkas_14x20_w134"]["open"]}
    lrat_aud_closed3 = {
        aud.fmt_profile((9,) + (7,) * 13 + (6,) * 5 + (4,)),
        aud.fmt_profile((9, 8, 8) + (7,) * 7 + (6,) * 10),
        aud.fmt_profile((9, 8) + (7,) * 10 + (6,) * 7 + (5,)),
    }
    open_109 = open_aud_lp - lrat_aud_closed3
    require(len(open_109) == 109, f"Expected 109 open in upper133_audit, got {len(open_109)}")

    sl7_rep = sl7.verify_all_slice_lrat(run_slicer=True, verify_lrat=False)
    s7_orbits = sl7.run_cpp17_slicer()["s7_orbits"]
    require(len(s7_orbits) == 4, "Expected 4 S_7 orbits")
    open_102 = open_109 - set(sl7.N8_EQ7_PROFILES)
    require(len(open_102) == 102, f"Expected 102 open after n_8=7 slice_lrat, got {len(open_102)}")

    nh6_rep = nh6.verify_all()
    s6_orbits = nh6.run_s6_slicer()["s6_orbits"]
    require(len(s6_orbits) == 6 and s6_orbits[0] == ORB0, "S_6 orbit 0 mismatch")

    # 2. Live C++17 9-row {5,4}-core exhaustive census from scratch
    core_census = run_cpp17_core_census()

    # 3. Verify all 8 Pure-Outside-5-Row Pure-RUP LRAT proofs (RAT = 0)
    tot_venn = 0
    tot_mbf = 0
    tot_lrat = 0
    tot_rup_steps = 0

    out5_verified: dict[int, dict[str, Any]] = {}
    for cidx_s, pobj in sorted(bundle["cmax9_pure_outside5_lrat"].items(), key=lambda kv: int(kv[0])):
        cidx = int(cidx_s)
        H = cores_11[cidx]
        require(H == pobj["H"], f"Core {cidx} mask mismatch")
        cnf = build_pure_outside5_cnf(H, int(pobj["min_sb"]), int(pobj["n8_max"]))
        cb = cnf.to_dimacs_bytes()
        require(hashlib.sha256(cb).hexdigest() == pobj["cnf_sha256"], f"Core {cidx} CNF SHA-256 mismatch")
        lb = pobj["lrat_txt"].encode("utf-8")
        require(hashlib.sha256(lb).hexdigest() == pobj["lrat_sha256"], f"Core {cidx} LRAT SHA-256 mismatch")
        rep = aud.verify_pure_rup_lrat(cb, lb)
        require(rep["rat_steps"] == 0 and rep["derived_empty"] and rep["add_steps"] == pobj["add_steps"], f"Core {cidx} Pure-RUP replay mismatch")
        out5_verified[cidx] = {"min_sb": int(pobj["min_sb"]), "n8_max": int(pobj["n8_max"]), "add_steps": rep["add_steps"]}
        tot_lrat += 1
        tot_rup_steps += rep["add_steps"]

    # 4. Verify all 5 remaining c_max = 9 profiles (proving unconditional c_max <= 8)
    out_perms_s2s3 = [p01 + p234 for p01 in itertools.permutations((0, 1)) for p234 in itertools.permutations((2, 3, 4))]

    def canon_B_seq(b_seq: tuple[int, ...]) -> tuple[int, ...]:
        return min(tuple(sum((1 << nr) for nr, r in enumerate(op) if (b >> r) & 1) for b in b_seq) for op in out_perms_s2s3)

    core_indices_by_k54 = {
        (0, 18): [0],
        (0, 17): [1],
        (0, 16): [2, 3, 4, 5, 6, 7, 8],
        (2, 12): [9],
        (2, 11): [10],
    }
    for pk in CMAX9_NEW5:
        require(pk in open_102, f"{pk} expected in open_102")
        rec = bundle["cmax9"][pk]
        vc, ap = verify_venn_record_stdlib(pk, rec["venn"])
        require(ap is not None, f"Expected Stage-2 ap map on {pk}")
        tot_venn += vc
        p = fr.parse_pk(pk)
        p_no9 = dict(p)
        del p_no9[9]
        n8_actual = p_no9.get(8, 0)

        # Enumerate all feasible (k5, k4) and minimum core outside weights from verified ap
        groups = []
        for d in sorted(p_no9.keys(), reverse=True):
            cnt = p_no9[d]
            allowed_a = sorted([a for a in ap[(min(d, 9), max(d, 9))] if d - 5 <= a <= d], reverse=True)
            g_opts = []
            for acc in itertools.combinations_with_replacement(allowed_a, cnt):
                dt_in = sum(C3[a] for a in acc)
                dt_out = sum(C3[d - a] for a in acc)
                if dt_in <= 84 and dt_out <= 20:
                    g_opts.append((acc, sum(acc), cnt * d - sum(acc), dt_in, dt_out, sum(a * C2[d - a] for a in acc), sum(C2[a] * (d - a) for a in acc)))
            groups.append((d, g_opts))

        min_sb_by_k54: dict[tuple[int, int], int] = {}
        for prod in itertools.product(*(g[1] for g in groups)):
            s_in = sum(x[1] for x in prod)
            s_out = sum(x[2] for x in prod)
            if 9 + s_in + s_out != 134:
                continue
            if sum(x[3] for x in prod) > 84 or sum(x[4] for x in prod) > 20:
                continue
            if sum(x[5] for x in prod) > 180 or sum(x[6] for x in prod) > 360:
                continue
            das = [(d, a) for (d, _), x in zip(groups, prod) for a in x[0]]
            cnt_a = Counter(a for _, a in das)
            require(all(a <= 5 for a in cnt_a), f"Unexpected a >= 6 on {pk}")
            k5, k4 = cnt_a[5], cnt_a[4]
            if k5 > 3:
                continue
            if k5 >= 1 and k4 > 13:
                continue
            if k5 == 0 and k4 > 18:
                continue
            if k5 == 3 and k4 > core_census["max_k4_for_k5_3"]:
                continue
            if (k5, k4) == (2, 13) and core_census["c2_13"] == 0:
                continue
            sb_core = sum(d - a for d, a in das if a >= 4)
            min_sb_by_k54[(k5, k4)] = min(min_sb_by_k54.get((k5, k4), 999), sb_core)

        for k54, min_sb_req in sorted(min_sb_by_k54.items()):
            require(k54 in core_indices_by_k54, f"Uncovered (k5,k4)={k54} on {pk}")
            for cidx in core_indices_by_k54[k54]:
                if cidx in out5_verified:
                    ov = out5_verified[cidx]
                    require(min_sb_req >= ov["min_sb"] and n8_actual <= ov["n8_max"], f"Pure-outside5 threshold mismatch on {pk} core {cidx}")
                else:
                    cm_rec = rec["core_mbf"][str(cidx)]
                    H = cores_11[cidx]
                    mode = cm_rec["mode"]
                    if mode == "root_mbf":
                        tot_mbf += verify_core_prefix_mbf_node(p_no9, ap, H, [511], cm_rec["node"])
                    elif mode == "b01_mbf":
                        exp = enum_Expected_b01(p_no9, ap, H)
                        got = [(int(b["B0"]), int(b["B1"])) for b in cm_rec["branches"]]
                        require(got == [(x[0], x[1]) for x in exp], f"b01 branch list mismatch on {pk} core {cidx}")
                        for (_, _, col1, col2), br in zip(exp, cm_rec["branches"]):
                            tot_mbf += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2], br["node"])
                    elif mode == "b012_mbf":
                        exp = enum_Expected_b01(p_no9, ap, H)
                        got = [(int(b["B0"]), int(b["B1"])) for b in cm_rec["branches"]]
                        require(got == [(x[0], x[1]) for x in exp], f"b012 branch list mismatch on {pk} core {cidx}")
                        for (_, _, col1, col2), br in zip(exp, cm_rec["branches"]):
                            if "node" in br:
                                tot_mbf += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2], br["node"])
                            else:
                                exp_b2 = []
                                for B2 in range(32):
                                    col3 = H[2] | (B2 << 9)
                                    d2 = col3.bit_count()
                                    if d2 not in p_no9 or H[2].bit_count() not in ap[(min(d2, 9), max(d2, 9))]:
                                        continue
                                    if any((col3 & fc).bit_count() not in ap[(min(d2, fc.bit_count()), max(d2, fc.bit_count()))] for fc in (511, col1, col2)):
                                        continue
                                    exp_b2.append((B2, col3))
                                require([int(s["B2"]) for s in br["sub3"]] == [x[0] for x in exp_b2], "sub3 B2 coverage mismatch")
                                for (_, col3), sb in zip(exp_b2, br["sub3"]):
                                    tot_mbf += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2, col3], sb["node"])
                    elif mode == "b01_plus_s2s3_tree":
                        exp = enum_Expected_b01(p_no9, ap, H)
                        got = [(int(b["B0"]), int(b["B1"])) for b in cm_rec["branches"]]
                        require(got == [(x[0], x[1]) for x in exp], f"b01_s2s3 branch mismatch on {pk}")
                        for (B0, B1, col1, col2), br in zip(exp, cm_rec["branches"]):
                            if "node" in br:
                                tot_mbf += verify_core_prefix_mbf_node(p_no9, ap, H, [511, col1, col2], br["node"])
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
                                            if any((Cm & fc).bit_count() not in ap[(min(dm, fc.bit_count()), max(dm, fc.bit_count()))] for fc in fcs):
                                                continue
                                            nxt_orbs.add(canon_B_seq(seq + (B,)))
                                    killed_seqs = {tuple(int(x) for x in k["seq"]) for k in lvl["killed"]}
                                    surv_seqs = {tuple(int(x) for x in s) for s in lvl["surviving"]}
                                    require(nxt_orbs == (killed_seqs | surv_seqs) and not (killed_seqs & surv_seqs), "S2xS3 level partition mismatch")
                                    for krec in lvl["killed"]:
                                        cseq = tuple(int(x) for x in krec["seq"])
                                        fcs = [511] + [H[i] | (cseq[i] << 9) for i in range(depth + 1)]
                                        tot_mbf += verify_core_prefix_mbf_node(p_no9, ap, H, fcs, krec["node"])
                                    cur_seqs = surv_seqs
                                require(len(cur_seqs) == 0, "S2xS3 tree left surviving branches")
                    else:
                        raise RuntimeError(f"Unknown core_mbf mode {mode}")

    # 5. Verify all 6 c_max = 8 audit-gap profiles
    m8_all = [m for m in range(1 << 14) if m.bit_count() == 8]
    for pk in CMAX8_AUDIT_GAP6:
        require(pk in open_102, f"{pk} expected in open_102")
        rec = bundle["cmax8_gap6"][pk]
        vc, ap = verify_venn_record_stdlib(pk, rec["venn"])
        tot_venn += vc
        cl_mode = rec["closure"]
        if cl_mode in ("stage1_1col", "stage2_empty_pair"):
            require(ap is None, f"Expected Stage-1/2 direct closure on {pk}")
        elif cl_mode == "s7_zero_8th_extension":
            require(ap is not None and ap[(8, 8)] == {4}, "Expected 8_8={4} on 8:8,6:10,5:2")
            for orb in s7_orbits:
                ext = [m for m in m8_all if all((m & fc).bit_count() == 4 for fc in orb) and all((m & orb[a] & orb[b]).bit_count() <= 2 for a, b in itertools.combinations(range(7), 2))]
                require(len(ext) == 0, "Unexpected 8th weight-8 extension")
        elif cl_mode == "nonhad_lrat_plus_orb0_mbf":
            require(ap is not None and ap[(8, 8)] == {4}, "Expected 8_8={4} on 8:6,7:8,5:6")
            p = fr.parse_pk(pk)
            require(p[7] >= 5, "Non-Hadamard LRAT requires n_7 >= 5")
            tot_mbf += verify_general_mbf_node(p, ap, ORB0, rec["orb0_mbf"])
        else:
            raise RuntimeError(f"Unknown gap6 closure mode {cl_mode}")

    # 6. Verify ORB0 + 1 weight-7 column 2-orbit collapse ({5461, 7363}) under Aut(ORB0)
    orb0_set = set(ORB0)
    gl32_cell_perms = []
    gl32_row_perms = []
    for p7 in itertools.permutations(range(7)):
        rp = tuple(x for t in range(7) for x in (2 * p7[t], 2 * p7[t] + 1))
        if {sum((1 << nr) for nr, r in enumerate(rp) if (m >> r) & 1) for m in ORB0} == orb0_set:
            gl32_cell_perms.append(p7)
            gl32_row_perms.append(rp)
    require(len(gl32_row_perms) == 24, f"Expected 24 GL(3,2) permutations fixing 5461 and set(ORB0), got {len(gl32_row_perms)}")
    # Wait: why 24? Because ORB0 has 6 of the 7 Fano-complement blocks (omitting 1 block, whose stabilizer in GL(3,2) of order 168 has order 168 / 7 = 24)!!
    # Together with the 2^7 = 128 independent twin-cell swaps (order 24 * 128 = 3,072 Aut(ORB0)!), verify that all 136 valid weight-7 masks collapse to {5461, 7363}:
    orb0_pairs = [ORB0[a] & ORB0[b] for a, b in itertools.combinations(range(6), 2)]
    valid_w7_on_orb0 = [
        m for m in range(1 << 14)
        if m.bit_count() == 7
        and all((m & fc).bit_count() in (2, 3, 4) for fc in ORB0)
        and all((m & fp).bit_count() <= 2 for fp in orb0_pairs)
    ]
    require(len(valid_w7_on_orb0) == 136, f"Expected 136 valid weight-7 columns on ORB0, got {len(valid_w7_on_orb0)}")
    orb_5461 = set()
    orb_7363 = set()
    for p7 in gl32_cell_perms:
        for swap_mask in range(128):
            rp = []
            for t in range(7):
                a, b = 2 * p7[t], 2 * p7[t] + 1
                rp.extend([b, a] if ((swap_mask >> t) & 1) else [a, b])
            orb_5461.add(sum((1 << nr) for nr, r in enumerate(rp) if (5461 >> r) & 1))
            orb_7363.add(sum((1 << nr) for nr, r in enumerate(rp) if (7363 >> r) & 1))
    require(set(valid_w7_on_orb0) == (orb_5461 | orb_7363) and not (orb_5461 & orb_7363), "ORB0 weight-7 2-orbit partition mismatch")
    require(all(all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7)) for m in orb_5461), "orb_5461 twin-transversal check failed")

    def canon_clq_gl32(clq: list[int]) -> tuple[int, ...]:
        return min(tuple(sorted(sum((1 << nr) for nr, r in enumerate(rp) if (m >> r) & 1) for m in clq)) for rp in gl32_row_perms)

    # 7. Verify all 10 brand-new c_max = 8, n_8 = 6, n_7 in {4, 5, 6, 7} profiles
    pigeonhole_branches = 0
    for pk in CMAX8_N8EQ6_NEW10:
        require(pk in open_102, f"{pk} expected in open_102")
        rec = bundle["cmax8_n8eq6_new10"][pk]
        vc, ap = verify_venn_record_stdlib(pk, rec["venn"])
        require(ap is not None and ap[(8, 8)] == {4}, f"Expected 8_8={{4}} on {pk}")
        tot_venn += vc
        p = fr.parse_pk(pk)
        ap_f = dict(ap)
        for d in p:
            if (d, d) not in ap_f:
                ap_f[(d, d)] = set(range(d + 1))

        if rec["mode"] == "direct_orb0_mbf":
            require(p[7] >= 5, "Direct ORB0 MBF requires n_7 >= 5 for Non-Hadamard LRAT coverage")
            tot_mbf += verify_general_mbf_node(p, ap_f, ORB0, rec["orb0_mbf"])
            continue

        require(rec["mode"] == "orb0_7363_mbf_plus_5461_lrat", f"Unexpected n8=6 mode {rec['mode']}")
        tot_mbf += verify_general_mbf_node(p, ap_f, ORB0 + [7363], rec["orb0_7363_mbf"])

        expected_fixed_sets: list[list[int]] = []
        if p[7] == 4:
            # Orbits 2, 5 are refuted for n_7 >= 4 in nh6; enumerate Orbits 1, 3, 4:
            for oi in (1, 3, 4):
                orb = s6_orbits[oi]
                f_pairs = [orb[a] & orb[b] for a, b in itertools.combinations(range(6), 2)]
                f_tri = [sum(1 for fc in orb if (fc & tr) == tr) for tr in TRIPLES_14]
                sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
                keep7 = [
                    m for m in range(1 << 14)
                    if m.bit_count() == 7
                    and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in orb)
                    and all((m & fp).bit_count() <= 2 for fp in f_pairs)
                    and not any((m & tr) == tr for tr in sat_tris)
                ]
                n7 = len(keep7)
                adj7 = [0] * n7
                for i in range(n7):
                    for j in range(i + 1, n7):
                        if (keep7[i] & keep7[j]).bit_count() in ap_f[(7, 7)] and all((keep7[i] & keep7[j] & fc).bit_count() <= 2 for fc in orb):
                            adj7[i] |= 1 << j
                            adj7[j] |= 1 << i
                cur: list[int] = []

                def bk7(P: int, orb: list[int] = orb, keep7: list[int] = keep7, adj7: list[int] = adj7) -> None:
                    if len(cur) == 4:
                        if all((keep7[cur[a]] & keep7[cur[b]] & keep7[cur[c]]).bit_count() <= 2 for a, b, c in itertools.combinations(range(4), 3)):
                            expected_fixed_sets.append(list(orb) + [keep7[i] for i in cur])
                        return
                    if len(cur) + P.bit_count() < 4:
                        return
                    while P:
                        lsb = P & -P
                        v = lsb.bit_length() - 1
                        P ^= lsb
                        cur.append(v)
                        bk7(P & adj7[v])
                        cur.pop()

                bk7((1 << n7) - 1 if n7 else 0)

        fcols0 = list(ORB0) + [5461]
        f_pairs0 = [fcols0[a] & fcols0[b] for a, b in itertools.combinations(range(7), 2)]
        f_tri0 = [sum(1 for fc in fcols0 if (fc & tr) == tr) for tr in TRIPLES_14]
        sat_tris0 = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri0[ti] == 2)
        keep7_0 = [
            m for m in sorted(orb_5461)
            if m != 5461
            and all((m & fc).bit_count() in ap_f[(7, 8)] for fc in ORB0)
            and (m & 5461).bit_count() in ap_f[(7, 7)]
            and all((m & fp).bit_count() <= 2 for fp in f_pairs0)
            and not any((m & tr) == tr for tr in sat_tris0)
        ]
        n70 = len(keep7_0)
        need7 = p[7] - 1
        adj0 = [0] * n70
        for i in range(n70):
            for j in range(i + 1, n70):
                if (keep7_0[i] & keep7_0[j]).bit_count() in ap_f[(7, 7)] and all((keep7_0[i] & keep7_0[j] & fc).bit_count() <= 2 for fc in fcols0):
                    adj0[i] |= 1 << j
                    adj0[j] |= 1 << i
        orbs0: set[tuple[int, ...]] = set()
        cur0: list[int] = []

        def bk0(P: int) -> None:
            if len(cur0) == need7:
                if all((keep7_0[cur0[a]] & keep7_0[cur0[b]] & keep7_0[cur0[c]]).bit_count() <= 2 for a, b, c in itertools.combinations(range(need7), 3)):
                    orbs0.add(canon_clq_gl32([keep7_0[i] for i in cur0]))
                return
            if len(cur0) + P.bit_count() < need7:
                return
            while P:
                lsb = P & -P
                v = lsb.bit_length() - 1
                P ^= lsb
                cur0.append(v)
                bk0(P & adj0[v])
                cur0.pop()

        bk0((1 << n70) - 1)
        for clq in sorted(orbs0):
            expected_fixed_sets.append(fcols0 + list(clq))

        branches = rec["branches"]
        require([b["fixed_cols"] for b in branches] == expected_fixed_sets, f"Branch coverage mismatch on {pk}")
        for br in branches:
            fcols = [int(x) for x in br["fixed_cols"]]
            fdegs = [fc.bit_count() for fc in fcols]
            tail = dict(p)
            for dg in fdegs:
                tail[dg] -= 1
                if tail[dg] == 0:
                    del tail[dg]
            f_pairs = [fcols[i] & fcols[j] for i, j in itertools.combinations(range(len(fcols)), 2)]
            f_tri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in TRIPLES_14]
            sat_tris = tuple(TRIPLES_14[ti] for ti in range(364) if f_tri[ti] == 2)
            keep, ubs = [], []
            for m in range(1 << 14):
                d = m.bit_count()
                if d not in tail:
                    continue
                if any((m & fc).bit_count() not in ap_f[(min(d, dq), max(d, dq))] for fc, dq in zip(fcols, fdegs)):
                    continue
                if any((m & fp).bit_count() > 2 for fp in f_pairs):
                    continue
                if any((m & tr) == tr for tr in sat_tris):
                    continue
                ub = 1 if (tail[d] == 1 or d not in ap_f[(d, d)]) else 2
                keep.append(m)
                ubs.append(ub)
            require(len(keep) == int(br["n_keep"]), f"n_keep mismatch on {pk} {br['label']}")
            if br["kind"] == "pigeonhole":
                dg = int(br["deg"])
                require(sum(ub for m, ub in zip(keep, ubs) if m.bit_count() == dg) < tail[dg], f"Pigeonhole check failed on {pk}")
                pigeonhole_branches += 1
            elif br["kind"] == "pure_rup_lrat":
                cnf, _ = cl.build_residual_mask_cnf(tail, fcols, ap_f, keep, ubs, f_tri)
                cb = cnf.to_dimacs().encode("utf-8")
                require(hashlib.sha256(cb).hexdigest() == br["dimacs_sha256"], f"DIMACS SHA-256 mismatch on {pk} {br['label']}")
                lb = br["lrat_txt"].encode("utf-8")
                require(hashlib.sha256(lb).hexdigest() == br["lrat_sha256"], f"LRAT SHA-256 mismatch on {pk} {br['label']}")
                rep = aud.verify_pure_rup_lrat(cb, lb)
                require(rep["rat_steps"] == 0 and rep["derived_empty"] and rep["add_steps"] == int(br["add_steps"]), "Branch LRAT replay mismatch")
                tot_lrat += 1
                tot_rup_steps += rep["add_steps"]
            else:
                raise RuntimeError(f"Unknown branch kind {br['kind']}")

    saat17_closed_21 = set(CMAX9_NEW5) | set(CMAX8_N8EQ6_NEW10) | set(CMAX8_AUDIT_GAP6)
    require(len(saat17_closed_21) == 21 and saat17_closed_21.issubset(open_102) and saat17_closed_21.issubset(kst_pk_set), "Saat 17 closed set mismatch")
    final_open_81 = sorted(open_102 - saat17_closed_21, key=lambda pk: tuple(int(a) for kv in pk.split(",") for a in kv.split(":")), reverse=True)
    require(len(final_open_81) == 81, f"Expected 81 final open profiles, got {len(final_open_81)}")

    cmax_counts = Counter(max(fr.parse_pk(pk).keys()) for pk in final_open_81)
    require(cmax_counts == {8: 71, 7: 10}, f"Expected final open {{8: 71, 7: 10}}, got {dict(cmax_counts)}")
    c8_by_n8 = Counter(fr.parse_pk(pk)[8] for pk in final_open_81 if 8 in fr.parse_pk(pk))

    report = {
        "task_id": "FLEX-202612081244-13D0EF",
        "date": "2026-12-08",
        "status": "PASS_SAAT17_UNCONDITIONAL_CMAX8_AND_N8EQ6_CLOSER",
        "elapsed_s": round(time.time() - t0, 3),
        "verifier": {
            "path": str(self_path),
            "bytes": len(self_bytes),
            "sha256": self_sha256,
        },
        "bundle": {
            "path": str(BUNDLE_PATH),
            "xz_bytes": len(bundle_xz_bytes),
            "xz_sha256": bundle_xz_sha256,
            "uncompressed_bytes": len(raw_bundle_bytes),
            "uncompressed_sha256": raw_bundle_sha256,
        },
        "kst_14x20_w134_accounting": {
            "total_kst_profiles": 1857,
            "upper133_audit_closed": 1748,
            "upper133_audit_open": 109,
            "slice_lrat_n8eq7_closed": 7,
            "open_before_saat17": 102,
            "saat17_newly_certified_closed_total": 21,
            "saat17_cmax9_closed": 5,
            "saat17_cmax8_n8eq6_brand_new_closed": 10,
            "saat17_cmax8_audit_gap_certified": 6,
            "total_certified_closed": 1776,
            "remaining_open_total": 81,
            "unconditional_cmax_le_8_proved": True,
            "cmax_ge_9_closed_ratio": "1039/1039",
            "cmax_eq_9_closed_ratio": "521/521",
            "remaining_open_by_cmax": {"9": 0, "8": cmax_counts[8], "7": cmax_counts[7]},
            "remaining_cmax8_by_n8": {str(k): c8_by_n8[k] for k in sorted(c8_by_n8.keys(), reverse=True)},
        },
        "closed_profiles_saat17": {
            "cmax9_closed_5": list(CMAX9_NEW5),
            "cmax8_n8eq6_new_closed_10": list(CMAX8_N8EQ6_NEW10),
            "cmax8_audit_gap_certified_6": list(CMAX8_AUDIT_GAP6),
        },
        "certificate_metrics_saat17": {
            "nine_row_core_census": core_census,
            "venn_mir_farkas_certs_verified": tot_venn,
            "mask_box_farkas_certs_verified": tot_mbf,
            "pigeonhole_branches_verified": pigeonhole_branches,
            "new_pure_rup_lrat_proofs_verified": tot_lrat,
            "new_pure_rup_add_steps_verified": tot_rup_steps,
            "new_rat_steps": 0,
            "nonhadamard_n8eq6_lrat_steps_replayed": nh6_rep["total_lrat_add_steps"],
            "slice_n8eq7_bundle_lrat_steps": sl7_rep["total_lrat_add_steps"],
        },
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
    }
    txt = json.dumps(report, indent=2)
    require(chr(36) not in txt, "ASCII-36 forbidden in JSON report")
    return report


def main() -> int:
    rep = verify_all_saat17()
    print(json.dumps(rep, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
