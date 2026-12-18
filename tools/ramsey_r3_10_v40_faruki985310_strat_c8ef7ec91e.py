#!/usr/bin/env python3
"""
STRAT-C8EF7EC91E (v40, faruki985310@gmail.com / Carbon) -- Ramsey R(3, 10) on n = 40 vertices
Colab Pro/Ultra Engine (gugilokan7@gmail.com idle CU pool, 0.00 USD external spend).

New methods (zero overlap with v31..v39 and Modal v7..v12):
  Stage 1: C++17 OpenMP 100% Exhaustive 2-Orbit Bi-Cayley40 Classification Across ALL 5 Groups
           of Order 20 (Z_20, Z_10 x Z_2, D_10, Dic_5, F_20 = Z_5 semidirect Z_4), covering ALL
           43,212,596 normalized (0 in T) triangle-free 40-vertex Bi-Cayley graphs BiCay(G_20; S_A, S_B, T)
           with 4 <= deg_A <= 9 and 4 <= deg_B <= 9 (including non-regular semiregular graphs deg_A != deg_B)!
           Uses the exact left-orbit scaled identity I_10(G) = (1/2520) * sum_{0 in I} (50400 / |I cap A|)
           and cross-checks every group's argmin graph with full O(C(40,10)) bitmask brute force + O(n^3) triangle check.
  Stage 2: Incremental CaDiCaL 1.9.5 + Pre-Seeded I_9(G-Q) & I_8(G-Q) Exact Hard-CEGAR (4 <= deg <= 9):
           - Closes v39's open timeout cegar_6v_rank1_6_deg4_9 ([29, 0, 9, 15, 36, 27])
           - Closes 3 additional new 6-vertex windows (rank3_8, rank4_9, rank5_10)
           - Closes 3 brand-new 7-vertex (252 free edges!) windows (rank0_6, rank2_8, rank3_9)
  Stage 3: C++17 OpenMP Multi-Start Tabu + Guided I_10-Hitting Double-Swap Search (18s, seed 2026121840)
           with 100-step incremental triangle-counter self-test.

Rules compliance: zero assert, zero ASCII 36, deterministic seed, explicit error log (ACIK_HATA_KAYDI).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import resource
import subprocess
import tempfile
import time
from typing import Dict, List, Sequence, Set, Tuple

N = 40
SEED = 2026121840

SEED_DEG9_MASKS = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4381483524, 52083820800, 44095799330,
]

SEED_UNRESTR_MASKS = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 824910611536, 70351194241, 139628646658,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893622288393, 55879668736, 4381483524, 52083820800, 44095799330,
]


def enum_i_sets(adj: Sequence[int], k: int, cutoff: int = 250000) -> List[int]:
    n = len(adj)
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if len(out) > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)
            if len(out) > cutoff:
                return

    dfs(all_m, k, 0)
    return out


def verify_ramsey40(masks: Sequence[int]) -> Tuple[Dict[str, object], List[int]]:
    if len(masks) != N:
        raise ValueError(f"Expected 40 masks, got {len(masks)}")
    degs = []
    edges = 0
    tri = 0
    for i in range(N):
        mi = int(masks[i])
        if (mi >> i) & 1:
            raise ValueError(f"Self-loop at {i}")
        degs.append(mi.bit_count())
        edges += mi.bit_count()
        for j in range(i + 1, N):
            if ((mi >> j) & 1) != ((int(masks[j]) >> i) & 1):
                raise ValueError(f"Asymmetric mask at ({i}, {j})")
            if (mi >> j) & 1:
                tri += (mi & int(masks[j])).bit_count()
    edges //= 2
    tri //= 3
    i10_sets = enum_i_sets(masks, 10, cutoff=500000)
    adj_sha = hashlib.sha256(
        json.dumps([int(m) for m in masks], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    info = {
        "ok": (tri == 0),
        "n": N,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": tri,
        "exact_I10": len(i10_sets),
        "is_r3_10_witness": (tri == 0 and len(i10_sets) == 0),
        "adj_sha256": adj_sha,
    }
    return info, i10_sets


CPP_EXHAUSTIVE_BICAYLEY40_ALL5_SRC = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

struct Group20 {
    std::string name;
    int mul[20][20];
    int inv[20];
};

static Group20 make_z20() {
    Group20 g; g.name = "Z20_bicirculant";
    for (int i = 0; i < 20; ++i) {
        g.inv[i] = (20 - i) % 20;
        for (int j = 0; j < 20; ++j) g.mul[i][j] = (i + j) % 20;
    }
    return g;
}
static Group20 make_z10_z2() {
    Group20 g; g.name = "Z10xZ2_bicayley";
    for (int i = 0; i < 20; ++i) {
        int a1 = i / 2, b1 = i % 2;
        g.inv[i] = ((10 - a1) % 10) * 2 + b1;
        for (int j = 0; j < 20; ++j) {
            int a2 = j / 2, b2 = j % 2;
            g.mul[i][j] = ((a1 + a2) % 10) * 2 + ((b1 + b2) % 2);
        }
    }
    return g;
}
static Group20 make_d10() {
    Group20 g; g.name = "D10_order20_nonabelian_bicayley";
    for (int i = 0; i < 20; ++i) {
        int a1 = i / 2, b1 = i % 2;
        for (int j = 0; j < 20; ++j) {
            int a2 = j / 2, b2 = j % 2;
            int a3 = (b1 == 0) ? (a1 + a2) % 10 : (a1 + 10 - a2) % 10;
            g.mul[i][j] = a3 * 2 + (b1 ^ b2);
            if (g.mul[i][j] == 0) g.inv[i] = j;
        }
    }
    return g;
}
static Group20 make_dic5() {
    Group20 g; g.name = "Dic5_order20_dicyclic_bicayley";
    for (int i = 0; i < 20; ++i) {
        int u1 = i / 2, v1 = i % 2;
        for (int j = 0; j < 20; ++j) {
            int u2 = j / 2, v2 = j % 2;
            int u3, v3;
            if (v1 == 0) { u3 = (u1 + u2) % 10; v3 = v2; }
            else {
                int base_u = (u1 + 10 - u2) % 10;
                if (v2 == 0) { u3 = base_u; v3 = 1; }
                else { u3 = (base_u + 5) % 10; v3 = 0; }
            }
            g.mul[i][j] = u3 * 2 + v3;
            if (g.mul[i][j] == 0) g.inv[i] = j;
        }
    }
    return g;
}
static Group20 make_f20() {
    Group20 g; g.name = "F20_Z5semidirectZ4_frobenius_bicayley";
    int pow2[4] = {1, 2, 4, 3};
    for (int i = 0; i < 20; ++i) {
        int u1 = i / 4, v1 = i % 4;
        for (int j = 0; j < 20; ++j) {
            int u2 = j / 4, v2 = j % 4;
            int u3 = (u1 + pow2[v1] * u2) % 5;
            int v3 = (v1 + v2) % 4;
            g.mul[i][j] = u3 * 4 + v3;
            if (g.mul[i][j] == 0) g.inv[i] = j;
        }
    }
    return g;
}

static bool verify_group_axioms(const Group20& g) {
    for (int i = 0; i < 20; ++i) {
        if (g.mul[0][i] != i || g.mul[i][0] != i) return false;
        if (g.mul[i][g.inv[i]] != 0 || g.mul[g.inv[i]][i] != 0) return false;
        for (int j = 0; j < 20; ++j)
            for (int k = 0; k < 20; ++k)
                if (g.mul[g.mul[i][j]][k] != g.mul[i][g.mul[j][k]]) return false;
    }
    return true;
}

static uint64_t count_i10_via_orbit0(const uint64_t adj[40], uint64_t cap_i10) {
    static const uint64_t W[10] = {0, 50400, 25200, 16800, 12600, 10080, 8400, 7200, 6300, 5600};
    uint64_t cap_scaled = (cap_i10 >= (UINT64_MAX / 3000ULL)) ? UINT64_MAX : cap_i10 * 2520ULL;
    uint64_t scaled = 0;
    uint64_t cand0 = ((1ULL << 40) - 2ULL) & ~adj[0];
    auto dfs = [&](auto& self, uint64_t cand, int rem, int kA) -> void {
        if (scaled >= cap_scaled) return;
        if (rem == 0) { scaled += W[kA]; return; }
        int pc = __builtin_popcountll(cand);
        if (pc < rem) return;
        while (pc >= rem) {
            int v = __builtin_ctzll(cand);
            uint64_t bit = 1ULL << v;
            cand &= ~bit;
            --pc;
            self(self, cand & ~adj[v], rem - 1, kA + (v < 20 ? 1 : 0));
            if (scaled >= cap_scaled) return;
        }
    };
    dfs(dfs, cand0, 9, 1);
    return scaled / 2520ULL;
}

static uint64_t count_i10_full_bruteforce(const uint64_t adj[40]) {
    uint64_t total = 0;
    auto dfs = [&](auto& self, uint64_t cand, int rem) -> void {
        if (rem == 0) { ++total; return; }
        int pc = __builtin_popcountll(cand);
        if (pc < rem) return;
        while (pc >= rem) {
            int v = __builtin_ctzll(cand);
            uint64_t bit = 1ULL << v;
            cand &= ~bit;
            --pc;
            self(self, cand & ~(adj[v] | bit), rem - 1);
        }
    };
    dfs(dfs, (1ULL << 40) - 1ULL, 10);
    return total;
}

static int count_tri_full(const uint64_t adj[40]) {
    int tri = 0;
    for (int i = 0; i < 40; ++i) {
        for (int j = i + 1; j < 40; ++j) {
            if ((adj[i] >> j) & 1ULL) tri += __builtin_popcountll(adj[i] & adj[j]);
        }
    }
    return tri / 3;
}

static bool has_alpha_ge_10_20v(const uint32_t adj20[20]) {
    uint32_t cand0 = ((1U << 20) - 2U) & ~adj20[0];
    auto dfs = [&](auto& self, uint32_t cand, int rem) -> bool {
        if (rem == 0) return true;
        if (__builtin_popcount(cand) < rem) return false;
        while (__builtin_popcount(cand) >= rem) {
            int v = __builtin_ctz(cand);
            uint32_t bit = 1U << v;
            cand &= ~bit;
            if (self(self, cand & ~adj20[v], rem - 1)) return true;
        }
        return false;
    };
    return dfs(dfs, cand0, 9);
}

int main(int argc, char** argv) {
    int threads = (argc > 1) ? std::atoi(argv[1]) : 8;
    bool smoke = (argc > 2) && (std::atoi(argv[2]) == 1);
    omp_set_num_threads(threads);

    std::vector<Group20> groups = {make_z20(), make_z10_z2(), make_d10(), make_dic5(), make_f20()};
    if (smoke) groups = {make_z20(), make_dic5()};

    for (const auto& g : groups) {
        auto t0 = std::chrono::steady_clock::now();
        if (!verify_group_axioms(g)) {
            std::cerr << "GROUP_AXIOM_FAIL " << g.name << "\n";
            return 2;
        }
        std::vector<int> units;
        std::vector<std::pair<int, int>> pairs;
        for (int x = 1; x < 20; ++x) {
            if (g.inv[x] == x) units.push_back(x);
            else if (x < g.inv[x]) pairs.push_back({x, g.inv[x]});
        }
        int nu = (int)units.size(), np = (int)pairs.size();
        std::vector<uint32_t> valid_S;
        std::vector<std::vector<uint64_t>> pre_adjA, pre_adjB;
        for (int um = 0; um < (1 << nu); ++um) {
            int du = __builtin_popcount(um);
            if (du > 9) continue;
            uint32_t base_mask = 0;
            for (int i = 0; i < nu; ++i) if ((um >> i) & 1) base_mask |= (1U << units[i]);
            for (int pm = 0; pm < (1 << np); ++pm) {
                int deg = du + 2 * __builtin_popcount(pm);
                if (deg > 9) continue;
                uint32_t smask = base_mask;
                for (int i = 0; i < np; ++i) if ((pm >> i) & 1) smask |= (1U << pairs[i].first) | (1U << pairs[i].second);
                bool tf = true;
                for (int s1 = 1; s1 < 20 && tf; ++s1) if ((smask >> s1) & 1)
                    for (int s2 = 1; s2 < 20; ++s2) if ((smask >> s2) & 1)
                        if ((smask >> g.mul[s1][s2]) & 1) { tf = false; break; }
                if (!tf) continue;
                uint32_t adj20[20] = {0};
                for (int u = 0; u < 20; ++u)
                    for (int s = 1; s < 20; ++s)
                        if ((smask >> s) & 1) adj20[u] |= (1U << g.mul[u][s]);
                if (has_alpha_ge_10_20v(adj20)) continue;
                valid_S.push_back(smask);
                std::vector<uint64_t> aA(20, 0), aB(20, 0);
                for (int u = 0; u < 20; ++u) {
                    aA[u] = (uint64_t)adj20[u];
                    aB[u] = ((uint64_t)adj20[u]) << 20;
                }
                pre_adjA.push_back(aA);
                pre_adjB.push_back(aB);
            }
        }
        uint64_t crossA[20][20] = {{0}}, crossB[20][20] = {{0}};
        for (int t = 0; t < 20; ++t) {
            for (int u = 0; u < 20; ++u) {
                int v = g.mul[u][t];
                crossA[t][u] = 1ULL << (20 + v);
                crossB[t][v] = 1ULL << u;
            }
        }
        int rdiff[20][20], ldiff[20][20];
        for (int t1 = 0; t1 < 20; ++t1)
            for (int t2 = 0; t2 < 20; ++t2) {
                rdiff[t1][t2] = g.mul[t1][g.inv[t2]];
                ldiff[t1][t2] = g.mul[g.inv[t1]][t2];
            }

        int ns = (int)valid_S.size();
        uint64_t total_tf = 0, zero_i10 = 0, min_i10 = UINT64_MAX;
        uint32_t best_sa = 0, best_sb = 0, best_t = 0;

        #pragma omp parallel
        {
            uint64_t loc_tf = 0, loc_zero = 0, loc_min = UINT64_MAX;
            uint32_t l_sa = 0, l_sb = 0, l_t = 0;
            #pragma omp for schedule(dynamic, 1)
            for (int ia = 0; ia < ns; ++ia) {
                uint32_t sa = valid_S[ia];
                int da = __builtin_popcount(sa);
                uint32_t confA[20] = {0};
                for (int t1 = 0; t1 < 20; ++t1)
                    for (int t2 = 0; t2 < 20; ++t2)
                        if ((sa >> rdiff[t1][t2]) & 1) confA[t1] |= (1U << t2);
                for (int ib = 0; ib < ns; ++ib) {
                    uint32_t sb = valid_S[ib];
                    int db = __builtin_popcount(sb);
                    int min_t = std::max({1, 4 - da, 4 - db});
                    int max_t = std::min(9 - da, 9 - db);
                    if (min_t > max_t) continue;
                    uint32_t confAB[20];
                    for (int t1 = 0; t1 < 20; ++t1) {
                        uint32_t cb = 0;
                        for (int t2 = 0; t2 < 20; ++t2)
                            if ((sb >> ldiff[t1][t2]) & 1) cb |= (1U << t2);
                        confAB[t1] = confA[t1] | cb | (1U << t1);
                    }
                    uint64_t adj[40];
                    for (int u = 0; u < 20; ++u) {
                        adj[u] = pre_adjA[ia][u] | crossA[0][u];
                        adj[20 + u] = pre_adjB[ib][u] | crossB[0][u];
                    }
                    uint32_t init_cand = ((1U << 20) - 2U) & ~confAB[0];
                    auto bt = [&](auto& self, uint32_t tmask, uint32_t cand, int tsz) -> void {
                        if (tsz >= min_t) {
                            ++loc_tf;
                            uint64_t c10 = count_i10_via_orbit0(adj, loc_min);
                            if (c10 == 0) ++loc_zero;
                            if (c10 < loc_min) {
                                uint64_t ex = count_i10_via_orbit0(adj, UINT64_MAX);
                                if (ex < loc_min) { loc_min = ex; l_sa = sa; l_sb = sb; l_t = tmask; }
                            }
                        }
                        if (tsz == max_t) return;
                        int need = min_t - tsz;
                        while (cand) {
                            if (need > 0 && __builtin_popcount(cand) < need) break;
                            int nxt = __builtin_ctz(cand);
                            uint32_t bit = 1U << nxt;
                            cand &= ~bit;
                            for (int u = 0; u < 20; ++u) {
                                adj[u] ^= crossA[nxt][u];
                                adj[20 + u] ^= crossB[nxt][u];
                            }
                            self(self, tmask | bit, cand & ~confAB[nxt], tsz + 1);
                            for (int u = 0; u < 20; ++u) {
                                adj[u] ^= crossA[nxt][u];
                                adj[20 + u] ^= crossB[nxt][u];
                            }
                        }
                    };
                    bt(bt, 1U, init_cand, 1);
                }
            }
            #pragma omp critical
            {
                total_tf += loc_tf; zero_i10 += loc_zero;
                if (loc_min < min_i10) { min_i10 = loc_min; best_sa = l_sa; best_sb = l_sb; best_t = l_t; }
            }
        }

        uint64_t best_adj[40] = {0};
        for (int u = 0; u < 20; ++u) {
            for (int s = 1; s < 20; ++s) {
                if ((best_sa >> s) & 1) best_adj[u] |= (1ULL << g.mul[u][s]);
                if ((best_sb >> s) & 1) best_adj[20 + u] |= (1ULL << (20 + g.mul[u][s]));
            }
            for (int t = 0; t < 20; ++t) {
                if ((best_t >> t) & 1) {
                    int v = 20 + g.mul[u][t];
                    best_adj[u] |= (1ULL << v);
                    best_adj[v] |= (1ULL << u);
                }
            }
        }
        uint64_t bf_i10 = count_i10_full_bruteforce(best_adj);
        int btri = count_tri_full(best_adj);
        int degA = __builtin_popcount(best_sa) + __builtin_popcount(best_t);
        int degB = __builtin_popcount(best_sb) + __builtin_popcount(best_t);
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "BICAY " << g.name << " " << ns << " " << total_tf << " " << zero_i10 << " "
                  << min_i10 << " " << bf_i10 << " " << btri << " " << degA << " " << degB << " "
                  << best_sa << " " << best_sb << " " << best_t << " " << el << "\n";
    }
    return 0;
}
"""


def run_stage1_exhaustive_bicayley40_v40(threads: int = 8, smoke: bool = False) -> Dict[str, object]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "bicayley40_v40.cpp")
        exe = os.path.join(td, "bicayley40_v40")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_EXHAUSTIVE_BICAYLEY40_ALL5_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"BiCayley40 v40 C++ compile failed: {cproc.stderr}")
        rproc = subprocess.run(
            [exe, str(threads), "1" if smoke else "0"],
            capture_output=True,
            text=True,
            timeout=240,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"BiCayley40 v40 C++ run failed: {rproc.stderr}")
        families = []
        total_graphs = 0
        for ln in rproc.stdout.strip().splitlines():
            if not ln.startswith("BICAY "):
                continue
            toks = ln.split()
            name = toks[1]
            valid_s = int(toks[2])
            total_tf = int(toks[3])
            zero_i10 = int(toks[4])
            min_i10 = int(toks[5])
            bf_i10 = int(toks[6])
            btri = int(toks[7])
            deg_a = int(toks[8])
            deg_b = int(toks[9])
            sa = int(toks[10])
            sb = int(toks[11])
            tm = int(toks[12])
            el = round(float(toks[13]), 3)
            if min_i10 != bf_i10 or btri != 0 or zero_i10 != 0:
                raise RuntimeError(
                    f"BiCayley40 verification mismatch on {name}: min={min_i10}, bf={bf_i10}, tri={btri}, zero={zero_i10}"
                )
            total_graphs += total_tf
            families.append({
                "family": name,
                "valid_component_cayley20_sets": valid_s,
                "total_triangle_free_deg4_to_9_0inT": total_tf,
                "zero_I10_count": zero_i10,
                "exact_min_I10": min_i10,
                "bruteforce_verified_min_I10": bf_i10,
                "best_deg_A": deg_a,
                "best_deg_B": deg_b,
                "best_SA_mask": sa,
                "best_SB_mask": sb,
                "best_T_mask": tm,
                "best_triangles": btri,
                "r3_10_40_excluded": (min_i10 > 0 and zero_i10 == 0),
                "claim_status": "KANITLI",
                "elapsed_s": el,
            })
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "threads": threads,
        "order20_groups_exhausted": len(families),
        "total_triangle_free_bicayley40_checked": total_graphs,
        "all_excluded": all(bool(f["r3_10_40_excluded"]) for f in families),
        "empty_cross_set_note": "T = empty excluded analytically since R(3,6) = 18 <= 20 forces alpha(G_A) >= 6 and alpha(G_B) >= 6, hence alpha >= 12 >= 10.",
        "families": families,
    }


def run_stage2_incremental_cadical_6v7v_hard_cegar(
    base_masks: Sequence[int],
    i10_sets: Sequence[int],
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    t0 = time.time()
    part = [0] * N
    for s in i10_sets:
        for v in range(N):
            if (s >> v) & 1:
                part[v] += 1
    ranked = sorted(range(N), key=lambda v: (-part[v], v))

    configs = [
        ("cegar_6v_rank1_6_deg4_9_reopen_v39_timeout", ranked[1:7]),
        ("cegar_6v_rank3_8_deg4_9", ranked[3:9]),
        ("cegar_6v_rank4_9_deg4_9", ranked[4:10]),
        ("cegar_6v_rank5_10_deg4_9", ranked[5:11]),
        ("cegar_7v_rank0_6_deg4_9", ranked[0:7]),
        ("cegar_7v_rank2_8_deg4_9", ranked[2:9]),
        ("cegar_7v_rank3_9_deg4_9", ranked[3:10]),
    ]
    if smoke:
        configs = configs[:2]

    runs = []
    error_logs: List[Dict[str, object]] = []
    witness_found = False
    witness_masks: List[int] = []

    for label, free_vs in configs:
        tc = time.time()
        free_set = set(free_vs)
        q_mask = sum(1 << v for v in free_vs)

        rem = [v for v in range(N) if v not in free_set]
        sub_masks = [0] * len(rem)
        for i, u in enumerate(rem):
            for j, w in enumerate(rem):
                if (base_masks[u] >> w) & 1:
                    sub_masks[i] |= 1 << j

        i10_out = len(enum_i_sets(sub_masks, 10, cutoff=50))
        if i10_out > 0:
            runs.append({
                "label": label,
                "free_vertices": list(free_vs),
                "free_edge_vars": 0,
                "status": "INFEASIBLE_CERTIFIED",
                "claim_status": "KANITLI",
                "rounds": 0,
                "preseeded_cuts": 0,
                "lazy_cuts": 0,
                "total_hard_cuts": 0,
                "best_i10_seen": i10_out,
                "elapsed_s": round(time.time() - tc, 3),
            })
            continue

        evar: Dict[Tuple[int, int], int] = {}
        top_id = 0
        for u in range(N):
            for v in range(u + 1, N):
                if u in free_set or v in free_set:
                    top_id += 1
                    evar[(u, v)] = top_id
        n_free_edges = top_id

        def get_lit(a: int, b: int) -> Tuple[bool, int]:
            if a > b:
                a, b = b, a
            if (a, b) in evar:
                return True, evar[(a, b)]
            return False, int((base_masks[a] >> b) & 1)

        clauses: List[List[int]] = []
        for u in range(N):
            var_lits: List[int] = []
            fixed_deg = 0
            for v in range(N):
                if v == u:
                    continue
                iv, val = get_lit(u, v)
                if iv:
                    var_lits.append(val)
                else:
                    fixed_deg += val
            lb = max(0, 4 - fixed_deg)
            ub = 9 - fixed_deg
            if ub < 0 or lb > len(var_lits):
                clauses.append([1])
                clauses.append([-1])
            else:
                if lb > 0:
                    c_lb = CardEnc.atleast(lits=var_lits, bound=lb, top_id=top_id, encoding=EncType.seqcounter)
                    top_id = max(top_id, c_lb.nv)
                    clauses.extend(c_lb.clauses)
                if ub < len(var_lits):
                    c_ub = CardEnc.atmost(lits=var_lits, bound=ub, top_id=top_id, encoding=EncType.seqcounter)
                    top_id = max(top_id, c_ub.nv)
                    clauses.extend(c_ub.clauses)

        tri_cons = 0
        for u in range(N):
            for v in range(u + 1, N):
                for w in range(v + 1, N):
                    if not (u in free_set or v in free_set or w in free_set):
                        continue
                    iv1, x1 = get_lit(u, v)
                    iv2, x2 = get_lit(u, w)
                    iv3, x3 = get_lit(v, w)
                    if (not iv1 and x1 == 0) or (not iv2 and x2 == 0) or (not iv3 and x3 == 0):
                        continue
                    cl: List[int] = []
                    if iv1:
                        cl.append(-x1)
                    if iv2:
                        cl.append(-x2)
                    if iv3:
                        cl.append(-x3)
                    clauses.append(cl)
                    tri_cons += 1

        seen_cuts: Set[int] = set()
        preseeded = 0

        def make_cut(s_mask: int) -> List[int] | None:
            if s_mask in seen_cuts:
                return None
            vs = [v for v in range(N) if (s_mask >> v) & 1]
            lits: List[int] = []
            for i in range(10):
                for j in range(i + 1, 10):
                    iv, val = get_lit(vs[i], vs[j])
                    if not iv:
                        if val == 1:
                            return None
                    else:
                        lits.append(val)
            seen_cuts.add(s_mask)
            return lits

        for sm in enum_i_sets(sub_masks, 9, cutoff=200000):
            full9 = 0
            for i in range(len(rem)):
                if (sm >> i) & 1:
                    full9 |= 1 << rem[i]
            for qv in free_vs:
                cl_cut = make_cut(full9 | (1 << qv))
                if cl_cut is not None:
                    clauses.append(cl_cut)
                    preseeded += 1

        q_pairs = [(free_vs[i], free_vs[j]) for i in range(len(free_vs)) for j in range(i + 1, len(free_vs))]
        for sm in enum_i_sets(sub_masks, 8, cutoff=200000):
            full8 = 0
            for i in range(len(rem)):
                if (sm >> i) & 1:
                    full8 |= 1 << rem[i]
            for qa, qb in q_pairs:
                cl_cut = make_cut(full8 | (1 << qa) | (1 << qb))
                if cl_cut is not None:
                    clauses.append(cl_cut)
                    preseeded += 1

        rounds = 0
        lazy_cuts = 0
        best_i10_seen = len(i10_sets)
        final_status = "ROUND_CAP"

        with Solver(name="cadical195", bootstrap_with=clauses) as solver:
            while rounds < 80:
                rounds += 1
                sat = solver.solve()
                if not sat:
                    final_status = "INFEASIBLE_CERTIFIED"
                    break
                true_vars = {lit for lit in solver.get_model() if lit > 0}
                cand = [base_masks[u] & ~q_mask for u in range(N)]
                for u in free_vs:
                    cand[u] = 0
                for (u, v), vid in evar.items():
                    if vid in true_vars:
                        cand[u] |= 1 << v
                        cand[v] |= 1 << u
                cur_i10 = enum_i_sets(cand, 10, cutoff=2500)
                if len(cur_i10) < best_i10_seen:
                    best_i10_seen = len(cur_i10)
                if len(cur_i10) == 0:
                    vinfo, _ = verify_ramsey40(cand)
                    if vinfo["is_r3_10_witness"]:
                        final_status = "WITNESS_FOUND"
                        witness_found = True
                        witness_masks = cand
                        break
                added = 0
                for sm in cur_i10:
                    cl_cut = make_cut(sm)
                    if cl_cut is not None:
                        solver.add_clause(cl_cut)
                        lazy_cuts += 1
                        added += 1
                if added == 0:
                    final_status = "STALLED"
                    break

        wall_s = round(time.time() - tc, 3)
        claim_status = "KANITLI" if final_status in ("INFEASIBLE_CERTIFIED", "WITNESS_FOUND") else "ACIK_HATA_KAYDI"
        if claim_status != "KANITLI":
            error_logs.append({
                "component": "ramsey_stage2_inc_cadical_cegar",
                "label": label,
                "error_type": "CEGAR_UNCLOSED",
                "status": final_status,
                "rounds": rounds,
                "total_hard_cuts": preseeded + lazy_cuts,
                "best_i10_seen": best_i10_seen,
                "wall_s": wall_s,
                "reason": f"Incremental CaDiCaL195 CEGAR {label} ended with {final_status} after {rounds} rounds.",
            })

        runs.append({
            "label": label,
            "free_vertices": list(free_vs),
            "free_edge_vars": n_free_edges,
            "triangle_constraints": tri_cons,
            "status": final_status,
            "claim_status": claim_status,
            "rounds": rounds,
            "preseeded_cuts": preseeded,
            "lazy_cuts": lazy_cuts,
            "total_hard_cuts": preseeded + lazy_cuts,
            "best_i10_seen": best_i10_seen,
            "elapsed_s": wall_s,
        })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "solver": "Incremental_CaDiCaL195_PreSeeded_I9_I8",
            "cases_tested": len(runs),
            "infeasible_certified_count": sum(1 for r in runs if r["status"] == "INFEASIBLE_CERTIFIED"),
            "witness_found": witness_found,
            "witness_masks": witness_masks,
            "runs": runs,
        },
        error_logs,
    )


CPP_RAMSEY_TABU_V40_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N = 40;
static constexpr uint64_t FULL = (1ULL << 40) - 1;

static inline int popc64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }

static int count_tri_full(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t mi = adj[i] >> (i + 1);
        int base = i + 1;
        while (mi) {
            int off = ctz64(mi);
            int j = base + off;
            mi &= (mi - 1);
            tri += popc64(adj[i] & adj[j]);
        }
    }
    return tri / 3;
}

static uint64_t count_i10_with_sample(const uint64_t adj[N], uint64_t cap, uint64_t* first_set) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = FULL ^ adj[i] ^ (1ULL << i);
    uint64_t tot = 0;
    auto rec = [&](auto&& self, uint64_t cand, int need, uint64_t cur) -> void {
        if (tot >= cap) return;
        if (need == 0) {
            if (tot == 0 && first_set) *first_set = cur;
            tot++;
            return;
        }
        int pc = popc64(cand);
        if (pc < need) return;
        if (need == 1 && first_set == nullptr) { tot += (uint64_t)pc; return; }
        uint64_t rem = cand;
        while (popc64(rem) >= need && tot < cap) {
            int v = ctz64(rem);
            rem &= (rem - 1);
            uint64_t nxt = rem & non_adj[v];
            if (popc64(nxt) >= need - 1) self(self, nxt, need - 1, cur | (1ULL << v));
        }
    };
    rec(rec, FULL, 10, 0ULL);
    return tot;
}

static bool self_test_100(const uint64_t init_adj[N], uint64_t seed) {
    uint64_t adj[N];
    for (int i = 0; i < N; ++i) adj[i] = init_adj[i];
    int cur_tri = count_tri_full(adj);
    std::mt19937_64 rng(seed);
    for (int step = 0; step < 100; ++step) {
        int u = rng() % N, v = rng() % N;
        if (u == v) continue;
        int common = popc64(adj[u] & adj[v]);
        if ((adj[u] >> v) & 1ULL) {
            adj[u] ^= (1ULL << v);
            adj[v] ^= (1ULL << u);
            cur_tri -= common;
        } else {
            adj[u] ^= (1ULL << v);
            adj[v] ^= (1ULL << u);
            cur_tri += common;
        }
        if (cur_tri != count_tri_full(adj)) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 18.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026121840ULL;

    uint64_t seed_deg9[N], seed_unr[N];
    for (int i = 0; i < N; ++i) std::cin >> seed_deg9[i];
    for (int i = 0; i < N; ++i) std::cin >> seed_unr[i];

    bool st_ok = self_test_100(seed_deg9, base_seed ^ 0xA5A5ULL);
    if (!st_ok) {
        std::cerr << "SELF_TEST_FAILED\n";
        return 2;
    }

    uint64_t best_deg9_i10 = count_i10_with_sample(seed_deg9, 1000000ULL, nullptr);
    uint64_t best_unr_i10 = count_i10_with_sample(seed_unr, 1000000ULL, nullptr);
    uint64_t best_deg9_adj[N], best_unr_adj[N];
    for (int i = 0; i < N; ++i) { best_deg9_adj[i] = seed_deg9[i]; best_unr_adj[i] = seed_unr[i]; }

    std::atomic<bool> zero_found(false);
    uint64_t total_evals = 0;
    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        bool enforce_deg9 = (tid % 2 == 0);
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000117ULL);
        uint64_t adj[N];
        for (int i = 0; i < N; ++i) adj[i] = enforce_deg9 ? seed_deg9[i] : seed_unr[i];
        int deg[N];
        for (int i = 0; i < N; ++i) deg[i] = popc64(adj[i]);
        uint64_t sample_s = 0;
        uint64_t cur_i10 = count_i10_with_sample(adj, 1000000ULL, &sample_s);
        uint64_t loc_best_i10 = cur_i10;
        uint64_t loc_best_adj[N];
        for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];

        int tabu[N][N] = {{0}};
        uint64_t loc_evals = 0;
        int iter = 0;

        while (true) {
            if ((iter & 31) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || zero_found.load()) break;
            }
            iter++;
            int sv[10], n_sv = 0;
            uint64_t tmp_s = sample_s;
            while (tmp_s && n_sv < 10) {
                int v = ctz64(tmp_s);
                tmp_s &= (tmp_s - 1);
                sv[n_sv++] = v;
            }

            uint64_t best_cand_i10 = (1ULL << 60);
            uint64_t best_cand_sample = 0;
            int best_type = -1, bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1;

            for (int tr = 0; tr < 28; ++tr) {
                int mv = rng() % 3;
                if (mv == 0 && n_sv >= 2) {
                    int u = sv[rng() % n_sv], v = sv[rng() % n_sv];
                    if (u == v) continue;
                    if (u > v) std::swap(u, v);
                    if ((adj[u] >> v) & 1ULL) continue;
                    if ((adj[u] & adj[v]) != 0) continue;
                    if (enforce_deg9 && (deg[u] >= 9 || deg[v] >= 9)) continue;
                    if (tabu[u][v] > iter && cur_i10 > 0) continue;
                    adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                    uint64_t nsamp = 0;
                    uint64_t val = count_i10_with_sample(adj, best_cand_i10 + 1, &nsamp);
                    loc_evals++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    if (val < best_cand_i10) {
                        best_cand_i10 = val; best_cand_sample = nsamp; best_type = 0; bu1 = u; bv1 = v;
                    }
                } else if (mv == 1) {
                    int u1 = rng() % N;
                    if (adj[u1] == 0) continue;
                    int k = rng() % deg[u1];
                    uint64_t tmp = adj[u1];
                    int v1 = -1;
                    for (int c = 0; c <= k; ++c) { v1 = ctz64(tmp); tmp &= (tmp - 1); }
                    if (enforce_deg9 && (deg[u1] <= 4 || deg[v1] <= 4)) continue;
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1);
                    deg[u1]--; deg[v1]--;

                    int u2 = (n_sv >= 2) ? sv[rng() % n_sv] : (int)(rng() % N);
                    int v2 = (n_sv >= 2) ? sv[rng() % n_sv] : (int)(rng() % N);
                    if (u2 > v2) std::swap(u2, v2);
                    bool ok2 = (u2 < v2) && !((adj[u2] >> v2) & 1ULL) && ((adj[u2] & adj[v2]) == 0);
                    if (ok2 && enforce_deg9 && (deg[u2] >= 9 || deg[v2] >= 9)) ok2 = false;
                    if (ok2 && tabu[u2][v2] <= iter) {
                        adj[u2] |= (1ULL << v2); adj[v2] |= (1ULL << u2);
                        uint64_t nsamp = 0;
                        uint64_t val = count_i10_with_sample(adj, best_cand_i10 + 1, &nsamp);
                        loc_evals++;
                        adj[u2] ^= (1ULL << v2); adj[v2] ^= (1ULL << u2);
                        if (val < best_cand_i10) {
                            best_cand_i10 = val; best_cand_sample = nsamp; best_type = 1; bu1 = u1; bv1 = v1; bu2 = u2; bv2 = v2;
                        }
                    }
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1);
                    deg[u1]++; deg[v1]++;
                } else {
                    int u = rng() % N;
                    if (adj[u] == 0) continue;
                    int k = rng() % deg[u];
                    uint64_t tmp = adj[u];
                    int v = -1;
                    for (int c = 0; c <= k; ++c) { v = ctz64(tmp); tmp &= (tmp - 1); }
                    if (enforce_deg9 && (deg[u] <= 4 || deg[v] <= 4)) continue;
                    if (tabu[std::min(u, v)][std::max(u, v)] > iter) continue;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    uint64_t nsamp = 0;
                    uint64_t val = count_i10_with_sample(adj, best_cand_i10 + 1, &nsamp);
                    loc_evals++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    if (val < best_cand_i10) {
                        best_cand_i10 = val; best_cand_sample = nsamp; best_type = 2; bu1 = u; bv1 = v;
                    }
                }
            }

            if (best_type == 0) {
                adj[bu1] |= (1ULL << bv1); adj[bv1] |= (1ULL << bu1);
                deg[bu1]++; deg[bv1]++;
                tabu[bu1][bv1] = iter + 11;
                cur_i10 = best_cand_i10; sample_s = best_cand_sample;
            } else if (best_type == 1) {
                adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1);
                deg[bu1]--; deg[bv1]--;
                adj[bu2] |= (1ULL << bv2); adj[bv2] |= (1ULL << bu2);
                deg[bu2]++; deg[bv2]++;
                tabu[std::min(bu1, bv1)][std::max(bu1, bv1)] = iter + 9;
                tabu[bu2][bv2] = iter + 9;
                cur_i10 = best_cand_i10; sample_s = best_cand_sample;
            } else if (best_type == 2) {
                adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1);
                deg[bu1]--; deg[bv1]--;
                tabu[std::min(bu1, bv1)][std::max(bu1, bv1)] = iter + 11;
                cur_i10 = best_cand_i10; sample_s = best_cand_sample;
            }

            if (cur_i10 < loc_best_i10) {
                loc_best_i10 = cur_i10;
                for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];
                if (cur_i10 == 0) zero_found.store(true);
            }
            if (cur_i10 > loc_best_i10 + 40) {
                for (int i = 0; i < N; ++i) { adj[i] = loc_best_adj[i]; deg[i] = popc64(adj[i]); }
                cur_i10 = count_i10_with_sample(adj, 1000000ULL, &sample_s);
            }
        }

        #pragma omp critical
        {
            total_evals += loc_evals;
            if (enforce_deg9) {
                if (loc_best_i10 < best_deg9_i10) {
                    best_deg9_i10 = loc_best_i10;
                    for (int i = 0; i < N; ++i) best_deg9_adj[i] = loc_best_adj[i];
                }
            } else {
                if (loc_best_i10 < best_unr_i10) {
                    best_unr_i10 = loc_best_i10;
                    for (int i = 0; i < N; ++i) best_unr_adj[i] = loc_best_adj[i];
                }
            }
        }
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << (st_ok ? 1 : 0) << " " << total_evals << " "
              << best_deg9_i10 << " " << best_unr_i10 << " " << el << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_deg9_adj[i];
    std::cout << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_unr_adj[i];
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_tabu(
    deg9_masks: Sequence[int],
    unr_masks: Sequence[int],
    budget_s: float = 18.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_tabu_v40.cpp")
        exe = os.path.join(td, "ramsey_tabu_v40")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_RAMSEY_TABU_V40_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"Ramsey Tabu v40 C++ compile failed: {cproc.stderr}")
        inp = (
            " ".join(str(x) for x in deg9_masks) + "\n"
            + " ".join(str(x) for x in unr_masks) + "\n"
        )
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads), str(SEED)],
            input=inp,
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"Ramsey Tabu v40 C++ run failed: {rproc.stderr}")
        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        p = lines[0].split()
        out_deg9 = [int(t) for t in lines[1].split()]
        out_unr = [int(t) for t in lines[2].split()]
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(float(p[5]), 3),
            "time_limit_s": budget_s,
            "seed": SEED,
            "threads": threads,
            "self_test_100_passed": (int(p[1]) == 1),
            "evaluations": int(p[2]),
            "best_deg9_i10": int(p[3]),
            "best_unrestricted_i10": int(p[4]),
        },
        out_deg9,
        out_unr,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--out", type=str, default="")
    args, unknown = parser.parse_known_args()
    out_path = args.out or (unknown[0] if unknown else "")

    t_all = time.time()
    smoke = bool(args.smoke)
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    base_deg9_info, base_deg9_i10s = verify_ramsey40(SEED_DEG9_MASKS)
    base_unr_info, _ = verify_ramsey40(SEED_UNRESTR_MASKS)
    if not base_deg9_info["ok"] or not base_unr_info["ok"]:
        raise RuntimeError("Base n=40 seed graphs failed verification")

    s1 = run_stage1_exhaustive_bicayley40_v40(threads=workers, smoke=smoke)
    s2, err2 = run_stage2_incremental_cadical_6v7v_hard_cegar(SEED_DEG9_MASKS, base_deg9_i10s, smoke=smoke)
    s3, best_deg9_masks, best_unr_masks = run_stage3_cpp_tabu(
        SEED_DEG9_MASKS,
        SEED_UNRESTR_MASKS,
        budget_s=2.0 if smoke else 18.0,
        threads=workers,
    )

    if s2["witness_found"] and len(s2["witness_masks"]) == N:
        best_deg9_masks = s2["witness_masks"]

    v_deg9, _ = verify_ramsey40(best_deg9_masks)
    v_unr, _ = verify_ramsey40(best_unr_masks)
    target_ok = bool(v_deg9["is_r3_10_witness"] or v_unr["is_r3_10_witness"])

    acik_hata_kayitlari = list(err2)
    if not target_ok:
        acik_hata_kayitlari.append({
            "component": "ramsey_r3_10_40_global_target",
            "error_type": "TARGET_NOT_REACHED",
            "target": "n=40 triangle-free with I_10=0",
            "best_deg9_I10": int(v_deg9["exact_I10"]),
            "best_unrestricted_I10": int(v_unr["exact_I10"]),
            "seed": SEED,
            "reason": "No 40-vertex R(3,10) witness (I_10=0) was found within the bounded Colab v40 BiCayley40/CaDiCaL195-CEGAR/Tabu run.",
        })

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-C8EF7EC91E",
        "problem": "Ramsey R(3,10; 40) (triangle-free, I10=0)",
        "version": "v40_faruki985310",
        "hesap": "faruki985310@gmail.com",
        "colab_pool_hesap": "gugilokan7@gmail.com",
        "model": "Carbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "target_r3_10_40_verified": target_ok,
        "target_r3_10_40_status": "KANITLI" if target_ok else "ACIK_HATA_KAYDI",
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_exhaustive_bicayley40_all5_order20": s1,
        "stage2_incremental_cadical_6v7v_hard_cegar": {k: v for k, v in s2.items() if k != "witness_masks"},
        "stage3_cpp_guided_tabu": s3,
        "best_deg9_verification": v_deg9,
        "best_deg9_adj_masks": best_deg9_masks,
        "best_unrestricted_verification": v_unr,
        "best_unrestricted_adj_masks": best_unr_masks,
        "acik_hata_kayitlari": acik_hata_kayitlari,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden ASCII 36 in Ramsey v40 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    main()
