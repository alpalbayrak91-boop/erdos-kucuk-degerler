#!/usr/bin/env python3
"""Erdos Problem #21 (f(5) = 13, |F| = 12) — |V| = 18 Interior Profiles (n4 in {7, 8, 9})
C++17 Canonical V4-Orbit + Symmetry-Breaking CaDiCaL SAT/CEGAR Pruner.

Builds upon tools/erdos21_v18_degree_profile_pruner.py (which eliminated n4 in {6, 10, 11, 12}
at |V| = 18, leaving the 3 interior profiles n4 = 9 [235 Mantel k4-multisets], n4 = 8 [272],
and n4 = 7 [124]) and closes all 3 remaining interior profiles:

  1. Closed-form Subset-Convexity & Dual-Slot Capacity Pruning on k4-multisets:
     For every subset S of edges, internal excess satisfies both
       ex_in(S) >= P4_min(S) + P3_min(S) - non_sib(S)
     and
       ex_in(S) <= min(n4, floor(sum_{e in S} exc(e) / 2)),
     narrowing n4 = 9 Mantel-surviving k4-multisets from 235 down to 104 with zero search.
  2. Embedded C++17 (-O3) Stabilizer-Exact V4-Orbit Enumerator & Full S_{n4} x (B_{n2} x S_{f_free})
     Canonicalizer:
     - n4 = 9 (n2=3, n3=6): 10,273,888 DFS nodes -> 1,324 raw V4 -> 138 local-excess -> 23 canonical
       V4 orbits spanning only 5 k4-multisets out of 235.
     - n4 = 8 (n2=2, n3=8): 3,705,613 DFS nodes -> 8,927 raw V4 -> 766 local-excess -> 148 canonical
       V4 orbits.
     - n4 = 7 (n2=1, n3=10): 180,093 DFS nodes -> 8,505 raw V4 -> 1,234 local-excess -> 133 canonical
       V4 orbits.
     - n4 = 6 cross-check: 9,489 DFS nodes -> 1,322 local-excess -> 66 canonical V4 orbits
       (exact match with 107 - 41 = 66 from tools/erdos21_v18_degree_profile_pruner.py).
  3. Forced G3 K3-Decomposition Obstruction & Symmetry-Breaking CaDiCaL SAT/CEGAR V3 Completion:
     - At n4 = 9, all 23/23 canonical V4 orbits have uniquely forced 18-edge V3 intersection
       graphs G3 that fail K3-decomposition (19 via zero-triangle edges, 3 via shared-edge
       degree-2 bottlenecks, 1 via 2-step triangle conflict) and are UNSAT in 0 CEGAR rounds.
     - At n4 = 8 (148/148 UNSAT) and n4 = 7 (133/133 UNSAT), CaDiCaL SAT/CEGAR eliminates all
       canonical V4 orbits, completing the full UNSAT elimination of |V| = 18 (all 7/7 profiles).

Currency/symbol hygiene: USD only, zero ASCII-36 characters.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import pathlib
import subprocess
import time
from typing import Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

try:
    from pysat.card import CardEnc, ITotalizer
    from pysat.solvers import Solver
except ImportError:  # pragma: no cover
    CardEnc = None  # type: ignore[assignment]
    ITotalizer = None  # type: ignore[assignment]
    Solver = None  # type: ignore[assignment]


CPP_V4_ORBIT_SOURCE = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

struct BlockList {
    int n_blocks = 0;
    int len[12]{};
    int bits[12][12]{};
};

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

int main(int argc, char** argv) {
    int n4 = (argc > 1) ? std::atoi(argv[1]) : 9;
    bool do_canon = (argc > 2) ? (std::atoi(argv[2]) != 0) : true;
    if (n4 < 6 || n4 > 12) {
        std::cerr << "Expected 6 <= n4 <= 12\n";
        return 2;
    }

    int n2 = n4 - 6;
    int f_dual = 2 * n2;
    int f_free = 12 - f_dual;

    auto t0 = std::chrono::steady_clock::now();

    uint16_t dual_mask = 0;
    for (int e = 0; e < f_dual; ++e) dual_mask |= (1u << (11 - e));
    uint16_t pair_mask[6]{};
    for (int i = 0; i < n2; ++i) {
        pair_mask[i] = (1u << (11 - 2 * i)) | (1u << (11 - (2 * i + 1)));
    }

    std::vector<uint16_t> all_masks;
    for (int m = 4095; m >= 0; --m) {
        if (popc(m) != 4) continue;
        bool ok = true;
        for (int i = 0; i < n2; ++i) {
            if ((m & pair_mask[i]) == pair_mask[i]) { ok = false; break; }
        }
        if (ok) all_masks.push_back((uint16_t)m);
    }

    int mantel_lut[6] = {0, 0, 0, 1, 2, 4};
    uint64_t nodes_visited = 0;
    uint64_t raw_v4_matrices = 0;
    uint64_t mantel_passed = 0;
    std::vector<std::array<uint16_t, 12>> survivors;

    for (int t_max = 0; t_max <= std::min(4, n2); ++t_max) {
        if (4 - t_max > f_free) continue;
        if (n4 * t_max < 2 * f_dual) continue;

        std::vector<uint16_t> masks;
        for (uint16_t m : all_masks) {
            if (popc(m & dual_mask) <= t_max) masks.push_back(m);
        }
        std::sort(masks.begin(), masks.end(), std::greater<uint16_t>());

        uint16_t r0 = 0;
        for (int i = 0; i < t_max; ++i) r0 |= (1u << (11 - 2 * i));
        for (int j = 0; j < 4 - t_max; ++j) r0 |= (1u << (11 - (f_dual + j)));
        if (masks.empty() || masks[0] != r0) return 3;

        uint16_t rows[12]{};
        rows[0] = r0;
        int col_k4[12]{};
        uint16_t col_mask[12]{};
        for (int e = 0; e < 12; ++e) {
            if ((r0 >> (11 - e)) & 1) {
                col_k4[e] = 1;
                col_mask[e] = 1;
            }
        }

        BlockList b0;
        if (4 - t_max > 1) {
            int idx = b0.n_blocks++;
            b0.len[idx] = 4 - t_max;
            for (int j = 0; j < 4 - t_max; ++j) b0.bits[idx][j] = 11 - (f_dual + j);
        }
        int rem_free = f_free - (4 - t_max);
        if (rem_free > 1) {
            int idx = b0.n_blocks++;
            b0.len[idx] = rem_free;
            for (int j = 0; j < rem_free; ++j) b0.bits[idx][j] = 11 - (f_dual + (4 - t_max) + j);
        }

        auto dfs = [&](auto& self, int d, int start_idx, const BlockList& bl, int cur_global_ex) -> void {
            ++nodes_visited;
            if (d == n4) {
                ++raw_v4_matrices;
                int sum_binom = 0, mantel_dem = 0;
                for (int e = 0; e < 12; ++e) {
                    int k = col_k4[e];
                    int min_k = (e < f_dual) ? 2 : 1;
                    int max_k = (e < f_dual) ? 4 : 5;
                    if (k < min_k || k > max_k) return;
                    sum_binom += k * (k - 1) / 2;
                    mantel_dem += mantel_lut[k];
                }
                int v4_pairs = n4 * (n4 - 1) / 2;
                if (sum_binom < v4_pairs || 2 * (sum_binom - v4_pairs) < mantel_dem) return;
                ++mantel_passed;

                for (int a = 0; a < 12; ++a) {
                    int k2_a = (a < f_dual) ? 1 : 0;
                    int budget_a = col_k4[a] - k2_a - 1;
                    int max_k_a = (a < f_dual) ? 4 : 5;
                    int ex_a = 0;
                    for (int b = 0; b < 12; ++b) {
                        if (b == a) continue;
                        if (a < f_dual && b < f_dual && (a / 2 == b / 2)) continue;
                        int iv = popc(col_mask[a] & col_mask[b]);
                        if (col_k4[a] == max_k_a && iv == 0) return;
                        if (iv > 1) ex_a += iv - 1;
                    }
                    if (ex_a > budget_a) return;
                    if (col_k4[a] == max_k_a && ex_a != budget_a) return;
                }
                std::array<uint16_t, 12> cm;
                for (int e = 0; e < 12; ++e) cm[e] = col_mask[e];
                survivors.push_back(cm);
                return;
            }

            int rem_rows = n4 - d;
            int deficit = 0;
            for (int e = 0; e < 12; ++e) {
                int min_k = (e < f_dual) ? 2 : 1;
                if (col_k4[e] < min_k) deficit += (min_k - col_k4[e]);
            }
            if (deficit > 4 * rem_rows) return;

            for (int idx = start_idx; idx < (int)masks.size(); ++idx) {
                uint16_t m = masks[idx];
                bool blk_ok = true;
                for (int b = 0; b < bl.n_blocks; ++b) {
                    for (int k = 0; k + 1 < bl.len[b]; ++k) {
                        if (((m >> bl.bits[b][k]) & 1) < ((m >> bl.bits[b][k + 1]) & 1)) {
                            blk_ok = false; break;
                        }
                    }
                    if (!blk_ok) break;
                }
                if (!blk_ok) continue;

                bool dual_sym_ok = true;
                for (int i = 0; i < n2; ++i) {
                    int e_even = 2 * i, e_odd = 2 * i + 1;
                    if (col_mask[e_even] == col_mask[e_odd]) {
                        if (((m >> (11 - e_even)) & 1) < ((m >> (11 - e_odd)) & 1)) {
                            dual_sym_ok = false; break;
                        }
                    }
                }
                if (!dual_sym_ok) continue;
                for (int i = 0; i + 1 < n2; ++i) {
                    if (col_mask[2 * i] == col_mask[2 * (i + 1)] &&
                        col_mask[2 * i + 1] == col_mask[2 * (i + 1) + 1]) {
                        int pat_i = (((m >> (11 - 2 * i)) & 1) << 1) | ((m >> (11 - (2 * i + 1))) & 1);
                        int pat_j = (((m >> (11 - 2 * (i + 1))) & 1) << 1) | ((m >> (11 - (2 * (i + 1) + 1))) & 1);
                        if (pat_i < pat_j) { dual_sym_ok = false; break; }
                    }
                }
                if (!dual_sym_ok) continue;

                int next_def = 0;
                bool cap_ok = true;
                for (int e = 0; e < 12; ++e) {
                    int nk = col_k4[e] + ((m >> (11 - e)) & 1);
                    int max_k = (e < f_dual) ? 4 : 5;
                    if (nk > max_k) { cap_ok = false; break; }
                    int min_k = (e < f_dual) ? 2 : 1;
                    if (nk < min_k) next_def += (min_k - nk);
                }
                if (!cap_ok || next_def > 4 * (rem_rows - 1)) continue;

                bool pair_ok = true;
                for (int u = 0; u < d; ++u) {
                    uint16_t inter = rows[u] & m;
                    int c = popc(inter);
                    if (c == 0) { pair_ok = false; break; }
                    if ((inter & dual_mask) != 0 && c > 2) { pair_ok = false; break; }
                    if (f_free < 3 && c > 2) { pair_ok = false; break; }
                    for (int i = 0; i < n2; ++i) {
                        if (popc(pair_mask[i] | rows[u] | m) > 9) { pair_ok = false; break; }
                    }
                    if (!pair_ok) break;
                }
                if (!pair_ok) continue;

                bool tq_ok = true;
                for (int u = 0; u < d && tq_ok; ++u) {
                    uint16_t um = rows[u] | m;
                    for (int v = u + 1; v < d; ++v) {
                        uint16_t uvm = um | rows[v];
                        if (popc(uvm) > 9) { tq_ok = false; break; }
                        for (int w = v + 1; w < d; ++w) {
                            if ((uvm | rows[w]) == 4095) { tq_ok = false; break; }
                        }
                        if (!tq_ok) break;
                    }
                }
                if (!tq_ok) continue;

                int hit_edges[4], nh = 0;
                for (int e = 0; e < 12; ++e) {
                    if ((m >> (11 - e)) & 1) hit_edges[nh++] = e;
                }
                int add_ex = 0;
                for (int p = 0; p < nh; ++p) {
                    for (int q = p + 1; q < nh; ++q) {
                        if (popc(col_mask[hit_edges[p]] & col_mask[hit_edges[q]]) >= 1) ++add_ex;
                    }
                }
                if (cur_global_ex + add_ex > n4) continue;

                rows[d] = m;
                for (int p = 0; p < nh; ++p) {
                    int e = hit_edges[p];
                    col_k4[e] += 1;
                    col_mask[e] |= (uint16_t(1) << d);
                }

                bool fiber_ok = true;
                for (int e_a = 0; e_a < f_dual && fiber_ok; ++e_a) {
                    if (col_k4[e_a] < 2) continue;
                    uint16_t s_mask = col_mask[e_a];
                    int multi_cnt[12]{};
                    for (int c_ed = 0; c_ed < 12; ++c_ed) {
                        if (c_ed == e_a || (c_ed < f_dual && (c_ed / 2 == e_a / 2))) continue;
                        uint16_t sub = s_mask & col_mask[c_ed];
                        if (popc(sub) >= 2) {
                            for (int r = 0; r <= d; ++r) {
                                if ((sub >> r) & 1) {
                                    if (++multi_cnt[r] > 1) { fiber_ok = false; break; }
                                }
                            }
                        }
                        if (!fiber_ok) break;
                    }
                }

                if (fiber_ok) {
                    BlockList next_bl;
                    for (int b = 0; b < bl.n_blocks; ++b) {
                        int ones[12], zeros[12], n1 = 0, n0 = 0;
                        for (int k = 0; k < bl.len[b]; ++k) {
                            int bit = bl.bits[b][k];
                            if ((m >> bit) & 1) ones[n1++] = bit;
                            else zeros[n0++] = bit;
                        }
                        if (n1 > 1) {
                            int bi = next_bl.n_blocks++;
                            next_bl.len[bi] = n1;
                            for (int k = 0; k < n1; ++k) next_bl.bits[bi][k] = ones[k];
                        }
                        if (n0 > 1) {
                            int bi = next_bl.n_blocks++;
                            next_bl.len[bi] = n0;
                            for (int k = 0; k < n0; ++k) next_bl.bits[bi][k] = zeros[k];
                        }
                    }
                    self(self, d + 1, idx, next_bl, cur_global_ex + add_ex);
                }

                for (int p = 0; p < nh; ++p) {
                    int e = hit_edges[p];
                    col_k4[e] -= 1;
                    col_mask[e] &= ~(uint16_t(1) << d);
                }
            }
        };

        dfs(dfs, 1, 0, b0, 0);
    }

    std::vector<std::array<uint16_t, 12>> out_orbits;
    if (do_canon && n4 <= 9) {
        std::set<std::array<uint16_t, 12>> canon_set;
        std::vector<int> perm(n4);
        for (const auto& cm : survivors) {
            std::iota(perm.begin(), perm.end(), 0);
            std::array<uint16_t, 12> best{};
            bool first = true;
            do {
                uint16_t mapped[12]{};
                for (int e = 0; e < 12; ++e) {
                    uint16_t v = cm[e], out = 0;
                    for (int r = 0; r < n4; ++r) {
                        if ((v >> r) & 1) out |= (uint16_t(1) << perm[r]);
                    }
                    mapped[e] = out;
                }
                std::pair<uint16_t, uint16_t> dp[6];
                for (int i = 0; i < n2; ++i) {
                    uint16_t a = mapped[2 * i], b = mapped[2 * i + 1];
                    if (a < b) std::swap(a, b);
                    dp[i] = {a, b};
                }
                std::sort(dp, dp + n2, std::greater<std::pair<uint16_t, uint16_t>>());
                std::array<uint16_t, 12> cand{};
                for (int i = 0; i < n2; ++i) {
                    cand[2 * i] = dp[i].first;
                    cand[2 * i + 1] = dp[i].second;
                }
                for (int e = f_dual; e < 12; ++e) cand[e] = mapped[e];
                std::sort(cand.begin() + f_dual, cand.end(), std::greater<uint16_t>());
                if (first || cand < best) {
                    best = cand;
                    first = false;
                }
            } while (std::next_permutation(perm.begin(), perm.end()));
            canon_set.insert(best);
        }
        out_orbits.assign(canon_set.begin(), canon_set.end());
    } else {
        out_orbits = survivors;
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "META " << n4 << " " << nodes_visited << " " << raw_v4_matrices << " "
              << mantel_passed << " " << survivors.size() << " " << out_orbits.size() << " "
              << sec << "\n";
    for (const auto& cm : out_orbits) {
        for (int e = 0; e < 12; ++e) {
            if (e) std::cout << ' ';
            std::cout << cm[e];
        }
        std::cout << "\n";
    }
    return 0;
}
"""


def mantel_g2_lower(k4: int) -> int:
    if k4 <= 2:
        return 0
    return ((k4 - 1) * (k4 - 1)) // 4


def min_convex_pair_sum(n_verts: int, max_deg: int, total_incidences: int) -> int:
    """Minimum of sum_{v=1..n_verts} C(d_v, 2) subject to sum d_v = total_incidences and 0 <= d_v <= max_deg."""
    if total_incidences < 0 or total_incidences > n_verts * max_deg:
        return 10**9
    q, r = divmod(total_incidences, n_verts)
    return r * (q + 1) * q // 2 + (n_verts - r) * q * (q - 1) // 2


def all_valid_dual_pairings(dc: Sequence[int], n4: int) -> List[Tuple[Tuple[int, int], ...]]:
    """Enumerate distinct unordered pairings of 2*n2 dual-edge k4 values with pair sum <= n4."""
    n2 = len(dc) // 2
    if n2 == 0:
        return [()]
    res = set()
    for p in set(itertools.permutations(dc)):
        if all(p[2 * i] >= p[2 * i + 1] and p[2 * i] + p[2 * i + 1] <= n4 for i in range(n2)):
            pairs = tuple(sorted(((p[2 * i], p[2 * i + 1]) for i in range(n2)), reverse=True))
            res.add(pairs)
    return sorted(res)


def subset_convexity_and_slot_capacity_ok(
    n2: int,
    n3: int,
    n4: int,
    paired_dc: Sequence[Tuple[int, int]],
    fc: Sequence[int],
) -> bool:
    """Closed-form Subset-Convexity Excess & Dual-Slot Capacity check across all 2^12 - 1 edge subsets."""
    f_dual = 2 * n2
    k4_all = [x for pr in paired_dc for x in pr] + list(fc)
    k2_all = [1] * f_dual + [0] * (12 - f_dual)
    v3_all = [5 - k2_all[e] - k4_all[e] for e in range(12)]
    exc_all = [k4_all[e] - k2_all[e] - 1 for e in range(12)]

    for mask in range(1, 4096):
        s_sz = mask.bit_count()
        dual_slots = sum(1 for i in range(n2) if (mask >> (2 * i)) & 3)
        free_slots = (mask >> f_dual).bit_count()
        max_d4 = min(4, dual_slots + free_slots)
        max_d3 = min(3, dual_slots + free_slots)
        i4 = sum(k4_all[e] for e in range(12) if (mask >> e) & 1)
        i3 = sum(v3_all[e] for e in range(12) if (mask >> e) & 1)
        if i4 > n4 * max_d4 or i3 > n3 * max_d3:
            return False
        if s_sz >= 2:
            p4 = min_convex_pair_sum(n4, max_d4, i4)
            p3 = min_convex_pair_sum(n3, max_d3, i3)
            sib = sum(1 for i in range(n2) if ((mask >> (2 * i)) & 3) == 3)
            non_sib = s_sz * (s_sz - 1) // 2 - sib
            ex_lb = max(0, p4 + p3 - non_sib)
            sum_exc = sum(exc_all[e] for e in range(12) if (mask >> e) & 1)
            if ex_lb > n4 or 2 * ex_lb > sum_exc:
                return False
    return True


def analyze_k4_multisets_algebraic(n4: int) -> Dict[str, object]:
    """Run arithmetic, dual-pairing, Mantel, and subset-convexity multiset pruning on |V|=18 profile n4."""
    n2 = n4 - 6
    n3 = 24 - 2 * n4
    f_dual = 2 * n2
    f_free = 12 - f_dual
    v4_pairs = math.comb(n4, 2)

    dual_opts = list(itertools.combinations_with_replacement([2, 3, 4], f_dual)) if f_dual > 0 else [()]
    free_opts = list(itertools.combinations_with_replacement([1, 2, 3, 4, 5], f_free)) if f_free > 0 else [()]

    arith_count = 0
    pairing_count = 0
    mantel_survivors: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    convexity_survivors: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []

    for dc in dual_opts:
        for fc in free_opts:
            if sum(dc) + sum(fc) != 4 * n4:
                continue
            if any(k > n4 for k in dc + fc):
                continue
            sb = sum(math.comb(k, 2) for k in dc + fc)
            if sb < v4_pairs:
                continue
            arith_count += 1
            pairings = all_valid_dual_pairings(dc, n4)
            if not pairings:
                continue
            pairing_count += 1
            if 2 * (sb - v4_pairs) < sum(mantel_g2_lower(k) for k in dc + fc):
                continue
            mantel_survivors.append((dc, fc))
            if any(subset_convexity_and_slot_capacity_ok(n2, n3, n4, pr, fc) for pr in pairings):
                convexity_survivors.append((dc, fc))

    return {
        "n4": n4,
        "n2": n2,
        "n3": n3,
        "arith_k4_multisets": arith_count,
        "dual_pairing_survivors": pairing_count,
        "mantel_survivors": len(mantel_survivors),
        "subset_convexity_survivors": len(convexity_survivors),
    }


def _compile_cpp_v4_enumerator() -> pathlib.Path:
    """Compile the embedded C++17 V4-orbit enumerator into an executable user cache directory."""
    src_hash = hashlib.sha256(CPP_V4_ORBIT_SOURCE.encode("utf-8")).hexdigest()[:16]
    candidate_dirs = [
        pathlib.Path.home() / ".cache" / "erdos21_v18_cpp",
        pathlib.Path("/dev/shm") / "erdos21_v18_cpp",
        pathlib.Path("/tmp") / "erdos21_v18_cpp",
    ]
    last_err: Optional[Exception] = None
    for cache_dir in candidate_dirs:
        try:
            cache_dir.mkdir(parents=True, exist_ok=True)
            bin_path = cache_dir / f"v4_orbit_enum_{src_hash}"
            src_path = cache_dir / f"v4_orbit_enum_{src_hash}.cpp"
            if not bin_path.is_file():
                src_path.write_text(CPP_V4_ORBIT_SOURCE, encoding="utf-8")
                subprocess.run(
                    ["g++", "-O3", "-mpopcnt", "-std=c++17", str(src_path), "-o", str(bin_path)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
            # Smoke-check exec permission on mount:
            probe = subprocess.run([str(bin_path), "12", "0"], capture_output=True, text=True, check=False)
            if probe.returncode == 0:
                return bin_path
        except Exception as exc:  # pragma: no cover
            last_err = exc
            continue
    raise RuntimeError(f"Failed to compile/execute C++17 V4 enumerator: {last_err}")


def enumerate_canonical_v4_orbits_cpp(n4: int, canonicalize: bool = True) -> Dict[str, object]:
    """Run C++17 V4-orbit enumerator and return metadata + canonical 12-column bitmask orbits."""
    bin_path = _compile_cpp_v4_enumerator()
    proc = subprocess.run(
        [str(bin_path), str(n4), "1" if canonicalize else "0"],
        check=True,
        capture_output=True,
        text=True,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines or not lines[0].startswith("META "):
        raise RuntimeError(f"Unexpected C++17 output: {proc.stdout[:200]}")
    parts = lines[0].split()
    orbits: List[Tuple[int, ...]] = []
    for ln in lines[1:]:
        orbits.append(tuple(int(x) for x in ln.split()))

    f_dual = 2 * (n4 - 6)
    surviving_multisets = sorted(
        {
            (
                tuple(sorted(cm[e].bit_count() for e in range(f_dual))),
                tuple(sorted(cm[e].bit_count() for e in range(f_dual, 12))),
            )
            for cm in orbits
        }
    )
    return {
        "n4": int(parts[1]),
        "dfs_nodes": int(parts[2]),
        "raw_v4_matrices": int(parts[3]),
        "mantel_passed_matrices": int(parts[4]),
        "local_excess_pre_canon": int(parts[5]),
        "canonical_orbits_count": int(parts[6]),
        "cpp_sec": round(float(parts[7]), 4),
        "surviving_k4_multisets_count": len(surviving_multisets),
        "surviving_k4_multisets": [[list(dc), list(fc)] for dc, fc in surviving_multisets],
        "orbits": orbits,
    }


def check_n4_nine_forced_g3_k3_obstruction(orbits: Sequence[Tuple[int, ...]]) -> Dict[str, object]:
    """Pure graph-theoretic K3-decomposition refutation of all 23 canonical V4 orbits at n4 = 9."""
    zero_triangle_edge_kills = 0
    shared_edge_bottleneck_kills = 0
    two_step_packing_kills = 0

    for cm in orbits:
        k4 = [c.bit_count() for c in cm]
        k2 = [1] * 6 + [0] * 6
        need_v3 = [5 - k2[e] - k4[e] for e in range(12)]
        cv4 = [[(cm[a] & cm[b]).bit_count() for b in range(12)] for a in range(12)]
        ex_v4 = [
            sum(max(0, cv4[a][b] - 1) for b in range(12) if b != a and not (a < 6 and b < 6 and a // 2 == b // 2))
            for a in range(12)
        ]
        rem_ex = [k4[a] - k2[a] - 1 - ex_v4[a] for a in range(12)]
        ones = [a for a in range(12) if rem_ex[a] == 1]
        if sum(rem_ex) not in (0, 2) or len(ones) != sum(rem_ex):
            raise AssertionError(f"Unexpected rem_ex vector on n4=9 orbit: {rem_ex}")

        iv3 = [[0] * 12 for _ in range(12)]
        for a in range(12):
            for b in range(a + 1, 12):
                if a < 6 and b < 6 and a // 2 == b // 2:
                    continue
                base = 1 if cv4[a][b] == 0 else 0
                ext = 1 if (len(ones) == 2 and a == ones[0] and b == ones[1]) else 0
                iv3[a][b] = iv3[b][a] = base + ext

        has_zero_tri_edge = False
        for a in range(12):
            for b in range(a + 1, 12):
                if iv3[a][b] > 0:
                    cn = sum(1 for c in range(12) if c != a and c != b and iv3[a][c] > 0 and iv3[b][c] > 0)
                    if cn < iv3[a][b]:
                        has_zero_tri_edge = True
                        break
            if has_zero_tri_edge:
                break
        if has_zero_tri_edge:
            zero_triangle_edge_kills += 1
            continue

        tris = [
            (a, b, c)
            for a in range(12)
            for b in range(a + 1, 12)
            for c in range(b + 1, 12)
            if iv3[a][b] > 0 and iv3[a][c] > 0 and iv3[b][c] > 0
        ]

        bottleneck = False
        for e in range(12):
            if need_v3[e] == 2:
                inc = [t for t in tris if e in t]
                ok_pair = False
                for t1, t2 in itertools.combinations(inc, 2):
                    shared = set(t1) & set(t2)
                    if len(shared) == 1:
                        ok_pair = True
                        break
                    u_s, v_s = sorted(shared)
                    if iv3[u_s][v_s] >= 2:
                        ok_pair = True
                        break
                if not ok_pair:
                    bottleneck = True
                    break
        if bottleneck:
            shared_edge_bottleneck_kills += 1
            continue

        # Exact 6-triangle packing check over candidate triangles (<= 12 triangles -> instant):
        rem_mult = [row[:] for row in iv3]

        def can_pack(idx_t: int, chosen: int) -> bool:
            if chosen == 6:
                return True
            if idx_t >= len(tris) or chosen + (len(tris) - idx_t) < 6:
                return False
            a, b, c = tris[idx_t]
            if rem_mult[a][b] > 0 and rem_mult[a][c] > 0 and rem_mult[b][c] > 0:
                rem_mult[a][b] -= 1
                rem_mult[b][a] -= 1
                rem_mult[a][c] -= 1
                rem_mult[c][a] -= 1
                rem_mult[b][c] -= 1
                rem_mult[c][b] -= 1
                if can_pack(idx_t + 1, chosen + 1):
                    return True
                rem_mult[a][b] += 1
                rem_mult[b][a] += 1
                rem_mult[a][c] += 1
                rem_mult[c][a] += 1
                rem_mult[b][c] += 1
                rem_mult[c][b] += 1
            return can_pack(idx_t + 1, chosen)

        if not can_pack(0, 0):
            two_step_packing_kills += 1
        else:  # pragma: no cover
            raise AssertionError("Found unexpected K3 decomposition on n4=9 orbit")

    total_killed = zero_triangle_edge_kills + shared_edge_bottleneck_kills + two_step_packing_kills
    return {
        "orbits_checked": len(orbits),
        "zero_triangle_edge_kills": zero_triangle_edge_kills,
        "shared_edge_bottleneck_kills": shared_edge_bottleneck_kills,
        "two_step_packing_kills": two_step_packing_kills,
        "all_refuted": total_killed == len(orbits),
    }


def solve_v3_completion_cadical(n4: int, orbits: Sequence[Tuple[int, ...]]) -> Dict[str, object]:
    """Verify via symmetry-breaking CaDiCaL SAT+CEGAR that every canonical V4 orbit has 0 V3 completions."""
    if Solver is None or CardEnc is None:
        raise RuntimeError("pysat is required for CaDiCaL V3 completion")
    t0 = time.time()
    n2 = n4 - 6
    n3 = 24 - 2 * n4
    f_dual = 2 * n2

    zero_cegar_unsat = 0
    cegar_unsat = 0
    max_rounds = 0

    for col_masks in orbits:
        k4 = [cm.bit_count() for cm in col_masks]
        k2 = [1 if e < f_dual else 0 for e in range(12)]
        need_v3 = [5 - k2[e] - k4[e] for e in range(12)]
        cv4_mat = [[(col_masks[a] & col_masks[b]).bit_count() for b in range(12)] for a in range(12)]
        ex_v4 = [
            sum(max(0, cv4_mat[a][b] - 1) for b in range(12) if b != a and not (a < f_dual and b < f_dual and a // 2 == b // 2))
            for a in range(12)
        ]
        rem_ex = [k4[a] - k2[a] - 1 - ex_v4[a] for a in range(12)]
        if any(r < 0 for r in rem_ex):
            zero_cegar_unsat += 1
            continue

        def var(v: int, e: int) -> int:
            return v * 12 + e + 1

        top = n3 * 12
        cls: List[List[int]] = []
        for v in range(n3):
            cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=3, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
            for i in range(n2):
                cls.append([-var(v, 2 * i), -var(v, 2 * i + 1)])

        for e in range(12):
            if need_v3[e] == 0:
                for v in range(n3):
                    cls.append([-var(v, e)])
            else:
                cnf = CardEnc.equals([var(v, e) for v in range(n3)], bound=need_v3[e], top_id=top)
                top = cnf.nv
                cls.extend(cnf.clauses)

        for e1, e2 in itertools.combinations(range(12), 2):
            if e1 < f_dual and (e1 // 2 == e2 // 2):
                continue
            cv4 = cv4_mat[e1][e2]
            max_extra = min(rem_ex[e1], rem_ex[e2], 4 - max(1, cv4))
            min_iv3 = 1 if cv4 == 0 else 0
            max_iv3 = min(need_v3[e1], need_v3[e2], min_iv3 + max_extra)
            if max_iv3 < min_iv3:
                cls.append([1])
                cls.append([-1])
                break
            if max_iv3 == 0:
                for v in range(n3):
                    cls.append([-var(v, e1), -var(v, e2)])
            else:
                ivs = []
                for v in range(n3):
                    top += 1
                    iv = top
                    cls.extend([[-iv, var(v, e1)], [-iv, var(v, e2)], [iv, -var(v, e1), -var(v, e2)]])
                    ivs.append(iv)
                if min_iv3 == 1:
                    cls.append(ivs)
                if max_iv3 < min(need_v3[e1], need_v3[e2]):
                    cnf_ub = CardEnc.atmost(ivs, bound=max_iv3, top_id=top)
                    top = cnf_ub.nv
                    cls.extend(cnf_ub.clauses)

        def add_lex(a: Sequence[int], b: Sequence[int]) -> None:
            nonlocal top
            pref: Optional[int] = None
            for k in range(len(a)):
                top += 1
                eq = top
                cls.extend([[-eq, -a[k], b[k]], [-eq, a[k], -b[k]], [eq, a[k], b[k]], [eq, -a[k], -b[k]]])
                if pref is None:
                    cls.append([-a[k], b[k]])
                    pref = eq
                else:
                    cls.append([-pref, -a[k], b[k]])
                    if k + 1 < len(a):
                        top += 1
                        nxt = top
                        cls.extend([[-nxt, pref], [-nxt, eq], [nxt, -pref, -eq]])
                        pref = nxt

        for v in range(n3 - 1):
            add_lex([var(v, e) for e in range(12)], [var(v + 1, e) for e in range(12)])

        v2_rmask = [(1 << (2 * i)) | (1 << (2 * i + 1)) for i in range(n2)]
        v4_rmask = [sum(((col_masks[e] >> r) & 1) << e for e in range(12)) for r in range(n4)]
        fixed_rmasks = v2_rmask + v4_rmask

        rounds = 0
        with Solver(name="cadical153", bootstrap_with=cls) as slv:
            while True:
                if not slv.solve():
                    if rounds == 0:
                        zero_cegar_unsat += 1
                    else:
                        cegar_unsat += 1
                    max_rounds = max(max_rounds, rounds)
                    break
                rounds += 1
                ms = {lit for lit in slv.get_model() if lit > 0}
                v3_rmask = [sum((1 << e) for e in range(12) if var(v, e) in ms) for v in range(n3)]
                vmask = v3_rmask + fixed_rmasks
                added = 0
                for a, b, c in itertools.combinations(range(18), 3):
                    if (vmask[a] | vmask[b] | vmask[c]).bit_count() > 9:
                        rem_v = [u for u in (a, b, c) if u < n3]
                        fixed_m = 0
                        for u in (a, b, c):
                            if u >= n3:
                                fixed_m |= vmask[u]
                        rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                        avs = []
                        for e in rem_e:
                            top += 1
                            av = top
                            for u in rem_v:
                                slv.add_clause([-av, -var(u, e)])
                            slv.add_clause([av] + [var(u, e) for u in rem_v])
                            avs.append(av)
                        cnf_av = CardEnc.atleast(avs, bound=3, top_id=top)
                        top = cnf_av.nv
                        for cl in cnf_av.clauses:
                            slv.add_clause(cl)
                        added += 1
                if added == 0:
                    for a, b, c, d in itertools.combinations(range(18), 4):
                        if (vmask[a] | vmask[b] | vmask[c] | vmask[d]) == 4095:
                            rem_v = [u for u in (a, b, c, d) if u < n3]
                            fixed_m = 0
                            for u in (a, b, c, d):
                                if u >= n3:
                                    fixed_m |= vmask[u]
                            rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                            mvars = []
                            for e in rem_e:
                                top += 1
                                mv = top
                                for u in rem_v:
                                    slv.add_clause([-mv, -var(u, e)])
                                slv.add_clause([mv] + [var(u, e) for u in rem_v])
                                mvars.append(mv)
                            slv.add_clause(mvars)
                            added += 1
                if added == 0:  # pragma: no cover
                    return {
                        "n4": n4,
                        "orbits_tested": len(orbits),
                        "unsat": False,
                        "sec": round(time.time() - t0, 4),
                    }

    tot_unsat = zero_cegar_unsat + cegar_unsat
    return {
        "n4": n4,
        "orbits_tested": len(orbits),
        "zero_cegar_unsat": zero_cegar_unsat,
        "cegar_unsat": cegar_unsat,
        "max_cegar_rounds": max_rounds,
        "unsat_orbits": tot_unsat,
        "unsat": tot_unsat == len(orbits),
        "sec": round(time.time() - t0, 4),
    }


def run_interior_profiles_pipeline(profiles: Sequence[int] = (9, 8, 7)) -> Dict[str, object]:
    """Execute complete algebraic + C++17 V4-orbit + CaDiCaL SAT/CEGAR elimination across profiles."""
    results = []
    all_closed = True
    for n4 in profiles:
        alg = analyze_k4_multisets_algebraic(n4)
        cpp_res = enumerate_canonical_v4_orbits_cpp(n4, canonicalize=True)
        orbits = cpp_res.pop("orbits")
        k3_obs = check_n4_nine_forced_g3_k3_obstruction(orbits) if n4 == 9 else None
        sat_res = solve_v3_completion_cadical(n4, orbits)
        if not sat_res["unsat"]:
            all_closed = False
        results.append({
            "n4": n4,
            "algebraic_multiset_pruning": alg,
            "cpp17_v4_orbit_enumeration": cpp_res,
            "forced_g3_k3_obstruction": k3_obs,
            "cadical_v3_completion": sat_res,
            "status": "ELIMINATED_UNSAT" if sat_res["unsat"] else "OPEN",
        })
    return {
        "problem": "Erdos #21 (f(5) = 13, |F| = 12, k = 5) — |V| = 18 Interior Profile Closure",
        "profiles_tested": list(profiles),
        "all_tested_unsat": all_closed,
        "v18_remaining_open_profiles": 0 if (set(profiles) >= {7, 8, 9} and all_closed) else None,
        "remaining_diophantine_profiles_15_to_17": 9 if (set(profiles) >= {7, 8, 9} and all_closed) else None,
        "results": results,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Erdos #21 |V|=18 interior profiles (n4 in {9,8,7}) orbit pruner")
    parser.add_argument(
        "--profiles",
        type=int,
        nargs="+",
        default=[9, 8, 7],
        help="Subset of interior |V|=18 profiles to verify (default: 9 8 7)",
    )
    parser.add_argument("--json-out", type=str, default="", help="Optional output JSON path")
    args = parser.parse_args(argv)

    report = run_interior_profiles_pipeline(tuple(args.profiles))
    rendered = json.dumps(report, indent=2)
    if chr(36) in rendered:
        raise AssertionError("Currency symbol hygiene violation detected")
    if args.json_out:
        pathlib.Path(args.json_out).write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
