#!/usr/bin/env python3
"""Erdos Problem #21 (f(5) = 13, |F| = 12, k = 5) — Complete Closure of All 9 Remaining
Diophantine Profiles Across 15 <= |V| <= 17.

Closes all 9 profiles left after the |V| = 18 (7/7 UNSAT) and |V| >= 19 eliminations:
  1. Closed-form Mantel Elimination (0-search):
     - |V| = 15, n4 = 15 (n2 = 0, n3 = 0): 2 * (120 - 105) = 30 < 48.
     - |V| = 16, n4 = 14 (n2 = 2, n3 = 0): 2 * (104 - 91) = 26 < 40.
     - |V| = 17, n4 = 13 (n2 = 4, n3 = 0): 2 * (88 - 78) = 20 < 32.
  2. Closed-form Subset-Convexity & Dual-Slot Capacity Elimination (0-search):
     - |V| = 16, n4 = 13 (n2 = 1, n3 = 2): 1 Mantel -> 0 Subset-Convexity.
     - |V| = 17, n4 = 12 (n2 = 3, n3 = 2): 2 Mantel -> 0 Subset-Convexity.
  3. Zero-Excess V3 Pigeonhole Elimination (0-search):
     - |V| = 16, n4 = 12 (n2 = 0, n3 = 4): unique Subset-Convexity survivor
       (1, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5) has k4(e0) = 1 => k3(e0) = 4, budget = 0,
       requiring 8 distinct V3-covered edges outside e0 while only 4 edges have k3 > 0.
  4. C++17 (-O3 -mpopcnt) V4-Orbit DFS Zero-Survivor Elimination:
     - |V| = 17, n4 = 11 (n2 = 2, n3 = 4): t_max = 2 (1,041,265 nodes, raw = 0) and
       t_max = 1 (2,002,266 nodes, raw = 0).
     - |V| = 17, n4 = 10 (n2 = 1, n3 = 6): unique t_max = 1 (1,037,040 nodes, raw = 0).
  5. C++17 V4-Orbit DFS + CaDiCaL SAT/CEGAR V3 Completion:
     - |V| = 17, n4 = 9 (n2 = 0, n3 = 8): t_max = 0 (981,690 nodes -> 3,127 raw V4 ->
       1,113 local-excess V4); CaDiCaL SAT/CEGAR eliminates 1,113/1,113
       (738 in 0 rounds, 375 in 1 round, sat_found = 0).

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
    from pysat.card import CardEnc
    from pysat.solvers import Solver
except ImportError:  # pragma: no cover
    CardEnc = None  # type: ignore[assignment]
    Solver = None  # type: ignore[assignment]


CPP_V17_V4_SOURCE = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

struct BlockList {
    int n_blocks = 0;
    int len[12]{};
    int bits[12][12]{};
};

static inline int popc(uint32_t x) { return __builtin_popcount(x); }

int main(int argc, char** argv) {
    int V = (argc > 1) ? std::atoi(argv[1]) : 17;
    int n4 = (argc > 2) ? std::atoi(argv[2]) : 9;
    int t_max = (argc > 3) ? std::atoi(argv[3]) : 0;
    int print_survivors = (argc > 4) ? std::atoi(argv[4]) : 1;

    int n2 = n4 + 3 * V - 60;
    int n3 = V - n2 - n4;
    if (n2 < 0 || n3 < 0 || n2 > 6) {
        std::cerr << "Invalid profile V=" << V << " n4=" << n4 << "\n";
        return 2;
    }
    int f_dual = 2 * n2;
    int f_free = 12 - f_dual;
    int global_ex_cap = (1 * n2 + 3 * n3 + 6 * n4) - 66;
    auto t0 = std::chrono::steady_clock::now();

    uint16_t dual_mask = 0;
    for (int e = 0; e < f_dual; ++e) dual_mask |= (1u << (11 - e));
    uint16_t pair_mask[6]{};
    for (int i = 0; i < n2; ++i) {
        pair_mask[i] = (1u << (11 - 2 * i)) | (1u << (11 - (2 * i + 1)));
    }

    std::vector<uint16_t> masks;
    for (int m = 4095; m >= 0; --m) {
        if (popc(m) != 4) continue;
        bool ok = true;
        for (int i = 0; i < n2; ++i) {
            if ((m & pair_mask[i]) == pair_mask[i]) { ok = false; break; }
        }
        if (ok && popc(m & dual_mask) <= t_max) masks.push_back((uint16_t)m);
    }
    std::sort(masks.begin(), masks.end(), std::greater<uint16_t>());

    uint16_t r0 = 0;
    for (int i = 0; i < t_max; ++i) r0 |= (1u << (11 - 2 * i));
    for (int j = 0; j < 4 - t_max; ++j) r0 |= (1u << (11 - (f_dual + j)));

    uint16_t rows[16]{};
    rows[0] = r0;
    int col_k4[12]{};
    int ex_arr[12]{};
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
        for (int j = 0; j < rem_free; ++j) b0.bits[idx][j] = 11 - (f_dual + 4 - t_max + j);
    }

    int mantel_lut[6] = {0, 0, 0, 1, 2, 4};
    uint64_t nodes = 0, raw = 0, mp = 0;
    std::vector<std::array<uint16_t, 12>> survivors;

    auto dfs = [&](auto& self, int d, int start_idx, const BlockList& bl, int cur_ex) -> void {
        ++nodes;
        if (d == n4) {
            ++raw;
            int sb = 0, md = 0;
            for (int e = 0; e < 12; ++e) {
                int k = col_k4[e];
                int min_k = (e < f_dual) ? 2 : 1;
                int max_k = (e < f_dual) ? 4 : 5;
                if (k < min_k || k > max_k) return;
                sb += k * (k - 1) / 2;
                md += mantel_lut[k];
            }
            int vp = n4 * (n4 - 1) / 2;
            if (sb < vp || 2 * (sb - vp) < md) return;
            ++mp;
            for (int a = 0; a < 12; ++a) {
                int k2_a = (a < f_dual) ? 1 : 0;
                int bud = col_k4[a] - k2_a - 1;
                int max_k = (a < f_dual) ? 4 : 5;
                if (ex_arr[a] > bud || (col_k4[a] == max_k && ex_arr[a] != bud)) return;
                if (col_k4[a] == max_k) {
                    for (int b = 0; b < 12; ++b) {
                        if (b != a && !(a < f_dual && b < f_dual && a / 2 == b / 2) &&
                            (col_mask[a] & col_mask[b]) == 0) {
                            return;
                        }
                    }
                }
            }
            std::array<uint16_t, 12> cm;
            for (int e = 0; e < 12; ++e) cm[e] = col_mask[e];
            survivors.push_back(cm);
            return;
        }

        int rem_rows = n4 - d;
        int def = 0;
        for (int e = 0; e < 12; ++e) {
            int mk = (e < f_dual) ? 2 : 1;
            if (col_k4[e] < mk) def += mk - col_k4[e];
        }
        if (def > 4 * rem_rows) return;

        for (int idx = start_idx; idx < (int)masks.size(); ++idx) {
            uint16_t m = masks[idx];
            bool blk_ok = true;
            for (int b = 0; b < bl.n_blocks && blk_ok; ++b) {
                for (int k = 0; k + 1 < bl.len[b]; ++k) {
                    if (((m >> bl.bits[b][k]) & 1) < ((m >> bl.bits[b][k + 1]) & 1)) {
                        blk_ok = false; break;
                    }
                }
            }
            if (!blk_ok) continue;

            bool ds_ok = true;
            for (int i = 0; i < n2; ++i) {
                if (col_mask[2 * i] == col_mask[2 * i + 1] &&
                    ((m >> (11 - 2 * i)) & 1) < ((m >> (11 - (2 * i + 1))) & 1)) {
                    ds_ok = false; break;
                }
            }
            if (!ds_ok) continue;
            for (int i = 0; i + 1 < n2; ++i) {
                if (col_mask[2 * i] == col_mask[2 * (i + 1)] &&
                    col_mask[2 * i + 1] == col_mask[2 * (i + 1) + 1]) {
                    int p1 = (((m >> (11 - 2 * i)) & 1) << 1) | ((m >> (11 - (2 * i + 1))) & 1);
                    int p2 = (((m >> (11 - 2 * (i + 1))) & 1) << 1) | ((m >> (11 - (2 * (i + 1) + 1))) & 1);
                    if (p1 < p2) { ds_ok = false; break; }
                }
            }
            if (!ds_ok) continue;

            int nd = 0;
            bool cap_ok = true;
            for (int e = 0; e < 12; ++e) {
                int nk = col_k4[e] + ((m >> (11 - e)) & 1);
                int mx = (e < f_dual) ? 4 : 5;
                int mn = (e < f_dual) ? 2 : 1;
                if (nk > mx) { cap_ok = false; break; }
                if (nk < mn) nd += mn - nk;
            }
            if (!cap_ok || nd > 4 * (rem_rows - 1)) continue;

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

            int hit[4], nh = 0;
            for (int e = 0; e < 12; ++e) if ((m >> (11 - e)) & 1) hit[nh++] = e;
            int add_ex = 0;
            for (int p = 0; p < nh; ++p) {
                for (int q = p + 1; q < nh; ++q) {
                    if (col_mask[hit[p]] & col_mask[hit[q]]) ++add_ex;
                }
            }
            if (cur_ex + add_ex > global_ex_cap) continue;

            bool ex_ok = true;
            for (int p = 0; p < nh; ++p) {
                int a = hit[p];
                int mx_k = (a < f_dual) ? 4 : 5;
                int max_fin_k = std::min(mx_k, col_k4[a] + 1 + (rem_rows - 1));
                int max_bud = max_fin_k - ((a < f_dual) ? 1 : 0) - 1;
                int delta_a = 0;
                for (int q = 0; q < nh; ++q) {
                    if (q != p && (col_mask[a] & col_mask[hit[q]])) ++delta_a;
                }
                if (ex_arr[a] + delta_a > max_bud) { ex_ok = false; break; }
            }
            if (!ex_ok) continue;

            rows[d] = m;
            for (int p = 0; p < nh; ++p) {
                int a = hit[p];
                for (int q = p + 1; q < nh; ++q) {
                    int b = hit[q];
                    if (col_mask[a] & col_mask[b]) { ex_arr[a]++; ex_arr[b]++; }
                }
            }
            for (int p = 0; p < nh; ++p) {
                col_k4[hit[p]]++;
                col_mask[hit[p]] |= (uint16_t(1) << d);
            }

            bool fib_ok = true;
            for (int ea = 0; ea < f_dual && fib_ok; ++ea) {
                if (col_k4[ea] < 2) continue;
                uint16_t sm = col_mask[ea];
                int mc[16]{};
                for (int ce = 0; ce < 12; ++ce) {
                    if (ce == ea || (ce < f_dual && ce / 2 == ea / 2)) continue;
                    uint16_t sub = sm & col_mask[ce];
                    if (popc(sub) >= 2) {
                        for (int r = 0; r <= d; ++r) {
                            if ((sub >> r) & 1) {
                                if (++mc[r] > 1) { fib_ok = false; break; }
                            }
                        }
                    }
                    if (!fib_ok) break;
                }
            }

            if (fib_ok) {
                BlockList nbl;
                for (int b = 0; b < bl.n_blocks; ++b) {
                    int o[12], z[12], n1 = 0, n0 = 0;
                    for (int k = 0; k < bl.len[b]; ++k) {
                        int bit = bl.bits[b][k];
                        if ((m >> bit) & 1) o[n1++] = bit;
                        else z[n0++] = bit;
                    }
                    if (n1 > 1) {
                        int bi = nbl.n_blocks++;
                        nbl.len[bi] = n1;
                        for (int k = 0; k < n1; ++k) nbl.bits[bi][k] = o[k];
                    }
                    if (n0 > 1) {
                        int bi = nbl.n_blocks++;
                        nbl.len[bi] = n0;
                        for (int k = 0; k < n0; ++k) nbl.bits[bi][k] = z[k];
                    }
                }
                self(self, d + 1, idx, nbl, cur_ex + add_ex);
            }

            for (int p = 0; p < nh; ++p) {
                col_k4[hit[p]]--;
                col_mask[hit[p]] &= ~(uint16_t(1) << d);
            }
            for (int p = 0; p < nh; ++p) {
                int a = hit[p];
                for (int q = p + 1; q < nh; ++q) {
                    int b = hit[q];
                    if (col_mask[a] & col_mask[b]) { ex_arr[a]--; ex_arr[b]--; }
                }
            }
        }
    };

    dfs(dfs, 1, 0, b0, 0);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "META " << V << " " << n4 << " " << t_max << " " << nodes << " "
              << raw << " " << mp << " " << survivors.size() << " " << sec << "\n";
    if (print_survivors) {
        for (const auto& cm : survivors) {
            for (int e = 0; e < 12; ++e) {
                if (e) std::cout << ' ';
                std::cout << cm[e];
            }
            std::cout << "\n";
        }
    }
    return 0;
}
"""


def mantel_g2_lower(k4: int) -> int:
    return 0 if k4 <= 2 else ((k4 - 1) * (k4 - 1)) // 4


def min_convex_pair_sum(n_verts: int, max_deg: int, total_inc: int) -> int:
    if total_inc < 0 or total_inc > n_verts * max_deg:
        return 10**9
    q, r = divmod(total_inc, n_verts)
    return r * (q + 1) * q // 2 + (n_verts - r) * q * (q - 1) // 2


def all_valid_dual_pairings(dc: Sequence[int], n4: int) -> List[Tuple[Tuple[int, int], ...]]:
    n2 = len(dc) // 2
    if n2 == 0:
        return [()]
    res = set()
    for p in set(itertools.permutations(dc)):
        if all(p[2 * i] >= p[2 * i + 1] and p[2 * i] + p[2 * i + 1] <= n4 for i in range(n2)):
            pairs = tuple(sorted(((p[2 * i], p[2 * i + 1]) for i in range(n2)), reverse=True))
            res.add(pairs)
    return sorted(res)


def subset_convexity_ok(
    n2: int,
    n3: int,
    n4: int,
    paired_dc: Sequence[Tuple[int, int]],
    fc: Sequence[int],
    global_ex_cap: int,
) -> bool:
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
            if ex_lb > global_ex_cap or 2 * ex_lb > sum_exc:
                return False
    return True


def k4_one_budget_zero_pigeonhole_ok(n2: int, n3: int, fc: Sequence[int]) -> bool:
    """If any free edge e0 has k4(e0)=1 (budget 0) and k3(e0)=4, its 4 V3 vertices
    must cover 8 distinct edges outside e0, impossible if fewer than 8 other edges have k3 > 0."""
    if n2 != 0:
        return True
    if 1 in fc:
        other_v3_edges = sum(1 for k in fc if k < 5) - 1
        if other_v3_edges < 8:
            return False
    return True


def analyze_algebraic_profile(V: int, n4: int) -> Dict[str, object]:
    n2 = n4 + 3 * V - 60
    n3 = V - n2 - n4
    f_dual = 2 * n2
    f_free = 12 - f_dual
    ex_cap = (1 * n2 + 3 * n3 + 6 * n4) - 66
    v4_pairs = math.comb(n4, 2)
    dual_opts = list(itertools.combinations_with_replacement([2, 3, 4], f_dual)) if f_dual > 0 else [()]
    free_opts = list(itertools.combinations_with_replacement([1, 2, 3, 4, 5], f_free)) if f_free > 0 else [()]

    arith = pair_ok = mantel_ok = conv_ok = pigeon_ok = 0
    for dc in dual_opts:
        for fc in free_opts:
            if sum(dc) + sum(fc) != 4 * n4:
                continue
            if any(k > n4 for k in dc + fc):
                continue
            sb = sum(math.comb(k, 2) for k in dc + fc)
            if sb < v4_pairs:
                continue
            arith += 1
            pairings = all_valid_dual_pairings(dc, n4)
            if not pairings:
                continue
            pair_ok += 1
            if 2 * (sb - v4_pairs) < sum(mantel_g2_lower(k) for k in dc + fc):
                continue
            mantel_ok += 1
            if any(subset_convexity_ok(n2, n3, n4, pr, fc, ex_cap) for pr in pairings):
                conv_ok += 1
                if k4_one_budget_zero_pigeonhole_ok(n2, n3, fc):
                    pigeon_ok += 1

    return {
        "V": V,
        "n4": n4,
        "n2": n2,
        "n3": n3,
        "global_ex_cap": ex_cap,
        "arith": arith,
        "pair_ok": pair_ok,
        "mantel_ok": mantel_ok,
        "subset_convexity_ok": conv_ok,
        "pigeonhole_ok": pigeon_ok,
    }


def _compile_cpp_v17() -> pathlib.Path:
    src_hash = hashlib.sha256(CPP_V17_V4_SOURCE.encode("utf-8")).hexdigest()[:16]
    for cache_dir in [
        pathlib.Path.home() / ".cache" / "erdos21_v17_cpp",
        pathlib.Path("/dev/shm") / "erdos21_v17_cpp",
        pathlib.Path("/tmp") / "erdos21_v17_cpp",
    ]:
        try:
            cache_dir.mkdir(parents=True, exist_ok=True)
            bin_path = cache_dir / f"v17_v4_{src_hash}"
            src_path = cache_dir / f"v17_v4_{src_hash}.cpp"
            if not bin_path.is_file():
                src_path.write_text(CPP_V17_V4_SOURCE, encoding="utf-8")
                subprocess.run(
                    ["g++", "-O3", "-mpopcnt", "-std=c++17", str(src_path), "-o", str(bin_path)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
            return bin_path
        except Exception:
            continue
    raise RuntimeError("g++ is required to compile the C++17 V4 enumerator")


def run_cpp_v4_dfs(V: int, n4: int, t_max: int, print_survivors: bool = True) -> Dict[str, object]:
    bin_path = _compile_cpp_v17()
    proc = subprocess.run(
        [str(bin_path), str(V), str(n4), str(t_max), "1" if print_survivors else "0"],
        check=True,
        capture_output=True,
        text=True,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    parts = lines[0].split()
    orbits = [tuple(int(x) for x in ln.split()) for ln in lines[1:]]
    return {
        "V": int(parts[1]),
        "n4": int(parts[2]),
        "t_max": int(parts[3]),
        "dfs_nodes": int(parts[4]),
        "raw_v4_matrices": int(parts[5]),
        "mantel_passed": int(parts[6]),
        "local_excess_survivors": int(parts[7]),
        "cpp_sec": round(float(parts[8]), 4),
        "orbits": orbits,
    }


def solve_v17_n4_nine_v3_completion(
    orbits: Sequence[Tuple[int, ...]],
    max_orbits: Optional[int] = None,
) -> Dict[str, object]:
    if Solver is None or CardEnc is None:
        raise RuntimeError("pysat is required for CaDiCaL SAT/CEGAR verification")
    t0 = time.time()
    subset = orbits if max_orbits is None else orbits[:max_orbits]
    zero_cegar = cegar_unsat = sat_found = max_rounds = 0

    for cm in subset:
        k4 = [c.bit_count() for c in cm]
        need_v3 = [5 - k4[e] for e in range(12)]
        cv4_mat = [[(cm[a] & cm[b]).bit_count() for b in range(12)] for a in range(12)]
        ex_v4 = [sum(max(0, cv4_mat[a][b] - 1) for b in range(12) if b != a) for a in range(12)]
        rem_ex = [k4[a] - 1 - ex_v4[a] for a in range(12)]
        if any(r < 0 for r in rem_ex):
            zero_cegar += 1
            continue
        n3 = 8
        def var(v: int, e: int) -> int:
            return v * 12 + e + 1
        top = n3 * 12
        cls: List[List[int]] = []
        for v in range(n3):
            cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=3, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
        for e in range(12):
            if need_v3[e] == 0:
                for v in range(n3):
                    cls.append([-var(v, e)])
            else:
                cnf = CardEnc.equals([var(v, e) for v in range(n3)], bound=need_v3[e], top_id=top)
                top = cnf.nv
                cls.extend(cnf.clauses)
        impossible = False
        for e1, e2 in itertools.combinations(range(12), 2):
            cv4 = cv4_mat[e1][e2]
            max_extra = min(rem_ex[e1], rem_ex[e2], 4 - max(1, cv4))
            min_iv3 = 1 if cv4 == 0 else 0
            max_iv3 = min(need_v3[e1], need_v3[e2], min_iv3 + max_extra)
            if max_iv3 < min_iv3:
                impossible = True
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
        if impossible:
            zero_cegar += 1
            continue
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
        v4_rmask = [sum(((cm[e] >> r) & 1) << e for e in range(12)) for r in range(9)]
        rounds = 0
        with Solver(name="cadical153", bootstrap_with=cls) as slv:
            while True:
                if not slv.solve():
                    if rounds == 0:
                        zero_cegar += 1
                    else:
                        cegar_unsat += 1
                    max_rounds = max(max_rounds, rounds)
                    break
                rounds += 1
                ms = {lit for lit in slv.get_model() if lit > 0}
                v3_rmask = [sum((1 << e) for e in range(12) if var(v, e) in ms) for v in range(n3)]
                vmask = v3_rmask + v4_rmask
                added = 0
                for a, b, c in itertools.combinations(range(17), 3):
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
                    for a, b, c, d in itertools.combinations(range(17), 4):
                        if (vmask[a] | vmask[b] | vmask[c] | vmask[d]) == 4095:
                            rem_v = [u for u in (a, b, c, d) if u < n3]
                            fixed_m = 0
                            for u in (a, b, c, d):
                                if u >= n3:
                                    fixed_m |= vmask[u]
                            rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                            mvs = []
                            for e in rem_e:
                                top += 1
                                mv = top
                                for u in rem_v:
                                    slv.add_clause([-mv, -var(u, e)])
                                slv.add_clause([mv] + [var(u, e) for u in rem_v])
                                mvs.append(mv)
                            slv.add_clause(mvs)
                            added += 1
                if added == 0:
                    sat_found += 1
                    break

    return {
        "orbits_tested": len(subset),
        "zero_cegar_unsat": zero_cegar,
        "cegar_unsat": cegar_unsat,
        "sat_found": sat_found,
        "max_cegar_rounds": max_rounds,
        "unsat": (zero_cegar + cegar_unsat) == len(subset) and sat_found == 0,
        "sec": round(time.time() - t0, 3),
    }


def run_full_v15_to_v17_closure(run_cpp_and_sat: bool = True) -> Dict[str, object]:
    alg_profiles = [
        analyze_algebraic_profile(15, 15),
        analyze_algebraic_profile(16, 14),
        analyze_algebraic_profile(16, 13),
        analyze_algebraic_profile(16, 12),
        analyze_algebraic_profile(17, 13),
        analyze_algebraic_profile(17, 12),
        analyze_algebraic_profile(17, 11),
        analyze_algebraic_profile(17, 10),
        analyze_algebraic_profile(17, 9),
    ]
    cpp_sat_results: Dict[str, object] = {}
    if run_cpp_and_sat:
        v17_11_t2 = run_cpp_v4_dfs(17, 11, 2, print_survivors=False)
        v17_11_t1 = run_cpp_v4_dfs(17, 11, 1, print_survivors=False)
        v17_10_t1 = run_cpp_v4_dfs(17, 10, 1, print_survivors=False)
        v17_9_t0 = run_cpp_v4_dfs(17, 9, 0, print_survivors=True)
        orbits_9 = v17_9_t0.pop("orbits")
        sat_9 = solve_v17_n4_nine_v3_completion(orbits_9)
        cpp_sat_results = {
            "V17_n4_11_tmax2": v17_11_t2,
            "V17_n4_11_tmax1": v17_11_t1,
            "V17_n4_10_tmax1": v17_10_t1,
            "V17_n4_9_tmax0_cpp": v17_9_t0,
            "V17_n4_9_cadical_sat": sat_9,
        }
    return {
        "problem": "Erdos #21 (f(5) = 13, |F| = 12, k = 5) — Complete 15 <= |V| <= 17 Closure",
        "algebraic_9_profiles": alg_profiles,
        "cpp_sat_closure": cpp_sat_results,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Erdos #21 15<=|V|<=17 closure verifier")
    parser.add_argument("--algebraic-only", action="store_true", help="Run 0-search algebraic/pigeonhole checks only")
    parser.add_argument("--json-out", type=str, default="", help="Optional output JSON path")
    args = parser.parse_args(argv)
    report = run_full_v15_to_v17_closure(run_cpp_and_sat=not args.algebraic_only)
    rendered = json.dumps(report, indent=2)
    if chr(36) in rendered:
        raise AssertionError("Currency symbol hygiene violation detected")
    if args.json_out:
        pathlib.Path(args.json_out).write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
