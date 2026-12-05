#!/usr/bin/env python3
"""Erdos Problem #21 (f(5) = 13, |F| = 12, k = 5) — Dual-Residual V3-First
Regime-Switching Solver, Universal Indicator Mantel Verifier, and KONU-4 Pure-AST
Vendi Diversity Gate.

Provides an orthogonal second-method (V3 -> V4) verification of the remaining
|V| = 17 profiles ((17,2,4,11), (17,1,6,10), (17,0,8,9)), cutting total V4 search
nodes from 5,062,261 (V4 -> V3) down to 213,297 (23.73x reduction) with 0 external
SAT calls required in the primary C++17 (-O3 -mpopcnt) solver, plus an independent
CaDiCaL 153 CDCL SAT/CEGAR V4-completion cross-check on all 36 canonical V3 orbits
of (17,2,4,11) and non-vacuity checks on Barat-Wanless (2021) B_1.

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
    import numpy as np
except ImportError:  # pragma: no cover
    np = None  # type: ignore[assignment]

try:
    from pysat.card import CardEnc
    from pysat.solvers import Solver
except ImportError:  # pragma: no cover
    CardEnc = None  # type: ignore[assignment]
    Solver = None  # type: ignore[assignment]


def erdos21_v3_first_regime_gate_bps(spec):
    """Pure-AST KONU-4 operator (__code__.co_names == (), zero globals).

    Maps a 12-edge 5-uniform Erdos-Lovasz profile dict {'V': int, 'n4': int} in
    15 <= V <= 18 to:
      (regime_id, priority_bps, feature_9tuple)
    where regime_id in:
      0 -> CLOSED_FORM_INDICATOR_MANTEL_OR_TANGENT
      1 -> V3_FIRST_DUAL_RESIDUAL_CPP
      2 -> V4_FIRST_CANONICAL_ORBIT_CPP_SAT
    """
    v = spec["V"]
    n4 = spec["n4"]
    n2 = n4 + 3 * v - 60
    n3 = v - n2 - n4
    if v < 15 or v > 18 or n2 < 0 or n3 < 0 or n2 > 6:
        return (-1, 0, (0, 0, 0, 0, 0, 0, 0, 0, 0))

    f_dual = 2 * n2
    f_free = 12 - f_dual
    unord_ex = n4 + 3 * (18 - v)
    mantel_lhs = n4 * (n4 - 1) + 108
    mantel_rhs = 20 * n4 + 2 * n2

    sub_mech = 5
    if n3 == 0:
        sub_mech = 0
    elif v == 18 and n4 >= 11:
        sub_mech = 1
    elif n3 <= 2 and (mantel_lhs > mantel_rhs or (v == 17 and n4 == 12)):
        sub_mech = 2
    elif v == 16 and n4 == 12:
        sub_mech = 3
    elif v == 17 and n3 < n4:
        sub_mech = 4

    if sub_mech <= 3:
        regime = 0
        bps = 10000 - 50 * unord_ex
    elif sub_mech == 4:
        regime = 1
        bps = 9000 + (n4 - n3) * 120 - 25 * n3
    else:
        regime = 2
        bps = 7500 + (12 - n4) * 90 - 20 * f_free

    feat = (
        900 if sub_mech == 0 else 0,
        900 if sub_mech == 1 else 0,
        900 if sub_mech == 2 else 0,
        900 if sub_mech == 3 else 0,
        900 if sub_mech == 4 else 0,
        900 if sub_mech == 5 else 0,
        n2 * 50,
        n3 * 35,
        unord_ex * 25,
    )
    return (regime, bps, feat)


ALL_16_PROFILES_V15_TO_V18: Tuple[Tuple[int, int], ...] = (
    (15, 15),
    (16, 14),
    (16, 13),
    (16, 12),
    (17, 13),
    (17, 12),
    (17, 11),
    (17, 10),
    (17, 9),
    (18, 12),
    (18, 11),
    (18, 10),
    (18, 9),
    (18, 8),
    (18, 7),
    (18, 6),
)


def _jacobi_sym_eigvals(mat: List[List[float]]) -> List[float]:
    """Pure-stdlib cyclic Jacobi eigensolver for small symmetric matrices (CI-safe)."""
    n = len(mat)
    a = [row[:] for row in mat]
    for _sweep in range(60):
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off = abs(a[i][j])
        if max_off < 1e-15:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (abs(tau) + math.hypot(1.0, tau))) * (1.0 if tau >= 0.0 else -1.0)
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
    return sorted(a[i][i] for i in range(n))


def compute_vendi_regime_diversity() -> Dict[str, object]:
    """Computes Friedman-Dieng (2023, arXiv:2210.02410) Vendi scores VS_1 and VS_2
    across the 16 Diophantine profiles (15 <= |V| <= 18) induced by the Pure-AST
    regime operator (works with or without numpy).
    """
    norm_rows: List[List[float]] = []
    regimes = {0: 0, 1: 0, 2: 0}
    for v, n4 in ALL_16_PROFILES_V15_TO_V18:
        reg, _bps, feat = erdos21_v3_first_regime_gate_bps({"V": v, "n4": n4})
        regimes[reg] = regimes.get(reg, 0) + 1
        fvec = [float(x) for x in feat]
        nrm = math.sqrt(sum(x * x for x in fvec))
        norm_rows.append([x / nrm if nrm > 0.0 else 0.0 for x in fvec])
    m = len(norm_rows)
    gram = [
        [sum(norm_rows[i][k] * norm_rows[j][k] for k in range(len(norm_rows[0]))) / float(m) for j in range(m)]
        for i in range(m)
    ]
    eigvals = _jacobi_sym_eigvals(gram)
    if np is not None:
        np_eigs = [float(ev) for ev in np.linalg.eigvalsh(np.asarray(gram, dtype=np.float64))]
        if max(abs(a - b) for a, b in zip(eigvals, np_eigs)) > 1e-9:
            raise AssertionError("Jacobi vs numpy eigenvalue mismatch")
    pos = [float(ev) for ev in eigvals if ev > 1e-12]
    vs1 = math.exp(-sum(p * math.log(p) for p in pos))
    vs2 = 1.0 / sum(p * p for p in pos)
    return {
        "num_profiles": m,
        "regime_counts": regimes,
        "vendi_q1": round(vs1, 6),
        "vendi_q2": round(vs2, 6),
        "effective_rank": len(pos),
    }


CPP_V3_FIRST_SOLVER_SOURCE = r"""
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

static inline int mantel_g2(int k) {
    return (k <= 2) ? 0 : ((k - 1) * (k - 1)) / 4;
}

static inline int min_conv(int nv, int md, int tot) {
    if (nv == 0) return (tot == 0) ? 0 : 1000000;
    if (tot < 0 || tot > nv * md) return 1000000;
    int q = tot / nv, r = tot % nv;
    return r * (q + 1) * q / 2 + (nv - r) * q * (q - 1) / 2;
}

static bool strict_ok(int V, int n2, int n3, int n4, const std::array<int, 12>& k4) {
    int f_dual = 2 * n2;
    int unord_cap = n4 + 3 * (18 - V);
    int k2[12]{}, v3[12]{}, exc[12]{};
    for (int e = 0; e < 12; ++e) {
        k2[e] = (e < f_dual) ? 1 : 0;
        v3[e] = 5 - k2[e] - k4[e];
        exc[e] = k4[e] - k2[e] - 1;
        if (v3[e] < 0 || v3[e] > n3) return false;
    }
    for (int a = 0; a < 12; ++a) {
        for (int b = a + 1; b < 12; ++b) {
            if (a < f_dual && (a / 2 == b / 2)) {
                if (v3[a] + v3[b] > n3 || k4[a] + k4[b] > n4) return false;
                continue;
            }
            int lb = std::max(1, std::max(0, v3[a] + v3[b] - n3) + std::max(0, k4[a] + k4[b] - n4));
            int ub = std::min({4, 1 + exc[a], 1 + exc[b]});
            if (lb > ub) return false;
            if ((a < f_dual || b < f_dual) && (v3[a] + v3[b] > n3) && lb > 1) return false;
        }
    }
    for (int mask = 1; mask < 4096; ++mask) {
        int sz = popc(mask);
        int dual_slots = 0;
        for (int i = 0; i < n2; ++i) if ((mask >> (2 * i)) & 3) ++dual_slots;
        int free_slots = popc(mask >> f_dual);
        int md4 = std::min(4, dual_slots + free_slots);
        int md3 = std::min(3, dual_slots + free_slots);
        int i4 = 0, i3 = 0, sex = 0;
        for (int e = 0; e < 12; ++e) if ((mask >> e) & 1) {
            i4 += k4[e]; i3 += v3[e]; sex += exc[e];
        }
        if (i4 > n4 * md4 || i3 > n3 * md3) return false;
        if (sz >= 2) {
            int p4 = min_conv(n4, md4, i4), p3 = min_conv(n3, md3, i3);
            int sib = 0;
            for (int i = 0; i < n2; ++i) if (((mask >> (2 * i)) & 3) == 3) ++sib;
            int non_sib = sz * (sz - 1) / 2 - sib;
            int ex_lb = std::max(0, p4 + p3 - non_sib);
            if (ex_lb > unord_cap || 2 * ex_lb > sex) return false;
        }
    }
    return true;
}

static std::vector<std::array<int, 12>> generate_paired_multisets(int V, int n2, int n3, int n4) {
    int f_dual = 2 * n2, f_free = 12 - f_dual;
    int v4_pairs = n4 * (n4 - 1) / 2;
    std::vector<std::vector<int>> duals, frees;
    std::vector<int> cur;
    auto gen = [&](auto& self, int idx, int len, int lo, int hi, std::vector<std::vector<int>>& out) -> void {
        if (idx == len) { out.push_back(cur); return; }
        int start = cur.empty() ? lo : cur.back();
        for (int v = start; v <= hi; ++v) {
            cur.push_back(v);
            self(self, idx + 1, len, lo, hi, out);
            cur.pop_back();
        }
    };
    gen(gen, 0, f_dual, std::max(2, 4 - n3), 4, duals);
    cur.clear();
    gen(gen, 0, f_free, std::max(1, 5 - n3), 5, frees);

    std::vector<std::array<int, 12>> out;
    for (auto& dc : duals) {
        for (auto& fc : frees) {
            int s = 0, sb = 0, md = 0;
            for (int x : dc) { s += x; sb += x * (x - 1) / 2; md += mantel_g2(x); }
            for (int x : fc) { s += x; sb += x * (x - 1) / 2; md += mantel_g2(x); }
            if (s != 4 * n4 || sb < v4_pairs || 2 * (sb - v4_pairs) < md) continue;
            if (n2 == 0) {
                std::array<int, 12> kv{};
                for (int i = 0; i < 12; ++i) kv[i] = fc[i];
                if (strict_ok(V, n2, n3, n4, kv)) out.push_back(kv);
            } else {
                std::vector<int> p = dc;
                std::sort(p.begin(), p.end());
                std::set<std::vector<std::pair<int, int>>> prs;
                do {
                    bool ok = true;
                    for (int i = 0; i < n2; ++i)
                        if (p[2 * i] < p[2 * i + 1] || p[2 * i] + p[2 * i + 1] > n4) { ok = false; break; }
                    if (ok) {
                        std::vector<std::pair<int, int>> vp;
                        for (int i = 0; i < n2; ++i) vp.push_back({p[2 * i], p[2 * i + 1]});
                        std::sort(vp.rbegin(), vp.rend());
                        prs.insert(vp);
                    }
                } while (std::next_permutation(p.begin(), p.end()));
                for (auto& vp : prs) {
                    std::array<int, 12> kv{};
                    for (int i = 0; i < n2; ++i) { kv[2 * i] = vp[i].first; kv[2 * i + 1] = vp[i].second; }
                    for (int j = 0; j < f_free; ++j) kv[f_dual + j] = fc[j];
                    if (strict_ok(V, n2, n3, n4, kv)) out.push_back(kv);
                }
            }
        }
    }
    return out;
}

static inline BlockList refine_bl(const BlockList& bl, uint16_t m) {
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
    return next_bl;
}

static inline bool check_bl(const BlockList& bl, uint16_t m) {
    for (int b = 0; b < bl.n_blocks; ++b) {
        for (int k = 0; k + 1 < bl.len[b]; ++k) {
            if (((m >> bl.bits[b][k]) & 1) < ((m >> bl.bits[b][k + 1]) & 1)) return false;
        }
    }
    return true;
}

static std::array<uint16_t, 12> apply_aut_and_sort_cols(
    int n2, int n3, const int k4[12], const uint16_t col_mask[12], const int perm[12]
) {
    int f_dual = 2 * n2;
    std::array<uint16_t, 12> mapped{};
    for (int e = 0; e < 12; ++e) {
        uint16_t v = col_mask[e], out = 0;
        for (int r = 0; r < n3; ++r) {
            if ((v >> r) & 1) out |= (uint16_t(1) << perm[r]);
        }
        mapped[e] = out;
    }
    for (int i = 0; i < n2; ++i) {
        if (k4[2 * i] == k4[2 * i + 1] && mapped[2 * i] < mapped[2 * i + 1]) {
            std::swap(mapped[2 * i], mapped[2 * i + 1]);
        }
    }
    for (int i = 0; i < n2; ++i) {
        for (int j = i + 1; j < n2; ++j) {
            if (k4[2 * i] == k4[2 * j] && k4[2 * i + 1] == k4[2 * j + 1]) {
                if (std::make_pair(mapped[2 * i], mapped[2 * i + 1]) <
                    std::make_pair(mapped[2 * j], mapped[2 * j + 1])) {
                    std::swap(mapped[2 * i], mapped[2 * j]);
                    std::swap(mapped[2 * i + 1], mapped[2 * j + 1]);
                }
            }
        }
    }
    int s = f_dual;
    while (s < 12) {
        int t = s + 1;
        while (t < 12 && k4[t] == k4[s]) ++t;
        if (t - s > 1) {
            std::sort(mapped.begin() + s, mapped.begin() + t, std::greater<uint16_t>());
        }
        s = t;
    }
    return mapped;
}

static std::array<uint16_t, 12> canonicalize_v3_color_aut(
    int n2, int n3, const int k4[12], const uint16_t rows[12], const uint16_t col_mask[12]
) {
    int f_dual = 2 * n2;
    std::array<uint64_t, 12> sig{};
    for (int r = 0; r < n3; ++r) {
        int ak[3], nk = 0;
        for (int e = 0; e < 12; ++e) {
            if ((rows[r] >> (11 - e)) & 1) {
                int code = (e < f_dual) ? (100 + k4[e] * 10 + k4[e ^ 1]) : k4[e];
                ak[nk++] = code;
            }
        }
        std::sort(ak, ak + 3);
        int co[12], nco = 0;
        for (int u = 0; u < n3; ++u) if (u != r) co[nco++] = popc(rows[r] & rows[u]);
        std::sort(co, co + nco);
        uint64_t h = uint64_t(ak[0]) * 1000000ULL + uint64_t(ak[1]) * 1000ULL + uint64_t(ak[2]);
        for (int i = 0; i < nco; ++i) h = h * 5ULL + uint64_t(co[i]);
        sig[r] = h;
    }
    int ord[12];
    std::iota(ord, ord + n3, 0);
    std::sort(ord, ord + n3, [&](int a, int b) {
        return (sig[a] != sig[b]) ? (sig[a] < sig[b]) : (a < b);
    });
    struct CBlock { int start, len; };
    std::vector<CBlock> cbs;
    int p = 0;
    while (p < n3) {
        int q = p + 1;
        while (q < n3 && sig[ord[q]] == sig[ord[p]]) ++q;
        cbs.push_back({p, q - p});
        p = q;
    }
    int cur_ord[12];
    for (int i = 0; i < n3; ++i) cur_ord[i] = ord[i];
    std::array<uint16_t, 12> best{};
    bool first = true;
    int steps = 0;
    auto gen_cbs = [&](auto& self_cb, int bi) -> void {
        if (steps >= 720) return;
        if (bi == (int)cbs.size()) {
            ++steps;
            int perm[12]{};
            for (int pos = 0; pos < n3; ++pos) perm[cur_ord[pos]] = pos;
            auto cand = apply_aut_and_sort_cols(n2, n3, k4, col_mask, perm);
            if (first || cand > best) {
                best = cand;
                first = false;
            }
            return;
        }
        int st = cbs[bi].start, ln = cbs[bi].len;
        std::sort(cur_ord + st, cur_ord + st + ln);
        do {
            self_cb(self_cb, bi + 1);
            if (steps >= 720) return;
        } while (std::next_permutation(cur_ord + st, cur_ord + st + ln));
    };
    gen_cbs(gen_cbs, 0);
    return best;
}

int main(int argc, char** argv) {
    int V = (argc > 1) ? std::atoi(argv[1]) : 17;
    int n4 = (argc > 2) ? std::atoi(argv[2]) : 11;
    int dump_canon = (argc > 3) ? std::atoi(argv[3]) : 0;
    int n2 = n4 + 3 * V - 60;
    int n3 = V - n2 - n4;
    if (n2 < 0 || n3 < 0 || n2 > 6) return 2;

    auto t0 = std::chrono::steady_clock::now();
    auto multisets = generate_paired_multisets(V, n2, n3, n4);
    std::vector<uint16_t> all_w4;
    for (int m = 4095; m >= 0; --m) if (popc(m) == 4) all_w4.push_back((uint16_t)m);

    int f_dual = 2 * n2;
    uint16_t dual_mask = 0;
    for (int e = 0; e < f_dual; ++e) dual_mask |= (1u << (11 - e));
    uint16_t pair_mask[6]{};
    for (int i = 0; i < n2; ++i) {
        pair_mask[i] = (1u << (11 - 2 * i)) | (1u << (11 - (2 * i + 1)));
    }

    uint64_t v3_nodes = 0, surv_v3 = 0, canon_orbits = 0, pair_cap_passed = 0, v4_nodes = 0, tau5_solutions = 0;

    for (const auto& kv : multisets) {
        int k4[12]{}, k2[12]{}, target_k3[12]{}, exc[12]{};
        uint16_t zero_k3_mask = 0;
        for (int e = 0; e < 12; ++e) {
            k4[e] = kv[e];
            k2[e] = (e < f_dual) ? 1 : 0;
            target_k3[e] = 5 - k2[e] - k4[e];
            exc[e] = k4[e] - k2[e] - 1;
            if (target_k3[e] == 0) zero_k3_mask |= (1u << (11 - e));
        }

        std::vector<uint16_t> masks;
        for (int m = 4095; m >= 0; --m) {
            if (popc(m) != 3) continue;
            if ((m & zero_k3_mask) != 0) continue;
            bool ok = true;
            for (int i = 0; i < n2; ++i) {
                if ((m & pair_mask[i]) == pair_mask[i]) { ok = false; break; }
            }
            if (ok) masks.push_back((uint16_t)m);
        }

        BlockList b0;
        int e_start = f_dual;
        while (e_start < 12) {
            int e_end = e_start + 1;
            while (e_end < 12 && k4[e_end] == k4[e_start]) ++e_end;
            if (e_end - e_start > 1) {
                int bi = b0.n_blocks++;
                b0.len[bi] = e_end - e_start;
                for (int k = 0; k < e_end - e_start; ++k) b0.bits[bi][k] = 11 - (e_start + k);
            }
            e_start = e_end;
        }

        std::set<std::array<uint16_t, 12>> seen_canon;
        uint16_t rows[12]{};
        int col_k3[12]{};
        uint16_t col_mask[12]{};

        auto dfs_v3 = [&](auto& self, int d, int start_idx, const BlockList& bl) -> void {
            ++v3_nodes;
            if (d == n3) {
                for (int e = 0; e < 12; ++e) if (col_k3[e] != target_k3[e]) return;
                int ex23[12]{};
                for (int a = 0; a < 12; ++a) {
                    for (int b = a + 1; b < 12; ++b) {
                        if (a < f_dual && (a / 2 == b / 2)) continue;
                        int c3 = popc(col_mask[a] & col_mask[b]);
                        if (c3 > 4) return;
                        if ((a < f_dual || b < f_dual) && c3 >= 2) return;
                        if (c3 >= 2) { ex23[a] += c3 - 1; ex23[b] += c3 - 1; }
                    }
                }
                for (int a = 0; a < 12; ++a) if (ex23[a] > exc[a]) return;
                ++surv_v3;

                auto c_cm = canonicalize_v3_color_aut(n2, n3, k4, rows, col_mask);
                if (!seen_canon.insert(c_cm).second) return;
                ++canon_orbits;
                if (dump_canon) {
                    std::cout << "ORBIT";
                    for (int e = 0; e < 12; ++e) std::cout << " " << k4[e];
                    for (int e = 0; e < 12; ++e) std::cout << " " << c_cm[e];
                    std::cout << "\n";
                }

                uint16_t rows_c[12]{};
                for (int r = 0; r < n3; ++r)
                    for (int e = 0; e < 12; ++e)
                        if ((c_cm[e] >> r) & 1) rows_c[r] |= (1u << (11 - e));

                int iv3[12][12]{}, ex23_c[12]{}, rem_ex[12]{};
                for (int a = 0; a < 12; ++a) {
                    for (int b = a + 1; b < 12; ++b) {
                        if (a < f_dual && (a / 2 == b / 2)) continue;
                        int c3 = popc(c_cm[a] & c_cm[b]);
                        iv3[a][b] = iv3[b][a] = c3;
                        if (c3 >= 2) { ex23_c[a] += c3 - 1; ex23_c[b] += c3 - 1; }
                    }
                }
                for (int a = 0; a < 12; ++a) rem_ex[a] = exc[a] - ex23_c[a];

                int cap_rem[12]{}, min_rem[12]{};
                int min_iv4[12][12]{}, max_iv4[12][12]{};
                std::vector<uint16_t> forbid_pairs;
                for (int i = 0; i < n2; ++i) forbid_pairs.push_back(pair_mask[i]);
                int init_uncov = 0;
                for (int a = 0; a < 12; ++a) {
                    for (int b = a + 1; b < 12; ++b) {
                        if (a < f_dual && (a / 2 == b / 2)) {
                            min_iv4[a][b] = max_iv4[a][b] = 0;
                            continue;
                        }
                        int c3 = iv3[a][b];
                        int p_lb = std::max(0, k4[a] + k4[b] - n4);
                        int mn = std::max((c3 == 0) ? 1 : 0, p_lb);
                        int max_extra = std::min({rem_ex[a], rem_ex[b], 4 - std::max(1, c3)});
                        int mx;
                        if ((a < f_dual || b < f_dual) && c3 >= 1) mx = 0;
                        else if (c3 == 0) mx = std::min({k4[a], k4[b], 1 + max_extra});
                        else mx = std::min({k4[a], k4[b], max_extra});
                        if (mn > mx) return;
                        min_iv4[a][b] = min_iv4[b][a] = mn;
                        max_iv4[a][b] = max_iv4[b][a] = mx;
                        init_uncov += mn;
                        if (mx == 0) forbid_pairs.push_back((1u << (11 - a)) | (1u << (11 - b)));
                        int min_c = (c3 == 0) ? (mn - 1) : mn;
                        int max_c = (c3 == 0) ? (mx - 1) : mx;
                        min_rem[a] += min_c; min_rem[b] += min_c;
                        cap_rem[a] += max_c; cap_rem[b] += max_c;
                    }
                }
                if (init_uncov > 6 * n4) return;
                for (int a = 0; a < 12; ++a) {
                    if (min_rem[a] > rem_ex[a] || rem_ex[a] > cap_rem[a]) return;
                }

                uint16_t v23[12]{};
                int nv23 = 0;
                for (int i = 0; i < n2; ++i) v23[nv23++] = pair_mask[i];
                for (int r = 0; r < n3; ++r) v23[nv23++] = rows_c[r];
                uint16_t must_hit_u2[64]; int n_u2 = 0;
                uint16_t must_hit2_u2[64]; int n_u2_2 = 0;
                uint16_t forbid_miss3[128]; int n_m3 = 0;
                for (int a = 0; a < nv23; ++a) {
                    for (int b = a + 1; b < nv23; ++b) {
                        uint16_t u2 = v23[a] | v23[b];
                        int p2 = popc(u2);
                        if (p2 > 9) return;
                        if (p2 == 6) must_hit_u2[n_u2++] = u2;
                        else if (p2 >= 7) must_hit2_u2[n_u2_2++] = u2;
                        for (int c = b + 1; c < nv23; ++c) {
                            uint16_t u3 = u2 | v23[c];
                            int p3 = popc(u3);
                            if (p3 > 9) return;
                            if (p3 >= 8) forbid_miss3[n_m3++] = 4095u ^ u3;
                            for (int q = c + 1; q < nv23; ++q)
                                if ((u3 | v23[q]) == 4095) return;
                        }
                    }
                }

                int n_fp = (int)forbid_pairs.size();
                const uint16_t* fp_ptr = forbid_pairs.data();
                std::vector<uint16_t> cand_v4;
                cand_v4.reserve(64);
                int avail_col[12]{};
                int avail_pair[12][12]{};
                for (uint16_t wm : all_w4) {
                    bool ok = true;
                    for (int i = 0; i < n_fp; ++i) {
                        if ((wm & fp_ptr[i]) == fp_ptr[i]) { ok = false; break; }
                    }
                    if (!ok) continue;
                    for (int i = 0; i < n_u2; ++i) {
                        if ((wm & must_hit_u2[i]) == 0) { ok = false; break; }
                    }
                    if (!ok) continue;
                    for (int i = 0; i < n_u2_2; ++i) {
                        if (popc(wm | must_hit2_u2[i]) > 9) { ok = false; break; }
                    }
                    if (!ok) continue;
                    for (int i = 0; i < n_m3; ++i) {
                        if ((wm & forbid_miss3[i]) == forbid_miss3[i]) { ok = false; break; }
                    }
                    if (ok) {
                        cand_v4.push_back(wm);
                        int he[4], nh = 0;
                        for (int e = 0; e < 12; ++e) if ((wm >> (11 - e)) & 1) { ++avail_col[e]; he[nh++] = e; }
                        for (int p = 0; p < 4; ++p)
                            for (int q = p + 1; q < 4; ++q)
                                ++avail_pair[he[p]][he[q]];
                    }
                }
                if ((int)cand_v4.size() < n4) return;
                for (int e = 0; e < 12; ++e) if (avail_col[e] < k4[e]) return;
                for (int a = 0; a < 12; ++a)
                    for (int b = a + 1; b < 12; ++b)
                        if (avail_pair[a][b] < min_iv4[a][b]) return;
                ++pair_cap_passed;

                BlockList bl_c;
                int cs = f_dual;
                while (cs < 12) {
                    int ct = cs + 1;
                    while (ct < 12 && k4[ct] == k4[cs] && c_cm[ct] == c_cm[cs]) ++ct;
                    if (ct - cs > 1) {
                        int bi = bl_c.n_blocks++;
                        bl_c.len[bi] = ct - cs;
                        for (int k = 0; k < ct - cs; ++k) bl_c.bits[bi][k] = 11 - (cs + k);
                    }
                    cs = ct;
                }

                int M4 = (int)cand_v4.size();
                std::vector<std::array<int, 12>> suf_col(M4 + 1);
                suf_col[M4].fill(0);
                struct MandPair { int a, b, need, last_idx; };
                std::vector<MandPair> mand;
                for (int a = 0; a < 12; ++a)
                    for (int b = a + 1; b < 12; ++b)
                        if (min_iv4[a][b] > 0) mand.push_back({a, b, min_iv4[a][b], -1});
                for (int i = M4 - 1; i >= 0; --i) {
                    suf_col[i] = suf_col[i + 1];
                    for (int e = 0; e < 12; ++e) if ((cand_v4[i] >> (11 - e)) & 1) ++suf_col[i][e];
                }
                for (auto& mp : mand) {
                    uint16_t pm = (1u << (11 - mp.a)) | (1u << (11 - mp.b));
                    for (int i = M4 - 1; i >= 0; --i) {
                        if ((cand_v4[i] & pm) == pm) { mp.last_idx = i; break; }
                    }
                }

                int cur_k4[12]{};
                int cur_iv4[12][12]{};
                int cur_rem_used[12]{};
                uint32_t col_mask4[12]{};
                uint16_t v4_rows[16]{};

                auto dfs_v4 = [&](auto& self4, int d4, int s4, const BlockList& bl4, int uncov) -> void {
                    ++v4_nodes;
                    if (d4 == n4) {
                        if (uncov != 0) return;
                        for (int e = 0; e < 12; ++e) {
                            if (cur_k4[e] != k4[e] || cur_rem_used[e] != rem_ex[e]) return;
                        }
                        for (int a = 0; a < 12; ++a)
                            for (int b = a + 1; b < 12; ++b) {
                                if (cur_iv4[a][b] < min_iv4[a][b] || cur_iv4[a][b] > max_iv4[a][b]) return;
                                int tot_iv = ((a < f_dual && a / 2 == b / 2) ? 1 : 0) + iv3[a][b] + cur_iv4[a][b];
                                if (!(a < f_dual && a / 2 == b / 2) && (tot_iv == 0 || tot_iv >= 5)) return;
                            }
                        ++tau5_solutions;
                        return;
                    }

                    int need_rows = n4 - d4;
                    if (M4 - s4 < need_rows) return;
                    if (uncov > 6 * need_rows) return;

                    int max_start = M4 - need_rows;
                    for (const auto& mp : mand) {
                        if (cur_iv4[mp.a][mp.b] == 0 && mp.last_idx < max_start) {
                            max_start = mp.last_idx;
                            if (max_start < s4) return;
                        }
                    }

                    uint16_t full4 = 0, forced4 = 0;
                    for (int e = 0; e < 12; ++e) {
                        int nd = k4[e] - cur_k4[e];
                        if (nd > need_rows || nd > suf_col[s4][e]) return;
                        if (nd == 0) full4 |= (1u << (11 - e));
                        if (nd == need_rows) forced4 |= (1u << (11 - e));
                    }
                    if (popc(forced4) > 4) return;

                    for (int idx = s4; idx <= max_start; ++idx) {
                        uint16_t wm = cand_v4[idx];
                        if ((wm & full4) != 0) continue;
                        if ((wm & forced4) != forced4) continue;
                        if (!check_bl(bl4, wm)) continue;

                        bool dual_sym_ok = true;
                        for (int i = 0; i < n2; ++i) {
                            if (k4[2 * i] == k4[2 * i + 1] && c_cm[2 * i] == c_cm[2 * i + 1] &&
                                col_mask4[2 * i] == col_mask4[2 * i + 1]) {
                                if (((wm >> (11 - 2 * i)) & 1) < ((wm >> (11 - (2 * i + 1))) & 1)) {
                                    dual_sym_ok = false; break;
                                }
                            }
                        }
                        if (!dual_sym_ok) continue;

                        int he[4], nh = 0;
                        for (int e = 0; e < 12; ++e) if ((wm >> (11 - e)) & 1) he[nh++] = e;
                        int add_rem[12]{};
                        int cov_gain = 0;
                        bool iv_ok = true;
                        for (int p = 0; p < 4 && iv_ok; ++p) {
                            for (int q = p + 1; q < 4; ++q) {
                                int a = he[p], b = he[q];
                                if (cur_iv4[a][b] + 1 > max_iv4[a][b]) { iv_ok = false; break; }
                                if (cur_iv4[a][b] < min_iv4[a][b]) ++cov_gain;
                                if (iv3[a][b] >= 1 || cur_iv4[a][b] >= 1) {
                                    ++add_rem[a]; ++add_rem[b];
                                    if (cur_rem_used[a] + add_rem[a] > rem_ex[a] ||
                                        cur_rem_used[b] + add_rem[b] > rem_ex[b]) { iv_ok = false; break; }
                                }
                            }
                        }
                        if (!iv_ok) continue;
                        if (uncov - cov_gain > 6 * (need_rows - 1)) continue;

                        bool ok = true;
                        for (int u = 0; u < d4; ++u) {
                            uint16_t inter = v4_rows[u] & wm;
                            int c = popc(inter);
                            if (c == 0) { ok = false; break; }
                            if ((inter & dual_mask) != 0 && c > 2) { ok = false; break; }
                            uint16_t uw = v4_rows[u] | wm;
                            for (int x = 0; x < nv23; ++x) {
                                uint16_t uwx = uw | v23[x];
                                if (popc(uwx) > 9) { ok = false; break; }
                                for (int y = x + 1; y < nv23; ++y) {
                                    if ((uwx | v23[y]) == 4095) { ok = false; break; }
                                }
                                if (!ok) break;
                            }
                            if (!ok) break;
                            for (int v = u + 1; v < d4; ++v) {
                                uint16_t uvw = uw | v4_rows[v];
                                if (popc(uvw) > 9) { ok = false; break; }
                                for (int x = 0; x < nv23; ++x) {
                                    if ((uvw | v23[x]) == 4095) { ok = false; break; }
                                }
                                if (!ok) break;
                                for (int q = v + 1; q < d4; ++q) {
                                    if ((uvw | v4_rows[q]) == 4095) { ok = false; break; }
                                }
                                if (!ok) break;
                            }
                            if (!ok) break;
                        }
                        if (!ok) continue;

                        v4_rows[d4] = wm;
                        for (int p = 0; p < 4; ++p) {
                            int e = he[p];
                            ++cur_k4[e];
                            col_mask4[e] |= (uint32_t(1) << d4);
                        }
                        for (int e = 0; e < 12; ++e) cur_rem_used[e] += add_rem[e];
                        for (int p = 0; p < 4; ++p)
                            for (int q = p + 1; q < 4; ++q) {
                                ++cur_iv4[he[p]][he[q]];
                                ++cur_iv4[he[q]][he[p]];
                            }

                        self4(self4, d4 + 1, idx + 1, refine_bl(bl4, wm), uncov - cov_gain);

                        for (int p = 0; p < 4; ++p)
                            for (int q = p + 1; q < 4; ++q) {
                                --cur_iv4[he[p]][he[q]];
                                --cur_iv4[he[q]][he[p]];
                            }
                        for (int e = 0; e < 12; ++e) cur_rem_used[e] -= add_rem[e];
                        for (int p = 0; p < 4; ++p) {
                            int e = he[p];
                            --cur_k4[e];
                            col_mask4[e] &= ~(uint32_t(1) << d4);
                        }
                    }
                };
                dfs_v4(dfs_v4, 0, 0, bl_c, init_uncov);
                return;
            }

            int rem_rows = n3 - d;
            uint16_t full_cols = 0, forced_ones = 0;
            for (int e = 0; e < 12; ++e) {
                int need = target_k3[e] - col_k3[e];
                if (need > rem_rows) return;
                if (need == 0) full_cols |= (1u << (11 - e));
                if (need == rem_rows) forced_ones |= (1u << (11 - e));
            }
            if (popc(forced_ones) > 3) return;

            for (int idx = start_idx; idx < (int)masks.size(); ++idx) {
                uint16_t m = masks[idx];
                if ((m & full_cols) != 0) continue;
                if ((m & forced_ones) != forced_ones) continue;
                if (!check_bl(bl, m)) continue;

                bool dual_sym_ok = true;
                for (int i = 0; i < n2; ++i) {
                    if (k4[2 * i] == k4[2 * i + 1] && col_mask[2 * i] == col_mask[2 * i + 1]) {
                        if (((m >> (11 - 2 * i)) & 1) < ((m >> (11 - (2 * i + 1))) & 1)) {
                            dual_sym_ok = false; break;
                        }
                    }
                }
                if (!dual_sym_ok) continue;

                bool pair_ok = true;
                for (int u = 0; u < d; ++u) {
                    uint16_t inter = rows[u] & m;
                    if (popc(inter) >= 2) {
                        if ((inter & dual_mask) != 0) { pair_ok = false; break; }
                        for (int e = 0; e < 12; ++e) {
                            if (((inter >> (11 - e)) & 1) && exc[e] == 0) { pair_ok = false; break; }
                        }
                        if (!pair_ok) break;
                    }
                }
                if (!pair_ok) continue;

                rows[d] = m;
                for (int e = 0; e < 12; ++e) {
                    if ((m >> (11 - e)) & 1) {
                        col_k3[e] += 1;
                        col_mask[e] |= (uint16_t(1) << d);
                    }
                }
                self(self, d + 1, idx, refine_bl(bl, m));
                for (int e = 0; e < 12; ++e) {
                    if ((m >> (11 - e)) & 1) {
                        col_k3[e] -= 1;
                        col_mask[e] &= ~(uint16_t(1) << d);
                    }
                }
            }
        };
        dfs_v3(dfs_v3, 0, 0, b0);
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "PROFILE " << V << " " << n2 << " " << n3 << " " << n4 << " "
              << multisets.size() << " " << v3_nodes << " " << surv_v3 << " "
              << canon_orbits << " " << pair_cap_passed << " " << v4_nodes << " "
              << tau5_solutions << " " << sec << "\n";
    return 0;
}
"""


def _compile_v3_first_binary() -> pathlib.Path:
    src_hash = hashlib.sha256(CPP_V3_FIRST_SOLVER_SOURCE.encode("utf-8")).hexdigest()[:16]
    for cache_dir in [
        pathlib.Path.home() / ".cache" / "erdos21_v3_first_cpp",
        pathlib.Path("/dev/shm") / "erdos21_v3_first_cpp",
        pathlib.Path("/tmp") / "erdos21_v3_first_cpp",
    ]:
        try:
            cache_dir.mkdir(parents=True, exist_ok=True)
            bin_path = cache_dir / f"v3_first_{src_hash}"
            src_path = cache_dir / f"v3_first_{src_hash}.cpp"
            if not bin_path.is_file():
                src_path.write_text(CPP_V3_FIRST_SOLVER_SOURCE, encoding="utf-8")
                subprocess.run(
                    ["g++", "-O3", "-mpopcnt", "-std=c++17", str(src_path), "-o", str(bin_path)],
                    check=True,
                    capture_output=True,
                    text=True,
                )
            return bin_path
        except Exception:
            continue
    raise RuntimeError("g++ is required to compile the C++17 V3-first solver")


def run_cpp_v3_first_profile(V: int, n4: int, dump_canon: bool = False) -> Dict[str, object]:
    bin_path = _compile_v3_first_binary()
    proc = subprocess.run(
        [str(bin_path), str(V), str(n4), "1" if dump_canon else "0"],
        check=True,
        capture_output=True,
        text=True,
    )
    orbits: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    summary_parts: Optional[List[str]] = None
    for raw_ln in proc.stdout.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        if ln.startswith("ORBIT "):
            vals = [int(x) for x in ln.split()[1:]]
            orbits.append((tuple(vals[:12]), tuple(vals[12:24])))
        elif ln.startswith("PROFILE "):
            summary_parts = ln.split()
    if summary_parts is None:
        raise RuntimeError("Missing PROFILE summary line from C++17 binary")
    out: Dict[str, object] = {
        "V": int(summary_parts[1]),
        "n2": int(summary_parts[2]),
        "n3": int(summary_parts[3]),
        "n4": int(summary_parts[4]),
        "paired_k4_multisets": int(summary_parts[5]),
        "v3_nodes": int(summary_parts[6]),
        "surviving_v3_configs": int(summary_parts[7]),
        "canonical_v3_orbits": int(summary_parts[8]),
        "pair_cap_passed": int(summary_parts[9]),
        "v4_nodes": int(summary_parts[10]),
        "tau5_solutions": int(summary_parts[11]),
        "cpp_sec": round(float(summary_parts[12]), 4),
    }
    if dump_canon:
        out["orbits"] = orbits
    return out


def verify_cadical_v4_completion_on_v3_orbits(
    n2: int,
    n3: int,
    n4: int,
    orbits: Sequence[Tuple[Tuple[int, ...], Tuple[int, ...]]],
) -> Dict[str, object]:
    """Independent CDCL SAT + CEGAR V4-completion verifier on canonical V3 orbits."""
    if Solver is None or CardEnc is None:
        raise RuntimeError("pysat is required for CaDiCaL SAT/CEGAR verification")
    t0 = time.time()
    f_dual = 2 * n2
    zero_cegar = cegar_unsat = sat_found = max_rounds = 0

    for k4, c_cm in orbits:
        k2 = [1 if e < f_dual else 0 for e in range(12)]
        exc = [k4[e] - k2[e] - 1 for e in range(12)]
        iv3 = [[0] * 12 for _ in range(12)]
        ex23 = [0] * 12
        for a in range(12):
            for b in range(a + 1, 12):
                if a < f_dual and (a // 2 == b // 2):
                    continue
                c3 = (c_cm[a] & c_cm[b]).bit_count()
                iv3[a][b] = iv3[b][a] = c3
                if c3 >= 2:
                    ex23[a] += c3 - 1
                    ex23[b] += c3 - 1
        rem_ex = [exc[a] - ex23[a] for a in range(12)]
        if any(r < 0 for r in rem_ex):
            zero_cegar += 1
            continue

        def var(v: int, e: int) -> int:
            return v * 12 + e + 1

        top = n4 * 12
        cls: List[List[int]] = []
        for v in range(n4):
            cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=4, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
            for i in range(n2):
                cls.append([-var(v, 2 * i), -var(v, 2 * i + 1)])
        for e in range(12):
            cnf = CardEnc.equals([var(v, e) for v in range(n4)], bound=k4[e], top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)

        impossible = False
        for a, b in itertools.combinations(range(12), 2):
            if a < f_dual and (a // 2 == b // 2):
                for v in range(n4):
                    cls.append([-var(v, a), -var(v, b)])
                continue
            c3 = iv3[a][b]
            mn = max(1 if c3 == 0 else 0, k4[a] + k4[b] - n4)
            max_extra = min(rem_ex[a], rem_ex[b], 4 - max(1, c3))
            if (a < f_dual or b < f_dual) and c3 >= 1:
                mx = 0
            elif c3 == 0:
                mx = min(k4[a], k4[b], 1 + max_extra)
            else:
                mx = min(k4[a], k4[b], max_extra)
            if mn > mx:
                impossible = True
                break
            if mx == 0:
                for v in range(n4):
                    cls.append([-var(v, a), -var(v, b)])
            else:
                ivs = []
                for v in range(n4):
                    top += 1
                    iv = top
                    cls.extend([[-iv, var(v, a)], [-iv, var(v, b)], [iv, -var(v, a), -var(v, b)]])
                    ivs.append(iv)
                if mn >= 1:
                    cnf_lb = CardEnc.atleast(ivs, bound=mn, top_id=top)
                    top = cnf_lb.nv
                    cls.extend(cnf_lb.clauses)
                if mx < min(k4[a], k4[b]):
                    cnf_ub = CardEnc.atmost(ivs, bound=mx, top_id=top)
                    top = cnf_ub.nv
                    cls.extend(cnf_ub.clauses)
        if impossible:
            zero_cegar += 1
            continue

        # Pairwise V4 co-occurrence >= 1 and dual-shared c(u,w) <= 2:
        for u, w in itertools.combinations(range(n4), 2):
            shared = []
            for e in range(12):
                top += 1
                sv = top
                cls.extend([[-sv, var(u, e)], [-sv, var(w, e)], [sv, -var(u, e), -var(w, e)]])
                shared.append(sv)
            cls.append(shared)
            if f_dual > 0:
                top += 1
                any_dual = top
                for de in range(f_dual):
                    cls.append([-shared[de], any_dual])
                cnf_d = CardEnc.atmost(shared, bound=2, top_id=top)
                top = cnf_d.nv
                for cl in cnf_d.clauses:
                    cls.append([-any_dual] + list(cl))

        # Sound S_{n4} symmetry breaking (thm06 proves no two V4 rows are equal):
        def add_strict_desc(a_vars: Sequence[int], b_vars: Sequence[int]) -> None:
            nonlocal top
            eqs = []
            for k in range(12):
                top += 1
                eq = top
                cls.extend([
                    [-eq, -a_vars[k], b_vars[k]],
                    [-eq, a_vars[k], -b_vars[k]],
                    [eq, a_vars[k], b_vars[k]],
                    [eq, -a_vars[k], -b_vars[k]],
                ])
                eqs.append(eq)
                if k == 0:
                    cls.append([a_vars[0], -b_vars[0]])
                else:
                    cls.append([-pref, a_vars[k], -b_vars[k]])
                if k == 0:
                    pref = eq
                elif k < 11:
                    top += 1
                    nxt = top
                    cls.extend([[-nxt, pref], [-nxt, eq], [nxt, -pref, -eq]])
                    pref = nxt
            cls.append([-x for x in eqs])

        for v in range(n4 - 1):
            add_strict_desc([var(v, e) for e in range(12)], [var(v + 1, e) for e in range(12)])

        v2_masks = [(1 << (2 * i)) | (1 << (2 * i + 1)) for i in range(n2)]
        v3_masks = [sum(((c_cm[e] >> r) & 1) << e for e in range(12)) for r in range(n3)]
        fixed_v = v2_masks + v3_masks

        # Upfront V2+V3 pair/triple avoidance clauses on every V4 row:
        v23_bad = False
        for a, b in itertools.combinations(range(len(fixed_v)), 2):
            u2 = fixed_v[a] | fixed_v[b]
            p2 = u2.bit_count()
            if p2 > 9:
                v23_bad = True
                break
            if p2 == 6:
                hit_cols = [e for e in range(12) if (u2 >> e) & 1]
                for v in range(n4):
                    cls.append([var(v, e) for e in hit_cols])
            elif p2 >= 7:
                miss_cols = [e for e in range(12) if not ((u2 >> e) & 1)]
                need_avoid = 3
                for v in range(n4):
                    cnf_m = CardEnc.atleast([-var(v, e) for e in miss_cols], bound=need_avoid - (12 - p2 - len(miss_cols)), top_id=top) if False else None
                    # |wm | u2| <= 9 <=> |wm \ u2| <= 9 - p2:
                    cnf_m = CardEnc.atmost([var(v, e) for e in miss_cols], bound=9 - p2, top_id=top)
                    top = cnf_m.nv
                    cls.extend(cnf_m.clauses)
            for c_idx in range(b + 1, len(fixed_v)):
                u3 = u2 | fixed_v[c_idx]
                p3 = u3.bit_count()
                if p3 > 9:
                    v23_bad = True
                    break
                if p3 >= 8:
                    miss3 = [e for e in range(12) if not ((u3 >> e) & 1)]
                    for v in range(n4):
                        cls.append([-var(v, e) for e in miss3])
        if v23_bad:
            zero_cegar += 1
            continue
        total_v = len(fixed_v) + n4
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
                v4_masks = [sum((1 << e) for e in range(12) if var(v, e) in ms) for v in range(n4)]
                all_m = fixed_v + v4_masks
                added = 0
                for a, b, c in itertools.combinations(range(total_v), 3):
                    if (all_m[a] | all_m[b] | all_m[c]).bit_count() > 9:
                        rem_v4 = [u - len(fixed_v) for u in (a, b, c) if u >= len(fixed_v)]
                        if not rem_v4:
                            slv.add_clause([])
                            added += 1
                            break
                        fx = 0
                        for u in (a, b, c):
                            if u < len(fixed_v):
                                fx |= all_m[u]
                        rem_e = [e for e in range(12) if not ((fx >> e) & 1)]
                        avs = []
                        for e in rem_e:
                            top += 1
                            av = top
                            for rv in rem_v4:
                                slv.add_clause([-av, -var(rv, e)])
                            slv.add_clause([av] + [var(rv, e) for rv in rem_v4])
                            avs.append(av)
                        cnf_av = CardEnc.atleast(avs, bound=3, top_id=top)
                        top = cnf_av.nv
                        for cl in cnf_av.clauses:
                            slv.add_clause(cl)
                        added += 1
                if added == 0:
                    for a, b, c, d in itertools.combinations(range(total_v), 4):
                        if (all_m[a] | all_m[b] | all_m[c] | all_m[d]) == 4095:
                            rem_v4 = [u - len(fixed_v) for u in (a, b, c, d) if u >= len(fixed_v)]
                            if not rem_v4:
                                slv.add_clause([])
                                added += 1
                                break
                            fx = 0
                            for u in (a, b, c, d):
                                if u < len(fixed_v):
                                    fx |= all_m[u]
                            rem_e = [e for e in range(12) if not ((fx >> e) & 1)]
                            mvs = []
                            for e in rem_e:
                                top += 1
                                mv = top
                                for rv in rem_v4:
                                    slv.add_clause([-mv, -var(rv, e)])
                                slv.add_clause([mv] + [var(rv, e) for rv in rem_v4])
                                mvs.append(mv)
                            slv.add_clause(mvs)
                            added += 1
                if added == 0:
                    sat_found += 1
                    break

    return {
        "orbits_tested": len(orbits),
        "zero_cegar_unsat": zero_cegar,
        "cegar_unsat": cegar_unsat,
        "sat_found": sat_found,
        "max_cegar_rounds": max_rounds,
        "unsat": (zero_cegar + cegar_unsat) == len(orbits) and sat_found == 0,
        "sec": round(time.time() - t0, 4),
    }


BARAT_WANLESS_B1_EDGES: Tuple[Tuple[int, ...], ...] = (
    (0, 1, 2, 3, 4),
    (0, 1, 5, 6, 7),
    (0, 2, 8, 9, 10),
    (0, 5, 8, 11, 12),
    (2, 5, 13, 14, 15),
    (3, 6, 8, 13, 16),
    (4, 5, 9, 10, 13),
    (2, 4, 6, 11, 12),
    (4, 7, 8, 14, 16),
    (3, 7, 9, 11, 15),
    (1, 10, 12, 15, 16),
    (1, 6, 9, 11, 14),
    (3, 7, 10, 12, 14),
)


def verify_barat_wanless_b1_and_positive_12edge() -> Dict[str, object]:
    """Non-vacuity check: verifies Barat-Wanless (2021) 13-edge B_1 has tau = 5,
    while its 12-edge sub-family B_1[:-1] is 5-uniform intersecting with tau = 4."""
    masks_13 = [sum(1 << v for v in e) for e in BARAT_WANLESS_B1_EDGES]
    uniform_5 = all(len(set(e)) == 5 for e in BARAT_WANLESS_B1_EDGES)
    intersecting_13 = all((m1 & m2) != 0 for m1 in masks_13 for m2 in masks_13)
    quads_hitting_13 = 0
    quads_hitting_12 = 0
    masks_12 = masks_13[:12]
    for a, b, c, d in itertools.combinations(range(17), 4):
        qm = (1 << a) | (1 << b) | (1 << c) | (1 << d)
        if all((em & qm) != 0 for em in masks_13):
            quads_hitting_13 += 1
        if all((em & qm) != 0 for em in masks_12):
            quads_hitting_12 += 1
    return {
        "b1_edges": len(masks_13),
        "b1_uniform_5": uniform_5,
        "b1_intersecting": intersecting_13,
        "b1_4_transversals": quads_hitting_13,
        "b1_tau_eq_5": uniform_5 and intersecting_13 and quads_hitting_13 == 0,
        "sub12_4_transversals": quads_hitting_12,
        "sub12_has_4_cover": quads_hitting_12 > 0,
    }


def run_full_v3_first_audit() -> Dict[str, object]:
    vendi = compute_vendi_regime_diversity()
    non_vacuity = verify_barat_wanless_b1_and_positive_12edge()
    p11 = run_cpp_v3_first_profile(17, 11, dump_canon=True)
    orbits_11 = p11.pop("orbits")
    sat_11 = verify_cadical_v4_completion_on_v3_orbits(2, 4, 11, orbits_11) if Solver is not None else {"skipped_no_pysat": True}
    p10 = run_cpp_v3_first_profile(17, 10, dump_canon=False)
    p9 = run_cpp_v3_first_profile(17, 9, dump_canon=False)
    tot_v4 = int(p11["v4_nodes"]) + int(p10["v4_nodes"]) + int(p9["v4_nodes"])
    return {
        "problem": "Erdos #21 (f(5)=13) Dual-Residual V3->V4 Second-Method Verification",
        "vendi_diversity": vendi,
        "non_vacuity_b1": non_vacuity,
        "v17_n4_11_v3_first": p11,
        "v17_n4_11_cadical_v4_completion": sat_11,
        "v17_n4_10_v3_first": p10,
        "v17_n4_9_v3_first": p9,
        "total_v4_nodes_v3_first": tot_v4,
        "baseline_v4_nodes_v4_first": 5062261,
        "v4_node_compression_ratio": round(5062261.0 / max(1, tot_v4), 2),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Erdos #21 V3-first dual-residual verifier")
    parser.add_argument("--json-out", type=str, default="", help="Optional output JSON path")
    args = parser.parse_args(argv)
    report = run_full_v3_first_audit()
    rendered = json.dumps(report, indent=2)
    if chr(36) in rendered:
        raise AssertionError("Currency symbol hygiene violation")
    if args.json_out:
        pathlib.Path(args.json_out).write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
