#!/usr/bin/env python3
"""Clean-room Carbon COI=0 multi-engine verifier for BLG-55B5D426 Set Cover F_2-rank sequences.

Task ID: OEIS-CARBON-BLG55B5D426-20261206
Referee Account: fsporkulubu9@gmail.com (COI=0 vs producer mulayimabi98@gmail.com and Neon alchengtang7@gmail.com)
Candidates:
  - OEIS-31331-339D27-1 (R=3, h=3..11, offset 3,1 / table offset 1): [1, 2, 6, 12, 30, 60, 140, 280, 628]
  - OEIS-31331-339D27-2 (R=4, h=4..11, offset 4,1 / table offset 1): [1, 2, 8, 16, 46, 92, 232, 464]
Primary Reference:
  Lin Chen, Yuchen Mao, Guochuan Zhang, "Refuting the Set Cover Conjecture via Decision Sparsification",
  arXiv:2612.05587v1 (3 Dec 2026), Section 6.4, Lemma 6.4 (Structure of M_{<R}) and Lemma 6.5 (Rank bound).

KURAL-3 STRICT: Zero ASCII-36 characters; strictly USD nomenclature (0.0000 USD).

Three independent clean-room verification engines:
  1. Engine 1 (Embedded C++17 -O2 64-bit Word-Packed GF(2) Eliminator):
     - Part 1A (Ungraded Cell-Swap Basis {0,1}^h, h <= 9): Builds I - M_{<R} = Pi_* sum_{|A|>=R} prod_{j in A} N_j
       directly from bit-flip involutions Pi_j(a) = a ^ (1 << j) without using any graded basis transformation.
     - Part 1B (Graded Boolean Submask Poset Basis, h <= 13): Word-packed uint64_t Gaussian elimination over F_2
       reproducing R=3 (h=3..13) and R=4 (h=4..13), including the h=12,13 Lemma 6.5 saturation-break witnesses.
  2. Engine 2 (Pure Python Ungraded Cell-Swap Operator Action, h <= 7):
     Applies commuting nilpotent operators N_j(v)[a] = v[a] ^ v[a ^ (1 << j)] directly on F_2^{2^h}.
  3. Engine 3 (Pure Python O(3^h) Submask Bitmask Poset & Transpose Eliminator, h <= 11):
     Builds X_{h,R}[T, S] = [S subseteq T and |T \\ S| >= R] and verifies rank(X_{h,R}) == rank(X_{h,R}^T)
     for all claimed terms of OEIS-31331-339D27-1 and OEIS-31331-339D27-2.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path
import subprocess
import tempfile
from typing import Any

CLAIMED_R3_H3_11: tuple[int, ...] = (1, 2, 6, 12, 30, 60, 140, 280, 628)
CLAIMED_R4_H4_11: tuple[int, ...] = (1, 2, 8, 16, 46, 92, 232, 464)

EXPECTED_EXTENDED_R3_H3_13: tuple[int, ...] = (
    1, 2, 6, 12, 30, 60, 140, 280, 628, 1256, 2744,
)
EXPECTED_EXTENDED_R4_H4_13: tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1092, 2184,
)

PG_SHA256_R3 = "95fa61422116197ce764529d475da2fed8768a650a3d0ca2f74c37c5212fbabf"
PG_SHA256_R4 = "2e8cff9e7bca491de7d4c8dc4bfed4124fb052449288a5c74be7974625c2c550"

CPP17_SOURCE = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

static int gf2_rank_packed(const std::vector<std::vector<uint64_t>>& rows, int ncols) {
    const int nwords = (ncols + 63) / 64;
    std::vector<std::vector<uint64_t>> basis(ncols);
    std::vector<uint8_t> has_piv(ncols, 0);
    int rank = 0;
    for (auto cur : rows) {
        for (int w = 0; w < nwords; ++w) {
            uint64_t word = cur[w];
            while (word) {
                const int bit = __builtin_ctzll(word);
                const int col = (w << 6) + bit;
                if (has_piv[col]) {
                    const auto& bvec = basis[col];
                    for (int k = w; k < nwords; ++k) {
                        cur[k] ^= bvec[k];
                    }
                    word = cur[w];
                } else {
                    basis[col] = std::move(cur);
                    has_piv[col] = 1;
                    ++rank;
                    goto next_row;
                }
            }
        }
        next_row:;
    }
    return rank;
}

static int rank_ungraded_cell_swap(int h, int R) {
    const int dim = 1 << h;
    const int nwords = (dim + 63) / 64;
    std::vector<int> flip_parity(h + 1, 0);
    for (int b = 0; b <= h; ++b) {
        const int rem = h - b;
        const int lo = std::max(0, R - b);
        int par = 0;
        for (int k = lo; k <= rem; ++k) {
            if (((rem & k) == k)) par ^= 1;
        }
        flip_parity[b] = par;
    }
    const int full_mask = dim - 1;
    std::vector<std::vector<uint64_t>> rows(dim, std::vector<uint64_t>(nwords, 0));
    for (int col = 0; col < dim; ++col) {
        for (int B = 0; B < dim; ++B) {
            const int b = __builtin_popcount(static_cast<unsigned>(B));
            if (flip_parity[b]) {
                const int out_cell = full_mask ^ col ^ B;
                rows[out_cell][col >> 6] ^= (uint64_t(1) << (col & 63));
            }
        }
    }
    return gf2_rank_packed(rows, dim);
}

static int rank_graded_poset(int h, int R) {
    if (h < R) return 0;
    const int dim = 1 << h;
    std::vector<int> col_idx(dim, -1);
    std::vector<int> row_masks;
    int ncols = 0;
    row_masks.reserve(dim);
    for (int m = 0; m < dim; ++m) {
        const int wt = __builtin_popcount(static_cast<unsigned>(m));
        if (wt <= h - R) col_idx[m] = ncols++;
        if (wt >= R) row_masks.push_back(m);
    }
    const int nrows = static_cast<int>(row_masks.size());
    const int nwords = (ncols + 63) / 64;
    std::vector<std::vector<uint64_t>> rows(nrows, std::vector<uint64_t>(nwords, 0));
    for (int r = 0; r < nrows; ++r) {
        const int T = row_masks[r];
        const int wtT = __builtin_popcount(static_cast<unsigned>(T));
        auto& rvec = rows[r];
        for (int S = T; ; S = (S - 1) & T) {
            const int wtS = __builtin_popcount(static_cast<unsigned>(S));
            if (wtT - wtS >= R) {
                const int c = col_idx[S];
                rvec[c >> 6] |= (uint64_t(1) << (c & 63));
            }
            if (S == 0) break;
        }
    }
    return gf2_rank_packed(rows, ncols);
}

int main() {
    std::cout << "{";
    std::cout << "\"swap_r3\":[";
    for (int h = 3; h <= 9; ++h) {
        if (h > 3) std::cout << ",";
        std::cout << rank_ungraded_cell_swap(h, 3);
    }
    std::cout << "],\"swap_r4\":[";
    for (int h = 4; h <= 9; ++h) {
        if (h > 4) std::cout << ",";
        std::cout << rank_ungraded_cell_swap(h, 4);
    }
    std::cout << "],\"poset_r3\":[";
    for (int h = 3; h <= 13; ++h) {
        if (h > 3) std::cout << ",";
        std::cout << rank_graded_poset(h, 3);
    }
    std::cout << "],\"poset_r4\":[";
    for (int h = 4; h <= 13; ++h) {
        if (h > 4) std::cout << ",";
        std::cout << rank_graded_poset(h, 4);
    }
    std::cout << "]}\n";
    return 0;
}
"""


def gf2_rank_int_bitmasks(row_masks: list[int]) -> int:
    """Exact GF(2) rank of integer bitmask rows via MSB pivot dictionary."""
    basis: dict[int, int] = {}
    for row in row_masks:
        cur = row
        while cur:
            piv_bit = cur.bit_length() - 1
            if piv_bit in basis:
                cur ^= basis[piv_bit]
            else:
                basis[piv_bit] = cur
                break
    return len(basis)


def engine2_python_cell_swap_rank(h: int, r_thresh: int) -> int:
    """Engine 2: Direct action of sum_{|A|>=R} prod_{j in A} (I + Pi_j) on F_2^{2^h}."""
    dim = 1 << h
    subsets_ge_r = [
        comb
        for sz in range(r_thresh, h + 1)
        for comb in itertools.combinations(range(h), sz)
    ]
    col_images: list[int] = []
    for basis_cell in range(dim):
        acc = [0] * dim
        for subset_a in subsets_ge_r:
            vec = [0] * dim
            vec[basis_cell] = 1
            for j in subset_a:
                step = 1 << j
                vec = [vec[idx] ^ vec[idx ^ step] for idx in range(dim)]
            for idx in range(dim):
                acc[idx] ^= vec[idx]
        full = dim - 1
        mask = 0
        for idx in range(dim):
            if acc[full ^ idx]:
                mask |= 1 << idx
        col_images.append(mask)
    return gf2_rank_int_bitmasks(col_images)


def engine3_python_poset_and_transpose_rank(h: int, r_thresh: int) -> tuple[int, int]:
    """Engine 3: O(3^h) submask-enumerated Boolean poset matrix rank and transpose rank."""
    dim = 1 << h
    pop = [idx.bit_count() for idx in range(dim)]
    col_idx = [-1] * dim
    ncols = 0
    active_rows: list[int] = []
    for m in range(dim):
        if pop[m] <= h - r_thresh:
            col_idx[m] = ncols
            ncols += 1
        if pop[m] >= r_thresh:
            active_rows.append(m)

    row_bitmasks: list[int] = []
    col_bitmasks: list[int] = [0] * ncols

    for r_idx, t_mask in enumerate(active_rows):
        wt_t = pop[t_mask]
        rmask = 0
        r_bit = 1 << r_idx
        sub = t_mask
        while True:
            if wt_t - pop[sub] >= r_thresh:
                c_idx = col_idx[sub]
                rmask |= 1 << c_idx
                col_bitmasks[c_idx] |= r_bit
            if sub == 0:
                break
            sub = (sub - 1) & t_mask
        row_bitmasks.append(rmask)

    return gf2_rank_int_bitmasks(row_bitmasks), gf2_rank_int_bitmasks(col_bitmasks)


def run_cpp17_engine() -> dict[str, list[int]]:
    with tempfile.TemporaryDirectory(prefix="coi0_f2rank_") as tmpdir:
        cpp_path = Path(tmpdir) / "f2rank_coi0.cpp"
        bin_path = Path(tmpdir) / "f2rank_coi0"
        cpp_path.write_text(CPP17_SOURCE, encoding="utf-8")
        subprocess.run(
            ["g++", "-std=c++17", "-O2", str(cpp_path), "-o", str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        proc = subprocess.run(
            [str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
            timeout=12,
        )
        return json.loads(proc.stdout)


def lemma_6_5_bound(h: int, r_thresh: int) -> int:
    """Upper bound from Lemma 6.5 of arXiv:2612.05587v1: 2 * sum_{i=0}^{floor((h-R)/2)} C(h, i)."""
    j0 = (h - r_thresh) // 2
    return 2 * sum(math.comb(h, i) for i in range(j0 + 1))


def a100071_term(n: int) -> int:
    """OEIS A100071: a(n) = n * C(n - 1, (n - 1) // 2) for n >= 1."""
    return n * math.comb(n - 1, (n - 1) // 2)


def compute_canonical_terms_sha256(terms: tuple[int, ...]) -> dict[str, str]:
    csv_no_space = ",".join(str(x) for x in terms)
    json_compact = json.dumps(list(terms), separators=(",", ":"))
    json_spaced = json.dumps(list(terms))
    return {
        "csv_no_space": hashlib.sha256(csv_no_space.encode("utf-8")).hexdigest(),
        "json_compact": hashlib.sha256(json_compact.encode("utf-8")).hexdigest(),
        "json_spaced": hashlib.sha256(json_spaced.encode("utf-8")).hexdigest(),
    }


def run_coi0_audit() -> dict[str, Any]:
    # 1. C++17 Engine (Cell-Swap h<=9 + O(3^h) Submask Poset h<=13)
    cpp_res = run_cpp17_engine()
    assert tuple(cpp_res["poset_r3"][:9]) == CLAIMED_R3_H3_11
    assert tuple(cpp_res["poset_r4"][:8]) == CLAIMED_R4_H4_11
    assert tuple(cpp_res["poset_r3"]) == EXPECTED_EXTENDED_R3_H3_13
    assert tuple(cpp_res["poset_r4"]) == EXPECTED_EXTENDED_R4_H4_13
    assert cpp_res["swap_r3"] == cpp_res["poset_r3"][:7]
    assert cpp_res["swap_r4"] == cpp_res["poset_r4"][:6]

    # 2. Pure Python Engine 2 (Direct Ungraded Cell-Swap Tensor Action, h<=7)
    py_swap_r3 = [engine2_python_cell_swap_rank(h, 3) for h in range(3, 8)]
    py_swap_r4 = [engine2_python_cell_swap_rank(h, 4) for h in range(4, 8)]
    assert tuple(py_swap_r3) == CLAIMED_R3_H3_11[:5]
    assert tuple(py_swap_r4) == CLAIMED_R4_H4_11[:4]

    # 3. Pure Python Engine 3 (O(3^h) Submask Poset & Transpose Rank for ALL claimed terms h<=11)
    py_poset_r3: list[int] = []
    for h in range(3, 12):
        rk, rk_t = engine3_python_poset_and_transpose_rank(h, 3)
        assert rk == rk_t, f"R=3 transpose rank mismatch at h={h}"
        py_poset_r3.append(rk)
    py_poset_r4: list[int] = []
    for h in range(4, 12):
        rk, rk_t = engine3_python_poset_and_transpose_rank(h, 4)
        assert rk == rk_t, f"R=4 transpose rank mismatch at h={h}"
        py_poset_r4.append(rk)

    assert tuple(py_poset_r3) == CLAIMED_R3_H3_11
    assert tuple(py_poset_r4) == CLAIMED_R4_H4_11

    # 4. Structural algebraic laws: odd (h-R) doubling, A100071 9th-term divergence, Lemma 6.5 saturation/break
    r3_ext = cpp_res["poset_r3"]
    r4_ext = cpp_res["poset_r4"]
    for idx in range(1, len(r3_ext), 2):
        assert r3_ext[idx] == 2 * r3_ext[idx - 1], f"R=3 doubling failed at index {idx}"
    for idx in range(1, len(r4_ext), 2):
        assert r4_ext[idx] == 2 * r4_ext[idx - 1], f"R=4 doubling failed at index {idx}"

    a100071_prefix = tuple(a100071_term(n) for n in range(1, 12))
    assert a100071_prefix[:8] == CLAIMED_R3_H3_11[:8]
    assert a100071_prefix[8] == 630 and CLAIMED_R3_H3_11[8] == 628

    r4_odd_saturations = {
        h: (r4_ext[h - 4], lemma_6_5_bound(h, 4)) for h in (5, 7, 9, 11, 13)
    }
    assert all(r4_odd_saturations[h][0] == r4_odd_saturations[h][1] for h in (5, 7, 9, 11))
    assert r4_odd_saturations[13] == (2184, 2186)

    # 5. PG17 terimler_sha256 match
    sha_r3 = compute_canonical_terms_sha256(CLAIMED_R3_H3_11)
    sha_r4 = compute_canonical_terms_sha256(CLAIMED_R4_H4_11)
    assert PG_SHA256_R3 in sha_r3.values(), f"R=3 sha mismatch: {sha_r3}"
    assert PG_SHA256_R4 in sha_r4.values(), f"R=4 sha mismatch: {sha_r4}"

    # 6. KURAL-3 chr(36) == 0 & file SHA-256
    self_bytes = Path(__file__).read_bytes()
    chr36_count = self_bytes.decode("utf-8").count(chr(36))
    assert chr36_count == 0, f"chr(36) violation: {chr36_count}"
    script_sha256 = hashlib.sha256(self_bytes).hexdigest()

    verdict = {
        "task_id": "OEIS-CARBON-BLG55B5D426-20261206",
        "status": "ALL_CARBON_COI0_SETCOVER_F2RANK_CHECKS_PASSED",
        "referee_role": "CARBON_COI0",
        "referee_account": "fsporkulubu9@gmail.com",
        "producer_account": "mulayimabi98@gmail.com",
        "cost_usd": "0.0000 USD",
        "chr36_count": chr36_count,
        "script_sha256": script_sha256,
        "decision": "ONAY",
        "candidates": {
            "OEIS-31331-339D27-1": {
                "R": 3,
                "claimed_h3_11": list(CLAIMED_R3_H3_11),
                "extended_h3_13": list(r3_ext),
                "pg_terimler_sha256": PG_SHA256_R3,
                "a100071_divergence_h11": [628, 630],
                "decision": "ONAY",
            },
            "OEIS-31331-339D27-2": {
                "R": 4,
                "claimed_h4_11": list(CLAIMED_R4_H4_11),
                "extended_h4_13": list(r4_ext),
                "pg_terimler_sha256": PG_SHA256_R4,
                "lemma_6_5_odd_h_check": {str(k): list(v) for k, v in r4_odd_saturations.items()},
                "decision": "ONAY",
            },
        },
    }
    print(json.dumps(verdict, indent=2))
    return verdict


if __name__ == "__main__":
    run_coi0_audit()
