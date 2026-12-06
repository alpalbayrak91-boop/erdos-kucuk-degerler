#!/usr/bin/env python3
"""
AlpLab Carbon COI=0 Clean-Room Verifier
Task: OEIS-CARBON-BLG55B5D426-20261206
Targets:
  - OEIS-31331-339D27-1 (Set Cover F_2-rank, R=3, h=3..11 + h=12 extension)
  - OEIS-31331-339D27-2 (Set Cover F_2-rank, R=4, h=4..11 + h=12 extension)
Currency policy: USD only (zero ASCII-36 characters).
Clean-room policy: COI=0, written from scratch using only mathematical definitions.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import sys
import time

CANDIDATE_R3_ID = "OEIS-31331-339D27-1"
CANDIDATE_R4_ID = "OEIS-31331-339D27-2"

EXPECTED_R3_H3_TO_11 = [1, 2, 6, 12, 30, 60, 140, 280, 628]
EXPECTED_R4_H4_TO_11 = [1, 2, 8, 16, 46, 92, 232, 464]


def gf2_rank_int_rows(rows: list[int]) -> int:
    """Exact F_2-rank of integer bitmask rows via pivot Gaussian elimination."""
    pivots: dict[int, int] = {}
    for row in rows:
        x = row
        while x:
            msb = x.bit_length() - 1
            piv = pivots.get(msb)
            if piv is None:
                pivots[msb] = x
                break
            x ^= piv
    return len(pivots)


def motor_a_direct_f2_rank(h: int, r_thresh: int) -> int:
    """
    Motor A: Direct 2^h x 2^h matrix X_{h,R}[T, S] = 1 iff S subseteq T and |T \ S| >= R
    over GF(2) using integer bitmask rows and exact Gaussian elimination.
    For h <= 7, also cross-checks every row against full 2^h x 2^h pair enumeration.
    """
    n_dim = 1 << h
    rows: list[int] = [0] * n_dim
    for t_mask in range(n_dim):
        t_pop = t_mask.bit_count()
        if t_pop < r_thresh:
            continue
        max_s_pop = t_pop - r_thresh
        row_bits = 0
        s_mask = t_mask
        while True:
            if s_mask.bit_count() <= max_s_pop:
                row_bits |= 1 << s_mask
            if s_mask == 0:
                break
            s_mask = (s_mask - 1) & t_mask
        rows[t_mask] = row_bits

    if h <= 7:
        for t_mask in range(n_dim):
            bf_bits = 0
            for s_mask in range(n_dim):
                if (s_mask & t_mask) == s_mask and (t_mask ^ s_mask).bit_count() >= r_thresh:
                    bf_bits |= 1 << s_mask
            if bf_bits != rows[t_mask]:
                raise AssertionError(f"Brute-force mismatch at h={h}, R={r_thresh}, T={t_mask}")

    return gf2_rank_int_rows([rw for rw in rows if rw])


def build_pascal_layers_mod2(h_max: int) -> list[list[int]]:
    """
    Builds exact Boolean step matrices E_{h, d} for d = 0..h_max at level h = h_max
    purely from the lower-triangular 2x2 Pascal block recursion:
      E_{0, 0} = [1], E_{0, d>0} = [0]
      E_{m, d} = [[E_{m-1, d}, 0], [E_{m-1, d-1}, E_{m-1, d}]]
    No subset or bit-inclusion operations are used.
    """
    layers: list[list[int]] = [[1]]
    for m in range(1, h_max + 1):
        shift = 1 << (m - 1)
        half = 1 << (m - 1)
        next_layers: list[list[int]] = []
        for d in range(m + 1):
            e_same = layers[d] if d < m else [0] * half
            e_prev = layers[d - 1] if d >= 1 else [0] * half
            top_rows = list(e_same)
            bot_rows = [e_prev[i] | (e_same[i] << shift) for i in range(half)]
            next_layers.append(top_rows + bot_rows)
        layers = next_layers
    return layers


def binomial_tail_coeff_mod2(d: int, r_thresh: int) -> int:
    """
    In GF(2), zeta_h^2 = I, and (X_{h, R} * zeta_h)[T, U] for U subseteq T, d = |T \ U|
    equals sum_{k=R}^{d} C(d, k) mod 2.
    For d == 0 and R >= 1 this is 0; for d >= 1, since sum_{k=0}^{d} C(d, k) = 2^d = 0 mod 2,
    it equals sum_{k=0}^{R-1} C(d, k) mod 2.
    """
    if d <= 0:
        return 0
    acc = 0
    for k in range(min(r_thresh, d + 1)):
        acc ^= math.comb(d, k) & 1
    return acc


def motor_b_pascal_inversion_ranks(h_min: int, h_max: int, r_thresh: int) -> list[int]:
    """
    Motor B: Independent verification + h=12 extension via Pascal lower-triangular
    block recursion and GF(2) subset-zeta inversion Q_{h, R} = X_{h, R} * zeta_h.
    For R == 4, active layers satisfy d == 0 (mod 4), so Q_{h, 4} also splits into
    4 disjoint Hamming-parity-mod-4 blocks; both full and split ranks are cross-checked.
    """
    results: list[int] = []
    layers: list[list[int]] = [[1]]
    for m in range(1, h_max + 1):
        shift = 1 << (m - 1)
        half = 1 << (m - 1)
        next_layers: list[list[int]] = []
        for d in range(m + 1):
            e_same = layers[d] if d < m else [0] * half
            e_prev = layers[d - 1] if d >= 1 else [0] * half
            top_rows = list(e_same)
            bot_rows = [e_prev[i] | (e_same[i] << shift) for i in range(half)]
            next_layers.append(top_rows + bot_rows)
        layers = next_layers

        if m < h_min:
            continue

        active_ds = [d for d in range(1, m + 1) if binomial_tail_coeff_mod2(d, r_thresh) == 1]
        n_dim = 1 << m
        q_rows = [0] * n_dim
        for d in active_ds:
            ld = layers[d]
            for idx in range(n_dim):
                q_rows[idx] ^= ld[idx]

        if r_thresh == 4:
            split_rank = 0
            buckets: list[list[int]] = [[], [], [], []]
            for idx, rw in enumerate(q_rows):
                if rw:
                    buckets[idx.bit_count() & 3].append(rw)
            for b_rows in buckets:
                split_rank += gf2_rank_int_rows(b_rows)
            if m <= 11:
                full_rank = gf2_rank_int_rows([rw for rw in q_rows if rw])
                if split_rank != full_rank:
                    raise AssertionError(f"R=4 split vs full mismatch at h={m}: {split_rank} != {full_rank}")
            results.append(split_rank)
        else:
            results.append(gf2_rank_int_rows([rw for rw in q_rows if rw]))

    return results


def main() -> int:
    t0 = time.perf_counter()
    self_path = Path(__file__).resolve()
    raw_bytes = self_path.read_bytes()
    raw_text = raw_bytes.decode("utf-8")
    chr36_count = raw_text.count(chr(36))
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()

    if chr36_count != 0:
        raise AssertionError(f"Policy violation: found {chr36_count} ASCII-36 characters")

    ta0 = time.perf_counter()
    r3_motor_a = [motor_a_direct_f2_rank(h, 3) for h in range(3, 12)]
    r4_motor_a = [motor_a_direct_f2_rank(h, 4) for h in range(4, 12)]
    ta_sec = round(time.perf_counter() - ta0, 4)

    tb0 = time.perf_counter()
    r3_motor_b = motor_b_pascal_inversion_ranks(3, 12, 3)
    r4_motor_b = motor_b_pascal_inversion_ranks(4, 12, 4)
    tb_sec = round(time.perf_counter() - tb0, 4)

    assert r3_motor_a == EXPECTED_R3_H3_TO_11, f"R=3 Motor A mismatch: {r3_motor_a}"
    assert r3_motor_b[:9] == EXPECTED_R3_H3_TO_11, f"R=3 Motor B mismatch: {r3_motor_b[:9]}"
    assert r4_motor_a == EXPECTED_R4_H4_TO_11, f"R=4 Motor A mismatch: {r4_motor_a}"
    assert r4_motor_b[:8] == EXPECTED_R4_H4_TO_11, f"R=4 Motor B mismatch: {r4_motor_b[:8]}"

    # Cross-check h=12 with Motor A as well if budget permits (<2s)
    tc0 = time.perf_counter()
    r3_h12_motor_a = motor_a_direct_f2_rank(12, 3)
    r4_h12_motor_a = motor_a_direct_f2_rank(12, 4)
    tc_sec = round(time.perf_counter() - tc0, 4)

    assert r3_h12_motor_a == r3_motor_b[9], f"R=3 h=12 cross-check mismatch: {r3_h12_motor_a} vs {r3_motor_b[9]}"
    assert r4_h12_motor_a == r4_motor_b[8], f"R=4 h=12 cross-check mismatch: {r4_h12_motor_a} vs {r4_motor_b[8]}"

    total_sec = round(time.perf_counter() - t0, 4)
    report = {
        "task": "OEIS-CARBON-BLG55B5D426-20261206",
        "coi_status": "COI=0_CLEAN_ROOM",
        "currency_policy": "USD_ONLY",
        "script_path": str(self_path),
        "sha256": sha256_hex,
        "chr36_count": chr36_count,
        "timings_sec": {
            "motor_a_h_le_11": ta_sec,
            "motor_b_h_le_12": tb_sec,
            "motor_a_h12_crosscheck": tc_sec,
            "total": total_sec,
        },
        "candidates": {
            CANDIDATE_R3_ID: {
                "R": 3,
                "offset": 1,
                "h_range_candidate": "3..11",
                "expected_h3_11": EXPECTED_R3_H3_TO_11,
                "motor_a_h3_11": r3_motor_a,
                "motor_b_h3_12": r3_motor_b,
                "motor_a_h12": r3_h12_motor_a,
                "h12_term": r3_motor_b[9],
                "exact_match_h3_11": r3_motor_a == EXPECTED_R3_H3_TO_11 == r3_motor_b[:9],
                "exact_match_h12": r3_h12_motor_a == r3_motor_b[9],
            },
            CANDIDATE_R4_ID: {
                "R": 4,
                "offset": 1,
                "h_range_candidate": "4..11",
                "expected_h4_11": EXPECTED_R4_H4_TO_11,
                "motor_a_h4_11": r4_motor_a,
                "motor_b_h4_12": r4_motor_b,
                "motor_a_h12": r4_h12_motor_a,
                "h12_term": r4_motor_b[8],
                "exact_match_h4_11": r4_motor_a == EXPECTED_R4_H4_TO_11 == r4_motor_b[:8],
                "exact_match_h12": r4_h12_motor_a == r4_motor_b[8],
            },
        },
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
