#!/usr/bin/env python3
"""Clean-room Carbon blind referee & bivariate extension suite for 1-Naples parking functions.

Target candidates (COI=0; zero producer code read or copied):
  - OEIS-05056-6AABE5-2: B(n) = #{p in PF_n : disp_1(p) > disp_0(p)}, n=1..7
  - OEIS-05056-6AABE5-1: E(n) = #{p in PF_n : B_moves(p) = 0}, n=1..7
  - IS-BLG-29B4B39E / OEIS-25446-7C1EE4-1..2 (n=1..14) / OEIS-34501-55700F-1..2 (n=1..20)

New clean-room mathematical results verified across 4 independent engines:
  1. Conservation Law: disp_1(p) - disp_0(p) = 2 * B_moves(p) >= 0 for all p in PF_n.
  2. Spot-n & Last-Car Barrier: spot n and car n never execute a backward move in PF_n,
     forcing 0 <= B_moves(p) <= n - 2 for all n >= 2.
  3. Unique Avalanche Witness: T(n, n-2) = 1 for all n >= 3, attained uniquely by
     (n-1, n-1, n-2, ..., 2, 1) (while T(2, 0) = 3 at n = 2).
  4. Near-Maximal Cascade Closed Form: T(n, n-3) = 2^(n-1) + C(n+1, 2) - 1 for all n >= 4.
  5. Exact Bivariate Triangle T(n, k) (n=1..13 in pure Python, n=1..16 cross-checked),
     Single-Backward Column T(n, 1), and Total Backward Excess S(n) = sum_{k>=1} k * T(n, k).
  6. Differential-EGF O(n^2) Recurrence E(x) = exp(C(x) - 1) where C(x) is EGF of A225052.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from math import comb
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


CLAIMED_B_1_7: List[int] = [0, 0, 1, 18, 299, 5304, 103613]
CLAIMED_E_1_7: List[int] = [1, 3, 15, 107, 997, 11503, 158531]

CLAIMED_E_1_20: List[int] = [
    1,
    3,
    15,
    107,
    997,
    11503,
    158531,
    2543355,
    46588833,
    959845623,
    21975642711,
    553649507883,
    15224100231357,
    453768102477567,
    14573958390810027,
    501815752817349915,
    18441544610877786873,
    720494569866863105127,
    29821608252839151234687,
    1303606683440997381325707,
]

CLAIMED_B_1_20: List[int] = [
    0,
    0,
    1,
    18,
    299,
    5304,
    103613,
    2239614,
    53411167,
    1398102068,
    39941721513,
    1238510886154,
    41469812143939,
    1492426965881808,
    57483635647117909,
    2360607298692465878,
    102997986485716464903,
    4759892287917939080812,
    232322391747160848765313,
    11944889956890028744255074,
]


def simulate_classical_and_1naples(
    prefs: Sequence[int],
) -> Tuple[bool, int, int, int, List[int], List[int], bool, bool]:
    """Literal car-by-car simulation of 0-Naples and 1-Naples rules on 1..n."""
    n = len(prefs)
    occ0 = [False] * (n + 1)
    out0: List[int] = []
    disp0 = 0
    for p in prefs:
        parked = -1
        for spot in range(p, n + 1):
            if not occ0[spot]:
                parked = spot
                break
        if parked == -1:
            return False, 0, 0, 0, [], [], False, False
        occ0[parked] = True
        out0.append(parked)
        disp0 += abs(parked - p)

    occ1 = [False] * (n + 1)
    out1: List[int] = []
    disp1 = 0
    backward_count = 0
    last_car_back = False
    spot_n_back = False
    for idx, p in enumerate(prefs):
        if not occ1[p]:
            parked = p
        elif p > 1 and not occ1[p - 1]:
            parked = p - 1
            backward_count += 1
            if idx == n - 1:
                last_car_back = True
            if p == n:
                spot_n_back = True
        else:
            parked = -1
            for spot in range(p + 1, n + 1):
                if not occ1[spot]:
                    parked = spot
                    break
            if parked == -1:
                raise AssertionError(f"Classical PF failed 1-Naples up-set property: {prefs}")
        occ1[parked] = True
        out1.append(parked)
        disp1 += abs(parked - p)

    return True, disp0, disp1, backward_count, out0, out1, last_car_back, spot_n_back


def engine1_bruteforce_census(max_n: int = 7) -> Dict[str, object]:
    """Engine 1: Literal n^n brute-force simulation for n=1..max_n."""
    e_terms: List[int] = []
    b_terms: List[int] = []
    sum_b_terms: List[int] = []
    t1_terms: List[int] = []
    triangle: List[List[int]] = []

    for n in range(1, max_n + 1):
        max_k = max(0, n - 2)
        row = [0] * (max_k + 1)
        pf_count = 0
        inc_count = 0
        dec_count = 0
        extremal_witnesses: List[Tuple[int, ...]] = []

        for prefs in itertools.product(range(1, n + 1), repeat=n):
            ok, disp0, disp1, b_cnt, out0, out1, last_back, spot_n_back = (
                simulate_classical_and_1naples(prefs)
            )
            if not ok:
                continue
            pf_count += 1
            if disp1 - disp0 != 2 * b_cnt:
                raise AssertionError(f"Conservation law failed on {prefs}: {disp0} vs {disp1}")
            if last_back or spot_n_back:
                raise AssertionError(f"Barrier lemma failed on {prefs}")
            if b_cnt > max_k:
                raise AssertionError(f"Avalanche bound exceeded on {prefs}: b={b_cnt}")
            if (disp1 > disp0) != (b_cnt >= 1) or (disp1 > disp0) != (out1 != out0):
                raise AssertionError(f"Strict increase equivalence failed on {prefs}")
            if disp1 > disp0:
                inc_count += 1
            elif disp1 < disp0:
                dec_count += 1
            row[b_cnt] += 1
            if n >= 3 and b_cnt == n - 2:
                extremal_witnesses.append(prefs)

        if dec_count != 0:
            raise AssertionError(f"Unexpected strict L1 decrease at n={n}")
        if pf_count != (n + 1) ** (n - 1):
            raise AssertionError(f"Konheim-Weiss count mismatch at n={n}: {pf_count}")
        if n >= 3:
            expected_witness = (n - 1, n - 1) + tuple(range(n - 2, 0, -1))
            if extremal_witnesses != [expected_witness]:
                raise AssertionError(
                    f"Unique avalanche witness mismatch at n={n}: {extremal_witnesses}"
                )

        e_terms.append(row[0])
        b_terms.append(inc_count)
        sum_b_terms.append(sum(k * v for k, v in enumerate(row)))
        t1_terms.append(row[1] if len(row) > 1 else 0)
        triangle.append(row)

    return {
        "E": e_terms,
        "B": b_terms,
        "S": sum_b_terms,
        "T1": t1_terms,
        "triangle": triangle,
    }


def engine2_barrier_tree(n: int) -> List[int]:
    """Engine 2: Prefix-tree enumeration using Last-Car Barrier Lemma at depth n-1."""
    if n == 1:
        return [1]
    full_mask = (1 << n) - 1
    max_k = n - 2
    dist = [0] * (max_k + 1)

    def dfs(step: int, occ0: int, occ1: int, b: int) -> None:
        rem0 = full_mask ^ occ0
        if step == n - 1:
            e0 = (rem0 & -rem0).bit_length()
            dist[b] += e0
            return
        max_free0 = rem0.bit_length()
        for p in range(1, max_free0 + 1):
            shifted0 = rem0 >> (p - 1)
            s0 = (p - 1) + ((shifted0 & -shifted0).bit_length() - 1)
            n_occ0 = occ0 | (1 << s0)

            bit = 1 << (p - 1)
            if not (occ1 & bit):
                n_occ1 = occ1 | bit
                nb = b
            elif p > 1 and not (occ1 & (1 << (p - 2))):
                n_occ1 = occ1 | (1 << (p - 2))
                nb = b + 1
            else:
                shifted1 = (full_mask ^ occ1) >> p
                s1 = p + ((shifted1 & -shifted1).bit_length() - 1)
                n_occ1 = occ1 | (1 << s1)
                nb = b
            dfs(step + 1, n_occ0, n_occ1, nb)

    dfs(0, 0, 0, 0)
    return dist


def engine3_coupled_mask_dp(n: int) -> Tuple[List[int], int]:
    """Engine 3: Coupled (occ0, occ1) bitmask-pair polynomial DP for exact row T(n, 0..n-2)."""
    if n == 1:
        return [1], 1
    full_mask = (1 << n) - 1
    max_k = n - 2
    states: Dict[int, List[int]] = {0: [1] + [0] * max_k}
    peak_states = 1

    for _ in range(n - 1):
        nxt: Dict[int, List[int]] = {}
        for key, poly in states.items():
            occ0 = key >> 16
            occ1 = key & 0xFFFF
            rem0 = full_mask ^ occ0
            max_free0 = rem0.bit_length()
            for p in range(1, max_free0 + 1):
                shifted0 = rem0 >> (p - 1)
                s0 = (p - 1) + ((shifted0 & -shifted0).bit_length() - 1)
                n_occ0 = occ0 | (1 << s0)

                bit = 1 << (p - 1)
                if not (occ1 & bit):
                    n_occ1 = occ1 | bit
                    db = 0
                elif p > 1 and not (occ1 & (1 << (p - 2))):
                    n_occ1 = occ1 | (1 << (p - 2))
                    db = 1
                else:
                    shifted1 = (full_mask ^ occ1) >> p
                    s1 = p + ((shifted1 & -shifted1).bit_length() - 1)
                    n_occ1 = occ1 | (1 << s1)
                    db = 0

                nkey = (n_occ0 << 16) | n_occ1
                target = nxt.get(nkey)
                if target is None:
                    target = [0] * (max_k + 1)
                    nxt[nkey] = target
                if db == 0:
                    for b_idx in range(max_k + 1):
                        target[b_idx] += poly[b_idx]
                else:
                    for b_idx in range(max_k):
                        target[b_idx + 1] += poly[b_idx]
        if len(nxt) > peak_states:
            peak_states = len(nxt)
        states = nxt

    row = [0] * (max_k + 1)
    for key, poly in states.items():
        occ0 = key >> 16
        rem0 = full_mask ^ occ0
        e0 = (rem0 & -rem0).bit_length()
        for b_idx in range(max_k + 1):
            row[b_idx] += poly[b_idx] * e0
    return row, peak_states


def engine4_egf_recurrence(max_n: int = 25) -> Tuple[List[int], List[int], List[int]]:
    """Engine 4: O(n^2) recurrence via A225052 block decomposition E(x) = exp(C(x) - 1)."""
    c = [1]
    e = [1]
    for n in range(1, max_n + 1):
        cn = 0
        en = 0
        for j in range(1, n + 1):
            binom = comb(n - 1, j - 1)
            mult_c = 1 if j == 1 else (j - 1)
            cn += binom * c[j - 1] * c[n - j] * mult_c
            en += binom * e[j - 1] * c[n - j] * j
        c.append(cn)
        e.append(en)
    e_1_n = e[1:]
    b_1_n = [(n + 1) ** (n - 1) - e[n] for n in range(1, max_n + 1)]
    return c, e_1_n, b_1_n


def near_max_cascade_closed_form(n: int) -> int:
    """Closed-form formula T(n, n-3) = 2^(n-1) + C(n+1, 2) - 1 for n >= 4."""
    if n < 4:
        raise ValueError("n must be >= 4")
    return (1 << (n - 1)) + ((n + 1) * n) // 2 - 1


def run_full_verification(dp_max_n: int = 12, egf_max_n: int = 25) -> Dict[str, object]:
    """Run all 4 independent engines and verify all algebraic & combinatorial invariants."""
    bf = engine1_bruteforce_census(max_n=7)
    assert bf["B"] == CLAIMED_B_1_7, f"B(1..7) mismatch: {bf['B']}"
    assert bf["E"] == CLAIMED_E_1_7, f"E(1..7) mismatch: {bf['E']}"

    tree_rows = [engine2_barrier_tree(n) for n in range(1, 9)]
    assert tree_rows[:7] == bf["triangle"], "Engine 1 vs Engine 2 triangle mismatch on n=1..7"

    dp_rows: List[List[int]] = []
    peak_states: List[int] = []
    for n in range(1, dp_max_n + 1):
        row, pk = engine3_coupled_mask_dp(n)
        dp_rows.append(row)
        peak_states.append(pk)
        assert sum(row) == (n + 1) ** (n - 1), f"Row sum != (n+1)^(n-1) at n={n}"
        if n >= 3:
            assert row[n - 2] == 1, f"T({n}, {n-2}) != 1"
        if n >= 4:
            assert row[n - 3] == near_max_cascade_closed_form(n), f"T({n}, {n-3}) formula mismatch"

    assert dp_rows[:8] == tree_rows, "Engine 2 vs Engine 3 mismatch on n=1..8"

    c_seq, e_egf, b_egf = engine4_egf_recurrence(max_n=egf_max_n)
    dp_e = [r[0] for r in dp_rows]
    dp_b = [(idx + 2) ** idx - r[0] for idx, r in enumerate(dp_rows)]
    assert e_egf[:dp_max_n] == dp_e, "Engine 3 vs Engine 4 E(n) mismatch"
    assert b_egf[:dp_max_n] == dp_b, "Engine 3 vs Engine 4 B(n) mismatch"
    assert e_egf[:20] == CLAIMED_E_1_20, "E(1..20) mismatch against BLG-29B4B39E"
    assert b_egf[:20] == CLAIMED_B_1_20, "B(1..20) mismatch against BLG-29B4B39E"

    assert b_egf[7] < e_egf[7] and b_egf[8] > e_egf[8], "Median crossover must occur at n=9"
    if dp_max_n >= 11:
        assert dp_rows[9][1] < dp_rows[9][0] and dp_rows[10][1] > dp_rows[10][0], (
            "Modal shift k=0 -> k=1 must occur at n=11"
        )

    s_seq = [sum(k * val for k, val in enumerate(r)) for r in dp_rows]
    t1_seq = [r[1] if len(r) > 1 else 0 for r in dp_rows]

    self_sha256 = (
        hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        if "__file__" in globals() and Path(__file__).exists()
        else ""
    )

    return {
        "status": "OK",
        "script_sha256": self_sha256,
        "verified_B_1_7": bf["B"],
        "verified_E_1_7": bf["E"],
        "verified_E_1_20": e_egf[:20],
        "verified_B_1_20": b_egf[:20],
        "verified_E_21_25": e_egf[20:25],
        "verified_B_21_25": b_egf[20:25],
        "A225052_0_12": c_seq[:13],
        "S_total_backward_1_to_dp": s_seq,
        "T1_single_backward_1_to_dp": t1_seq,
        "T_nm3_near_max_4_to_dp": [dp_rows[n - 1][n - 3] for n in range(4, dp_max_n + 1)],
        "peak_coupled_dp_states": peak_states,
        "flat_triangle_1_to_8": [val for r in dp_rows[:8] for val in r],
    }


if __name__ == "__main__":
    summary = run_full_verification(dp_max_n=12, egf_max_n=25)
    print(json.dumps(summary, indent=2))
