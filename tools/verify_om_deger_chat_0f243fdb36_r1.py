#!/usr/bin/env python3
"""Independent `-O`-safe verification suite for OM-DEGER-chat-0f243fdb36-R1 (Erdos Problem 359 / A002048)."""

from __future__ import annotations

import decimal
import json
import math
import time
from typing import Dict, List, Tuple


F_867_1_46: List[int] = [
    1, 2, 2, 3, 4, 4, 5, 5, 6, 6,
    7, 7, 8, 8, 9, 9, 10, 10, 11, 12,
    12, 12, 13, 14, 14, 15, 15, 16, 17, 17,
    17, 18, 19, 20, 20, 21, 22, 22, 23, 24,
    25, 25, 25, 26, 27, 27,
]

G3_1_30: List[int] = [
    1, 2, 3, 4, 5, 7, 8, 11, 13, 17,
    18, 23, 25, 28, 33, 34, 36, 37, 42, 43,
    45, 46, 47, 50, 52, 55, 57, 60, 62, 63,
]

B4_1_30: List[int] = [
    1, 2, 4, 5, 8, 10, 14, 15, 16, 20,
    21, 22, 25, 26, 28, 30, 33, 34, 35, 38,
    40, 42, 44, 46, 48, 49, 50, 52, 53, 56,
]

E3_A394576_1_25: List[int] = [
    1, 2, 3, 4, 5, 7, 8, 10, 11, 13,
    14, 15, 17, 18, 19, 21, 22, 23, 24, 26,
    27, 28, 30, 31, 32,
]

E4_A394676_1_25: List[int] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 11,
    12, 13, 15, 16, 17, 19, 20, 21, 23, 24,
    25, 27, 28, 29, 31,
]

B3_A005242_1_25: List[int] = [
    1, 2, 4, 5, 8, 10, 12, 14, 15, 16,
    19, 20, 21, 24, 25, 27, 28, 32, 33, 34,
    37, 38, 40, 42, 43,
]

CHECKPOINTS_50K: Dict[int, Tuple[int, int, int, int]] = {
    100: (274, 4, 33, 8),
    1000: (3165, 6, 1623, 16),
    10000: (39129, 6, 1623, 28),
    50000: (215647, 8, 106659, 43),
}

MULTIPLICITY_10K: Dict[int, Tuple[int, int, int, int, int, int]] = {
    100: (174, 231, 359, 64, 3, 74),
    1000: (2165, 3480, 7072, 1796, 5, 554),
    10000: (29129, 52040, 118654, 33307, 9, 21087),
}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def div4_depth(y: int) -> int:
    depth = 0
    cur = y
    while cur > 0:
        depth += 1
        cur //= 4
    return depth


def compute_a002048_and_audit(n_terms: int = 50000, mult_n: int = 10000) -> Dict[str, object]:
    """Generates A002048(1..n_terms) and audits bounds, runs, gaps, and multiplicities."""
    cap = 230000 if n_terms <= 50000 else n_terms * 6
    forb = bytearray(cap + 1)
    mult = [0] * 45000
    seq: List[int] = []
    cur = 1
    max_gap = 0
    best_run_len = 1
    best_run_start = 1
    cur_run_len = 0
    cur_run_start = 1
    checkpoints_out: Dict[int, Tuple[int, int, int, int]] = {}
    mult_out: Dict[int, Tuple[int, int, int, int, int, int]] = {}

    for idx in range(1, n_terms + 1):
        while cur <= cap and forb[cur]:
            cur += 1
        _require(cur <= cap, f"bitset cap {cap} overflow at n={idx}")
        a_n = cur
        if seq:
            gap = a_n - seq[-1]
            if gap > max_gap:
                max_gap = gap
            if gap == 1:
                cur_run_len += 1
            else:
                cur_run_len = 1
                cur_run_start = a_n
        else:
            cur_run_len = 1
            cur_run_start = a_n
        if cur_run_len > best_run_len:
            best_run_len = cur_run_len
            best_run_start = cur_run_start

        _require(
            3 * idx <= 2 * a_n + 4 * div4_depth(a_n),
            f"4-adic 3/2 lower bound failed at n={idx}, a(n)={a_n}",
        )
        if idx >= 5:
            r_n = (math.isqrt(8 * idx - 15) - 1) // 2
            c2 = idx * (idx - 1) // 2
            _require(
                a_n <= c2 + 1 - r_n,
                f"TEORI Theorem 4 failed at n={idx}: a(n)={a_n} > {c2 + 1 - r_n}",
            )

        if idx in MULTIPLICITY_10K and idx <= mult_n:
            d_n = a_n - idx
            r_tot = 0
            q_tot = 0
            max_r = 0
            max_x = 0
            d_chk = 0
            for x in range(1, a_n):
                rx = mult[x]
                if rx > 0:
                    d_chk += 1
                    r_tot += rx
                    q_tot += rx * rx
                    if rx > max_r:
                        max_r = rx
                        max_x = x
            _require(d_chk == d_n, f"complementarity failed at n={idx}: {d_chk} != {d_n}")
            e_n = (q_tot - r_tot) // 2
            _require(2 * d_n * e_n >= r_tot * (r_tot - d_n), f"CS bound failed at n={idx}")
            mult_out[idx] = (d_n, r_tot, q_tot, e_n, max_r, max_x)

        s = a_n
        for j in range(len(seq) - 1, -1, -1):
            s += seq[j]
            if s <= cap:
                forb[s] = 1
            if idx <= mult_n and s < len(mult):
                mult[s] += 1
            if s > cap and (idx > mult_n or s >= len(mult)):
                break

        seq.append(a_n)
        cur = a_n + 1

        if idx in CHECKPOINTS_50K and idx <= n_terms:
            checkpoints_out[idx] = (a_n, best_run_len, best_run_start, max_gap)

    for k, exp in CHECKPOINTS_50K.items():
        if k <= n_terms:
            _require(checkpoints_out.get(k) == exp, f"checkpoint mismatch at {k}: {checkpoints_out.get(k)} != {exp}")
    for k, exp in MULTIPLICITY_10K.items():
        if k <= mult_n and k <= n_terms:
            _require(mult_out.get(k) == exp, f"multiplicity mismatch at {k}: {mult_out.get(k)} != {exp}")

    return {
        "first_25": seq[:25],
        "checkpoints": checkpoints_out,
        "multiplicity": mult_out,
    }


def solve_hyperbolic_overflow_alpha(beta_num: int, beta_den: int) -> Tuple[str, str]:
    """High-precision bisection for artanh(s) + 1/(1+s) = beta, alpha = beta*(1 - s^2)."""
    decimal.getcontext().prec = 50
    beta = decimal.Decimal(beta_num) / decimal.Decimal(beta_den)
    if beta_num == beta_den:
        return ("0.000000000000", "1.000000000000")

    def f_val(s: decimal.Decimal) -> decimal.Decimal:
        one = decimal.Decimal(1)
        artanh_s = ((one + s) / (one - s)).ln() / decimal.Decimal(2)
        return artanh_s + one / (one + s) - beta

    lo = decimal.Decimal("0")
    hi = decimal.Decimal("0.999999999999999")
    for _ in range(180):
        mid = (lo + hi) / decimal.Decimal(2)
        if f_val(mid) < 0:
            lo = mid
        else:
            hi = mid
    s_star = (lo + hi) / decimal.Decimal(2)
    alpha = beta * (decimal.Decimal(1) - s_star * s_star)
    return (f"{s_star:.12f}", f"{alpha:.12f}")


def generate_generalized_family(mode: str, t_param: int, n_terms: int) -> List[int]:
    """Generates m5 families E_t (exact len t), B_t (2..t), or G_t (>= t)."""
    seq: List[int] = []
    forb = set()
    cur = 1
    for _ in range(n_terms):
        while cur in forb:
            cur += 1
        a_n = cur
        s = a_n
        for length in range(2, len(seq) + 2):
            s += seq[len(seq) + 1 - length]
            allow = (
                (mode == "E" and length == t_param)
                or (mode == "B" and 2 <= length <= t_param)
                or (mode == "G" and length >= t_param)
            )
            if allow:
                forb.add(s)
        seq.append(a_n)
        cur = a_n + 1
    return seq


def verify_m5_families() -> Dict[str, List[int]]:
    e2 = generate_generalized_family("E", 2, 25)
    e3 = generate_generalized_family("E", 3, 25)
    e4 = generate_generalized_family("E", 4, 25)
    b3 = generate_generalized_family("B", 3, 25)
    b4 = generate_generalized_family("B", 4, 30)
    g3 = generate_generalized_family("G", 3, 30)

    _require(e2 == [x for x in range(1, 38) if x % 3 != 0][:25], "E_2 != A001651")
    _require(e3 == E3_A394576_1_25, f"E_3 != A394576: {e3}")
    _require(e4 == E4_A394676_1_25, f"E_4 != A394676: {e4}")
    _require(b3 == B3_A005242_1_25, f"B_3 != A005242: {b3}")
    _require(b4 == B4_1_30, f"B_4 mismatch: {b4}")
    _require(g3 == G3_1_30, f"G_3 mismatch: {g3}")

    for t_val, seq in [(2, e2), (3, e3), (4, e4)]:
        seen_sums = [sum(seq[i : i + t_val]) for i in range(len(seq) - t_val + 1)]
        _require(
            all(seen_sums[i] < seen_sums[i + 1] for i in range(len(seen_sums) - 1)),
            f"E_{t_val} sums not strictly increasing",
        )
        for k_idx, val in enumerate(seq):
            _require(
                (t_val - 1) * (val - 1) <= t_val * k_idx,
                f"exactLen_linear_upper failed for E_{t_val} at k={k_idx}",
            )

    return {"G3_1_30": g3, "B4_1_30": b4, "E3_1_25": e3}


def verify_m6_periodic_and_blocks(max_period: int = 12) -> List[Tuple[int, int, int]]:
    """Verifies m6 Theorem 1 constructive witness len = 2*M*p + 1 for all nonempty periodic subsets up to M=12,
    plus m6 Theorem 3 sparse full-Banach-density blocks B_1..B_6."""
    for mod_m in range(1, max_period + 1):
        for mask in range(1, 1 << mod_m):
            residues = [r + 1 for r in range(mod_m) if (mask >> r) & 1]
            p_cnt = len(residues)
            b1 = sum(
                residues[(1 + j) % p_cnt] + ((1 + j) // p_cnt) * mod_m
                for j in range(p_cnt)
            )
            q_wit = 2 * b1 + (2 * mod_m - 1) * (p_cnt * mod_m)
            len_wit = 2 * mod_m * p_cnt + 1
            total = sum(
                residues[j % p_cnt] + (j // p_cnt) * mod_m
                for j in range(len_wit)
            )
            target = residues[0] + q_wit * mod_m
            _require(len_wit >= 3 and total == target, f"periodic witness failed at M={mod_m}, mask={mask}")

    m6_blocks: List[Tuple[int, int, int]] = [(4, 5, 2)]
    cum_sum = 4 + 5
    for _ in range(2, 7):
        prev_r = m6_blocks[-1][1]
        l_k = cum_sum + 1
        r_k = l_k + prev_r - 1
        m6_blocks.append((l_k, r_k, prev_r))
        cum_sum += (l_k + r_k) * prev_r // 2

    expected_blocks = [
        (4, 5, 2),
        (10, 14, 5),
        (70, 83, 14),
        (1141, 1223, 83),
        (99247, 100469, 1223),
        (122225581, 122326049, 100469),
    ]
    _require(m6_blocks == expected_blocks, f"m6 blocks mismatch: {m6_blocks} != {expected_blocks}")
    elems: List[int] = []
    for l_k, r_k, _ in m6_blocks[:4]:
        elems.extend(range(l_k, r_k + 1))
    elem_set = set(elems)
    for i in range(len(elems)):
        s = elems[i]
        for j in range(i + 1, len(elems)):
            s += elems[j]
            if s > elems[-1]:
                break
            _require(s not in elem_set, f"CSF violation in m6 Theorem 3 blocks: sum={s}")
    return m6_blocks


def solve_f867_exact_python(n_max: int = 26) -> List[int]:
    """Independent pure-Python branch-and-bound solver for Erdos #867 f_867(1..n_max),
    cross-checked against literal 2^N brute-force for N <= 14."""
    results: List[int] = []
    for n_val in range(1, n_max + 1):
        best = [0]
        chosen: List[int] = []

        def dfs(start: int, forb_mask: int) -> None:
            rem = n_val - start + 1
            if len(chosen) + rem <= best[0]:
                return
            avail = (~forb_mask) & (((1 << (n_val + 1)) - 1) ^ ((1 << start) - 1))
            pop = avail.bit_count()
            if len(chosen) + pop <= best[0]:
                return
            if len(chosen) > best[0]:
                best[0] = len(chosen)
            if avail == 0:
                return
            lsb = avail & -avail
            v = lsb.bit_length() - 1
            new_forb = forb_mask
            s = v
            for prev in reversed(chosen):
                s += prev
                if s > n_val:
                    break
                new_forb |= 1 << s
            chosen.append(v)
            dfs(v + 1, new_forb)
            chosen.pop()
            dfs(v + 1, forb_mask)

        dfs(1, 0)
        results.append(best[0])

    for n_val in range(1, min(14, n_max) + 1):
        brute_best = 0
        for mask in range(1 << n_val):
            cnt = mask.bit_count()
            if cnt <= brute_best:
                continue
            arr = [i + 1 for i in range(n_val) if (mask >> i) & 1]
            aset = set(arr)
            ok = True
            for i in range(len(arr)):
                s = arr[i]
                for j in range(i + 1, len(arr)):
                    s += arr[j]
                    if s > n_val:
                        break
                    if s in aset:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                brute_best = cnt
        _require(results[n_val - 1] == brute_best, f"f_867 brute mismatch at N={n_val}")

    _require(results == F_867_1_46[:n_max], f"f_867 mismatch: {results} != {F_867_1_46[:n_max]}")
    return results


def run_all_verifications() -> Dict[str, object]:
    t0 = time.perf_counter()
    a002048_res = compute_a002048_and_audit(50000, 10000)
    _, alpha_1 = solve_hyperbolic_overflow_alpha(1, 1)
    s_43, alpha_43 = solve_hyperbolic_overflow_alpha(4, 3)
    s_32, alpha_32 = solve_hyperbolic_overflow_alpha(3, 2)
    _, alpha_cp = solve_hyperbolic_overflow_alpha(1536, 1021)
    _, alpha_dc = solve_hyperbolic_overflow_alpha(34560, 22783)

    _require(alpha_1 == "1.000000000000", f"alpha(1) mismatch: {alpha_1}")
    _require(s_43 == "0.612718462446" and alpha_43 == "0.832768114370", f"alpha(4/3) mismatch: {s_43}, {alpha_43}")
    _require(s_32 == "0.726229735210" and alpha_32 == "0.708885557545", f"alpha(3/2) mismatch: {s_32}, {alpha_32}")
    _require(alpha_cp == "0.705575928179", f"alpha(1536/1021) mismatch: {alpha_cp}")
    _require(alpha_dc == "0.696190391635", f"alpha(34560/22783) mismatch: {alpha_dc}")

    m5_res = verify_m5_families()
    m6_blocks = verify_m6_periodic_and_blocks(12)
    f867_26 = solve_f867_exact_python(26)
    elapsed = time.perf_counter() - t0
    return {
        "status": "OK",
        "elapsed_s": round(elapsed, 4),
        "checkpoints_50k": a002048_res["checkpoints"],
        "multiplicity_10k": a002048_res["multiplicity"],
        "alpha_3_2": alpha_32,
        "s_star_3_2": s_32,
        "alpha_cp_1996": alpha_cp,
        "alpha_dotcsv_2026": alpha_dc,
        "f867_1_26": f867_26,
        "m6_blocks": m6_blocks,
        "G3_1_15": m5_res["G3_1_30"][:15],
        "B4_1_15": m5_res["B4_1_30"][:15],
    }


if __name__ == "__main__":
    summary = run_all_verifications()
    print(json.dumps(summary, sort_keys=True))
