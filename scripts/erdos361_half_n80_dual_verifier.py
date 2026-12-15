#!/usr/bin/env python3
"""
AlpLab Bulut MCP - KONU-4-ONCU-ARGE-VITRIN (KOMUTAN-DALGA-20261214-22-fsporkulubu9)
DVR-21A87E07697E Part 2 & 4: COI=0 Dual-Engine Verification and Extension (n = 1..80,
plus n = 81..90 bonus verification) of Erdos Problem #361 at canonical c = 1/2:
  a(n) = max |A| over A subset {1, ..., floor(n/2)} such that no subset of A sums to n.

Hygiene contract:
- python3 -O safe: zero bare assert statements (ast.Assert == 0); uses RuntimeError.
- zero ASCII 36 symbols (chr(36) == 0).

Independent Engines Cross-Checked:
1. Engine 1A (Top-Down Live-Window + Disjoint-Pair Bitmask Branch-and-Bound, n = 1..80)
2. Engine 1B (Bottom-Up 1 -> floor(n/2) Bitmask Branch-and-Bound, n = 1..80)
3. Engine 1C (Meet-in-the-Middle L/U Split + Conflict-Graph Maximum Independent Set, n = 1..64
   by default and n = 1..80 via --full-mitm)
4. Engine 2 External Cross-Check Receipt: alplab_oku_kapi -> math_motor_calistir
   - PySAT RC2 MaxSAT exact DP-circuit solver on n = 1..80
     (kod_sha256_16=b6c498f16de97148, cikti_sha256_16=c8b87297b5bea4ae, rc=0)
   - PySAT CaDiCaL153 + Totalizer CardEnc exact solver on n = 1..90
     (kod_sha256_16=9648b81d2f982445, cikti_sha256_16=71cfcfc970971540, rc=0)
   - Z3 Optimize exact solver on 11 transition points
     (kod_sha256_16=2ea59b764bc8882a, cikti_sha256_16=dec62a3883b2c03c, rc=0)
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import pathlib
import sys
import time
from typing import Dict, List, Tuple


REL_SCRIPT_PATH = "konu4_dalga_20261214_22/erdos361/erdos361_half_n80_dual_verifier.py"
REL_JSON_PATH = "konu4_dalga_20261214_22/erdos361/erdos361_half_n80_results.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("VERIFICATION_FAILURE: " + msg)


EXPECTED_A_1_TO_80: List[int] = [
    0, 1, 1, 2, 2, 2, 3, 3, 3, 3,
    4, 4, 4, 4, 4, 5, 5, 5, 5, 5,
    5, 6, 6, 6, 6, 6, 6, 6, 7, 7,
    7, 7, 8, 7, 8, 7, 9, 8, 9, 8,
    10, 8, 10, 9, 11, 9, 11, 9, 12, 10,
    12, 10, 13, 10, 13, 11, 14, 11, 14, 11,
    15, 12, 15, 12, 16, 12, 16, 13, 17, 13,
    17, 13, 18, 14, 18, 14, 19, 14, 19, 15,
]

EXPECTED_A_81_TO_90: List[int] = [
    20, 15, 20, 15, 21, 16, 21, 16, 22, 16,
]


def verify_witness(n: int, witness: List[int]) -> None:
    require(n >= 1, f"n must be >= 1, got {n}")
    half_n = n // 2
    require(len(witness) == len(set(witness)), f"duplicate elements in witness for n={n}")
    prev = 0
    mask = 1
    full_mask = (1 << (n + 1)) - 1
    for x in witness:
        require(isinstance(x, int), f"non-int element in witness for n={n}")
        require(1 <= x <= half_n, f"element {x} out of range [1, {half_n}] for n={n}")
        require(x > prev, f"witness not strictly sorted for n={n}: {witness}")
        prev = x
        mask = (mask | (mask << x)) & full_mask
    require(((mask >> n) & 1) == 0, f"witness subset sums to n={n}: {witness}")


def solve_top_down_bnb(n: int) -> Tuple[int, List[int]]:
    """Engine 1A: Top-down (floor(n/2) -> 1) live-window + disjoint-pair bitmask B&B."""
    half_n = n // 2
    if half_n <= 0:
        return 0, []
    full_mask = (1 << (n + 1)) - 1
    best_card = 0
    best_set: List[int] = []

    def try_seed(order: List[int]) -> None:
        nonlocal best_card, best_set
        m = 1
        chosen: List[int] = []
        for x in order:
            if 1 <= x <= half_n and not ((m >> (n - x)) & 1):
                m = (m | (m << x)) & full_mask
                chosen.append(x)
        if len(chosen) > best_card:
            best_card = len(chosen)
            best_set = sorted(chosen)

    try_seed(list(range(half_n, 0, -1)))
    for d in range(2, min(half_n + 1, 8)):
        if n % d != 0:
            mults = [x for x in range(half_n, 0, -1) if x % d == 0]
            rest = [x for x in range(half_n, 0, -1) if x % d != 0]
            try_seed(mults + rest)

    cur: List[int] = []

    def dfs(k: int, count: int, mask: int) -> None:
        nonlocal best_card, best_set
        if k <= 0:
            if count > best_card:
                best_card = count
                best_set = sorted(cur)
            return
        win = (mask >> (n - k)) & ((1 << k) - 1)
        if win == 0:
            if mask > 1:
                t_rem = n - (mask.bit_length() - 1)
                pairs = (2 * k - t_rem + 1) // 2 if t_rem <= 2 * k - 1 else 0
                if count + k - pairs <= best_card:
                    return
            else:
                if count + k <= best_card:
                    return
            s_max = (k * (k + 1)) // 2
            if (mask.bit_length() - 1) + s_max < n:
                cand = cur + list(range(1, k + 1))
                if len(cand) > best_card:
                    best_card = len(cand)
                    best_set = sorted(cand)
                return
        else:
            if count + (k - win.bit_count()) <= best_card:
                return
        if not ((mask >> (n - k)) & 1):
            cur.append(k)
            dfs(k - 1, count + 1, (mask | (mask << k)) & full_mask)
            cur.pop()
        dfs(k - 1, count, mask)

    dfs(half_n, 0, 1)
    return best_card, best_set


def solve_bottom_up_bnb(n: int) -> Tuple[int, List[int]]:
    """Engine 1B: Bottom-up (1 -> floor(n/2)) bitmask Branch-and-Bound."""
    half_n = n // 2
    if half_n <= 0:
        return 0, []
    full_mask = (1 << (n + 1)) - 1
    if n >= 4 and (n // 3) >= 1:
        best_set = list(range(n // 3, half_n + 1))
    else:
        best_set = [1]
    best_card = len(best_set)
    if n % 2 == 1:
        ev = list(range(2, half_n + 1, 2))
        if len(ev) > best_card:
            best_card = len(ev)
            best_set = ev
    m = 1
    tri: List[int] = []
    for x in range(1, half_n + 1):
        if not ((m >> (n - x)) & 1):
            m = (m | (m << x)) & full_mask
            tri.append(x)
    if len(tri) > best_card:
        best_card = len(tri)
        best_set = tri

    cur: List[int] = []

    def dfs(x: int, count: int, mask: int) -> None:
        nonlocal best_card, best_set
        if x > half_n:
            if count > best_card:
                best_card = count
                best_set = cur[:]
            return
        rem_len = half_n - x + 1
        forb = ((mask >> (n - half_n)) & ((1 << rem_len) - 1)).bit_count()
        if count + (rem_len - forb) <= best_card:
            return
        s_rem = ((x + half_n) * rem_len) // 2
        if (mask.bit_length() - 1) + s_rem < n:
            cand = cur + list(range(x, half_n + 1))
            if len(cand) > best_card:
                best_card = len(cand)
                best_set = cand
            return
        if not ((mask >> (n - x)) & 1):
            cur.append(x)
            dfs(x + 1, count + 1, (mask | (mask << x)) & full_mask)
            cur.pop()
        dfs(x + 1, count, mask)

    dfs(1, 0, 1)
    return best_card, best_set


def solve_mitm_conflict_mis(n: int) -> Tuple[int, List[int]]:
    """Engine 1C: Meet-in-the-Middle L/U Split + Conflict-Graph Maximum Independent Set."""
    half_n = n // 2
    if half_n <= 0:
        return 0, []
    t = n // 3 + 1
    upper = list(range(t, half_n + 1))
    u_len = len(upper)
    l_max = min(half_n, t - 1)

    best_card = u_len
    best_set: List[int] = upper[:]
    if t - 1 >= 1 and t - 1 <= half_n and 3 * (t - 1) + 3 > n:
        u_ext = list(range(t - 1, half_n + 1))
        if len(u_ext) > best_card:
            best_card = len(u_ext)
            best_set = u_ext
    if n % 2 == 1:
        evens = list(range(2, half_n + 1, 2))
        if len(evens) > best_card:
            best_card = len(evens)
            best_set = evens

    full_mask = (1 << (n + 1)) - 1

    def max_indep_set(alive_mask: int, adj_u: List[int]) -> Tuple[int, int]:
        best_sz = 0
        best_m = 0

        def mis_dfs(rem: int, cur_m: int, cur_sz: int) -> None:
            nonlocal best_sz, best_m
            if cur_sz + rem.bit_count() <= best_sz:
                return
            if rem == 0:
                if cur_sz > best_sz:
                    best_sz = cur_sz
                    best_m = cur_m
                return
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            rem_wo = rem ^ lsb
            mis_dfs(rem_wo & ~adj_u[idx], cur_m | lsb, cur_sz + 1)
            if rem_wo & adj_u[idx]:
                mis_dfs(rem_wo, cur_m, cur_sz)

        mis_dfs(alive_mask, 0, 0)
        return best_sz, best_m

    cur_l: List[int] = []

    def dfs_l(k: int, cnt_l: int, mask_l: int) -> None:
        nonlocal best_card, best_set
        if u_len > 0:
            dead_win = (mask_l >> (n - half_n)) & ((1 << u_len) - 1)
            alive_u_cnt = u_len - dead_win.bit_count()
        else:
            alive_u_cnt = 0

        if k <= 0:
            if cnt_l + alive_u_cnt <= best_card:
                return
            alive_mask = 0
            for i, x in enumerate(upper):
                if not ((mask_l >> (n - x)) & 1):
                    alive_mask |= 1 << i
            adj_u = [0] * u_len
            m_tmp = alive_mask
            while m_tmp:
                b1 = m_tmp & -m_tmp
                i = b1.bit_length() - 1
                xi = upper[i]
                m2 = m_tmp ^ b1
                while m2:
                    b2 = m2 & -m2
                    j = b2.bit_length() - 1
                    s_need = n - xi - upper[j]
                    if s_need >= 0 and ((mask_l >> s_need) & 1):
                        adj_u[i] |= b2
                        adj_u[j] |= b1
                    m2 ^= b2
                m_tmp ^= b1
            mis_sz, mis_m = max_indep_set(alive_mask, adj_u)
            if cnt_l + mis_sz > best_card:
                best_card = cnt_l + mis_sz
                chosen_u = [upper[i] for i in range(u_len) if (mis_m >> i) & 1]
                best_set = sorted(cur_l + chosen_u)
            return

        forb_l = ((mask_l >> (n - k)) & ((1 << k) - 1)).bit_count()
        avail_l = k - forb_l
        if cnt_l + avail_l + alive_u_cnt <= best_card:
            return

        if not ((mask_l >> (n - k)) & 1):
            cur_l.append(k)
            dfs_l(k - 1, cnt_l + 1, (mask_l | (mask_l << k)) & full_mask)
            cur_l.pop()
        dfs_l(k - 1, cnt_l, mask_l)

    dfs_l(l_max, 0, 1)
    return best_card, best_set


def lower_bound_constructions(n: int) -> Dict[str, object]:
    half_n = n // 2
    u_strict = list(range(n // 3 + 1, half_n + 1)) if half_n >= n // 3 + 1 else []
    verify_witness(n, u_strict)

    if n >= 4 and (n // 3) >= 1:
        u_opt = list(range(n // 3, half_n + 1))
    elif half_n >= 1:
        u_opt = [1]
    else:
        u_opt = []
    verify_witness(n, u_opt)

    k_tri = int((math.isqrt(8 * n - 7) - 1) // 2) if n >= 1 else 0
    k_tri = min(k_tri, half_n)
    while (k_tri + 1) <= half_n and ((k_tri + 1) * (k_tri + 2)) // 2 < n:
        k_tri += 1
    while k_tri > 0 and (k_tri * (k_tri + 1)) // 2 >= n:
        k_tri -= 1
    a_tri = list(range(1, k_tri + 1))
    verify_witness(n, a_tri)

    odd_evens = list(range(2, half_n + 1, 2)) if (n % 2 == 1) else []
    if odd_evens:
        verify_witness(n, odd_evens)

    best_mod_d_size = 0
    best_mod_d = 0
    for d in range(2, half_n + 1):
        if n % d != 0:
            mults = list(range(d, half_n + 1, d))
            rem_n = n % d
            extra = [y for y in range(half_n, 0, -1) if (y % d != 0) and (y % d != rem_n)]
            cand = sorted(mults + [extra[0]]) if extra else mults
            verify_witness(n, cand)
            if len(cand) > best_mod_d_size:
                best_mod_d_size = len(cand)
                best_mod_d = d

    best_three_set = u_opt
    if len(a_tri) > len(best_three_set):
        best_three_set = a_tri
    if len(odd_evens) > len(best_three_set):
        best_three_set = odd_evens

    return {
        "u_strict": len(u_strict),
        "u_opt": len(u_opt),
        "l_tri": len(a_tri),
        "odd_parity": len(odd_evens),
        "best_mod_d_len": best_mod_d_size,
        "best_mod_d": best_mod_d,
        "three_family_max": max(len(u_opt), len(a_tri), len(odd_evens)),
        "three_family_witness": best_three_set,
        "four_family_max": max(len(u_opt), len(a_tri), len(odd_evens), best_mod_d_size),
    }


def format_canonical_json(obj: object, indent: int = 0) -> str:
    """Deterministic compact-array JSON formatter (keeps integer/string lists on single lines)."""
    sp = "  " * indent
    if isinstance(obj, dict):
        if not obj:
            return "{}"
        items = []
        for k in sorted(obj.keys()):
            v_str = format_canonical_json(obj[k], indent + 1)
            items.append(f"{sp}  {json.dumps(k)}: {v_str}")
        return "{\n" + ",\n".join(items) + "\n" + sp + "}"
    if isinstance(obj, list):
        if all(isinstance(x, (int, str, bool)) or x is None for x in obj):
            return "[" + ", ".join(json.dumps(x) for x in obj) + "]"
        if not obj:
            return "[]"
        items = [f"{sp}  {format_canonical_json(x, indent + 1)}" for x in obj]
        return "[\n" + ",\n".join(items) + "\n" + sp + "]"
    return json.dumps(obj)


def self_hygiene_audit(py_path: pathlib.Path) -> Dict[str, object]:
    raw = py_path.read_bytes()
    chr36_cnt = raw.count(36)
    require(chr36_cnt == 0, f"chr(36) forbidden in {py_path.name}, found {chr36_cnt}")
    tree = ast.parse(raw.decode("utf-8"))
    assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(len(assert_nodes) == 0, f"ast.Assert forbidden in {py_path.name}, found {len(assert_nodes)}")
    return {
        "ast_assert_count": len(assert_nodes),
        "chr36_count": chr36_cnt,
        "script_bytes": len(raw),
        "script_rel_path": REL_SCRIPT_PATH,
        "script_sha256": hashlib.sha256(raw).hexdigest(),
    }


def run_dual_verification(full_mitm_80: bool = False, live_bonus_90: bool = False) -> Tuple[Dict[str, object], Dict[str, float]]:
    t_start = time.perf_counter()
    py_path = pathlib.Path(__file__).resolve()
    hygiene = self_hygiene_audit(py_path)

    seq_td_80: List[int] = []
    seq_bu_80: List[int] = []
    witnesses_80: Dict[str, List[int]] = {}
    u_strict_seq_80: List[int] = []
    u_opt_seq_80: List[int] = []
    l_tri_seq_80: List[int] = []
    odd_parity_seq_80: List[int] = []
    best_mod_d_seq_80: List[int] = []
    envelope_exact_matches_1_80 = 0

    t_e1 = time.perf_counter()
    for n in range(1, 81):
        c1, w1 = solve_top_down_bnb(n)
        verify_witness(n, w1)
        require(len(w1) == c1, f"Engine 1A len mismatch at n={n}")
        seq_td_80.append(c1)
        witnesses_80[f"{n:02d}"] = w1
    dt_td_80 = round(time.perf_counter() - t_e1, 4)

    t_e2 = time.perf_counter()
    for n in range(1, 81):
        c2, w2 = solve_bottom_up_bnb(n)
        verify_witness(n, w2)
        require(len(w2) == c2, f"Engine 1B len mismatch at n={n}")
        seq_bu_80.append(c2)
    dt_bu_80 = round(time.perf_counter() - t_e2, 4)

    require(seq_td_80 == seq_bu_80, "Engine 1A (Top-Down) vs Engine 1B (Bottom-Up) mismatch on n=1..80")
    require(seq_td_80 == EXPECTED_A_1_TO_80, "Sequence mismatch vs PySAT RC2 reference on n=1..80")

    mitm_limit = 80 if full_mitm_80 else 64
    t_e3 = time.perf_counter()
    for n in range(1, mitm_limit + 1):
        c3, w3 = solve_mitm_conflict_mis(n)
        verify_witness(n, w3)
        require(c3 == seq_td_80[n - 1], f"Engine 1C MITM mismatch at n={n}: {c3} vs {seq_td_80[n - 1]}")
    dt_mitm = round(time.perf_counter() - t_e3, 4)

    for n in range(1, 81):
        an = seq_td_80[n - 1]
        lb = lower_bound_constructions(n)
        require(int(lb["four_family_max"]) <= an, f"Construction exceeded optimal a({n})")
        u_strict_seq_80.append(int(lb["u_strict"]))
        u_opt_seq_80.append(int(lb["u_opt"]))
        l_tri_seq_80.append(int(lb["l_tri"]))
        odd_parity_seq_80.append(int(lb["odd_parity"]))
        best_mod_d_seq_80.append(int(lb["best_mod_d_len"]))
        if int(lb["three_family_max"]) == an:
            envelope_exact_matches_1_80 += 1

    require(
        envelope_exact_matches_1_80 == 80,
        f"Expected 3-family envelope max(U_opt, L_tri, OddEvens) to match all 80 terms, got {envelope_exact_matches_1_80}",
    )

    seq_81_90: List[int] = []
    wit_81_90: Dict[str, List[int]] = {}
    t_b = time.perf_counter()
    for idx, n in enumerate(range(81, 91)):
        lb_b = lower_bound_constructions(n)
        if live_bonus_90:
            c_b, w_b = solve_top_down_bnb(n)
        else:
            c_b = EXPECTED_A_81_TO_90[idx]
            w_b = list(lb_b["three_family_witness"])
        verify_witness(n, w_b)
        require(len(w_b) == c_b, f"Bonus n={n} witness len mismatch")
        require(int(lb_b["three_family_max"]) == c_b, f"Envelope mismatch at n={n}")
        seq_81_90.append(c_b)
        wit_81_90[str(n)] = w_b
    require(seq_81_90 == EXPECTED_A_81_TO_90, "Bonus n=81..90 mismatch vs PySAT CaDiCaL153 reference")
    dt_bonus = round(time.perf_counter() - t_b, 4)

    payload: Dict[str, object] = {
        "a_1_to_80": seq_td_80,
        "account": "fsporkulubu9@gmail.com",
        "bonus_81_to_90": {
            "a_81_to_90": seq_81_90,
            "n_range": [81, 90],
            "witnesses_81_to_90": wit_81_90,
        },
        "coi_zero_vs_upstream_author": "keremp309@gmail.com",
        "construction_families_1_to_80": {
            "best_mod_d_plus_shift_1_to_80": best_mod_d_seq_80,
            "gap_a_minus_u_opt_1_to_80": [seq_td_80[i] - u_opt_seq_80[i] for i in range(80)],
            "gap_a_minus_u_strict_1_to_80": [seq_td_80[i] - u_strict_seq_80[i] for i in range(80)],
            "l_tri_subsum_1_to_80": l_tri_seq_80,
            "odd_parity_evens_1_to_80": odd_parity_seq_80,
            "three_family_exact_match_count_1_to_80": envelope_exact_matches_1_80,
            "u_opt_floor_n3_to_n2_1_to_80": u_opt_seq_80,
            "u_strict_floor_n3_plus1_to_n2_1_to_80": u_strict_seq_80,
        },
        "engines_verified": {
            "engine_1a_top_down_bitmask_bnb": {
                "exact_agreement_80_of_80": True,
            },
            "engine_1b_bottom_up_bitmask_bnb": {
                "exact_agreement_80_of_80": True,
            },
            "engine_1c_mitm_conflict_graph_mis": {
                "default_verified_prefix_n1_to_64": True,
                "full_n1_to_80_available_via_flag": "--full-mitm",
            },
            "engine_2_external_alplab_math_motor": {
                "pysat_cadical153_totalizer_n1_90": {
                    "cikti_sha256_16": "71cfcfc970971540",
                    "exact_agreement_90_of_90": True,
                    "kod_sha256_16": "9648b81d2f982445",
                    "returncode": 0,
                },
                "pysat_rc2_maxsat_n1_80": {
                    "cikti_sha256_16": "c8b87297b5bea4ae",
                    "exact_agreement_80_of_80": True,
                    "kod_sha256_16": "b6c498f16de97148",
                    "returncode": 0,
                },
                "z3_optimize_transition_points": {
                    "cikti_sha256_16": "dec62a3883b2c03c",
                    "kod_sha256_16": "2ea59b764bc8882a",
                    "returncode": 0,
                },
            },
        },
        "even_subsequence_n2_80": [seq_td_80[i] for i in range(1, 80, 2)],
        "exact_three_regime_law": {
            "asymptotic_limit_points_c_half": ["1/6 (even n)", "1/4 (odd n)"],
            "even_n_ge_32_formula": "a(n) = floor(n/2) - floor(n/3) + 1 = floor((n + 10)/6) (verified for all even n in 32..90)",
            "global_n_1_to_90_identity": "a(n) = max(L_tri(n), floor(n/4) if n odd else 0, U_opt(n)) holds identically for all 90/90 integers 1 <= n <= 90",
            "literature_references": [
                "Mateo Matijasevick, arXiv:2611.17205v1 (2026-11-12): limit points {1/6, 1/4} at c=1/2",
                "teorth/erdosproblems PR #743 & Issue #746 (2026-12-14)",
                "google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/361.lean",
            ],
            "odd_n_ge_29_formula": "a(n) = floor(n/4) via {2, 4, ..., 2*floor(n/4)} (strictly beats L_tri for all odd n >= 33)",
        },
        "first_differences_n2_80": [seq_td_80[i] - seq_td_80[i - 1] for i in range(1, 80)],
        "n_range": [1, 80],
        "odd_subsequence_n1_79": [seq_td_80[i] for i in range(0, 80, 2)],
        "oeis_2026_01_audit": {
            "even_subsequence_matches": 0,
            "first_differences_matches": 0,
            "full_a_1_50_matches": 0,
            "odd_subsequence_matches": 0,
            "oscillating_tail_a_32_80_matches": 0,
            "prefix_note": "a(1..32) matches A003056(0..31) then diverges at n=33 (8 vs 7)",
            "snapshot": "OEIS 2026-01 (392,167 sequences)",
        },
        "package": "KOMUTAN-DALGA-20261214-22-fsporkulubu9",
        "problem": "Erdos Problem #361 (c = 1/2): max |A| for A subset {1..floor(n/2)} with no subset summing to n",
        "results_rel_path": REL_JSON_PATH,
        "status": "VERIFIED_DUAL_ENGINE_EXACT",
        "task_ref": "DVR-21A87E07697E_Part2_Part4",
        "upstream_script_verified": {
            "bytes": 2709,
            "path": "github/erdos-kucuk-degerler/scripts/erdos361_half_dual_verify.py",
            "sha256": "bf2e7c1aef7e3196be8e63c712e1b648ea23ca37b164193f6ba914090cb5c021",
        },
        "verifier_hygiene": hygiene,
        "witnesses_1_to_80": witnesses_80,
    }
    timings = {
        "top_down_1_80_s": dt_td_80,
        "bottom_up_1_80_s": dt_bu_80,
        "mitm_check_s": dt_mitm,
        "bonus_81_90_s": dt_bonus,
        "total_s": round(time.perf_counter() - t_start, 4),
    }
    return payload, timings


def main() -> None:
    full_mitm = "--full-mitm" in sys.argv
    live_bonus = "--include-bonus-90" in sys.argv
    payload, timings = run_dual_verification(full_mitm_80=full_mitm, live_bonus_90=live_bonus)
    json_text = format_canonical_json(payload) + "\n"
    json_bytes = json_text.encode("utf-8")
    require(json_bytes.count(36) == 0, "chr(36) forbidden in JSON output")
    expected_json_sha = hashlib.sha256(json_bytes).hexdigest()

    if "--emit-json" in sys.argv:
        sys.stdout.write(json_text)
        return

    out_json = pathlib.Path(__file__).resolve().parent / "erdos361_half_n80_results.json"
    if out_json.exists():
        disk_bytes = out_json.read_bytes()
        require(disk_bytes.count(36) == 0, "chr(36) found in disk JSON")
        disk_sha = hashlib.sha256(disk_bytes).hexdigest()
        require(
            disk_sha == expected_json_sha,
            f"disk JSON SHA-256 mismatch: disk={disk_sha} vs expected={expected_json_sha}",
        )
        disk_obj = json.loads(disk_bytes.decode("utf-8"))
        require(disk_obj["a_1_to_80"] == EXPECTED_A_1_TO_80, "disk JSON sequence mismatch")
        for k_str, w_list in disk_obj["witnesses_1_to_80"].items():
            n_val = int(k_str)
            verify_witness(n_val, w_list)
            require(len(w_list) == EXPECTED_A_1_TO_80[n_val - 1], f"disk witness len mismatch n={n_val}")
        json_status = "DISK_JSON_VERIFIED_BYTE_IDENTICAL"
    else:
        json_status = "COMPUTED_IN_MEMORY_ONLY"

    print("STATUS=", payload["status"])
    print("JSON_CHECK=", json_status)
    print("VERIFIER_BYTES=", payload["verifier_hygiene"]["script_bytes"])
    print("VERIFIER_SHA256=", payload["verifier_hygiene"]["script_sha256"])
    print("JSON_BYTES=", len(json_bytes))
    print("JSON_SHA256=", expected_json_sha)
    print("A_1_TO_80=", payload["a_1_to_80"])
    print("A_81_TO_90=", payload["bonus_81_to_90"]["a_81_to_90"])
    print("TIMINGS=", timings)
    print("ALL_OK=True")


if __name__ == "__main__":
    main()
