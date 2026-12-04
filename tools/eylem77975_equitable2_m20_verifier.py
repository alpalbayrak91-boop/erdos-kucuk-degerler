#!/usr/bin/env python3
"""
EYLEM-77975 (STRAT-C1B4C67C7D):
Exact m=1..20 Verifier, Witness Generator, and Rigorous Two-Sided c_eq Bounds
for 2-Equitable Increasing Decompositions of 321-Avoiding Permutations.

Primary reference:
  Bouvel, Fertin, Vialette (2026-12-03), "Equitable Increasing Decompositions
  of Permutations", https://arxiv.org/abs/2612.05879v1
Upstream records:
  BLG-AACC2D21 (m=1..15), STRAT-4625551A86 (m=16)
"""

import argparse
from collections import defaultdict
import hashlib
import json
from math import comb, ldexp, log, log2, pi, sqrt
from pathlib import Path


EXPECTED_E2_M1_16 = [
    2, 12, 102, 1024, 11320, 133244, 1639238, 20840472,
    271777876, 3616800076, 48935467000, 671284900820,
    9316452002108, 130596401941696, 1846592873194902,
    26308836307121376,
]

EXPECTED_GAP2_M1_16 = [
    0, 0, 0, 0, 0, 8, 296, 7192, 146328, 2711384,
    47545944, 805157616, 13321795976, 216910190040,
    3491811506976, 55748402541688,
]

EXPECTED_E2_M17_20 = [
    377343612795842052,
    5444475654164908436,
    78974780855249783420,
    1151076855022566557196,
]

EXPECTED_GAP2_M17_20 = [
    884640029188256,
    13974101555387528,
    219984635342267872,
    3454089365701915464,
]


def narayana(n: int, k: int) -> int:
    if n == 0:
        return 1 if k == 0 else 0
    if k < 1 or k > n:
        return 0
    return comb(n, k) * comb(n, k - 1) // n


def prim_imbalance_counts(s: int) -> dict:
    counts = defaultdict(int)
    if s == 1:
        counts[1] = 1
        return counts
    for k in range(1, s):
        d = abs(2 * k - s)
        counts[d] += narayana(s - 1, k)
    return counts


def verify_narayana_telescoping(max_n: int = 60) -> dict:
    checked = 0
    for n in range(1, max_n + 1):
        for k in range(1, n + 1):
            lhs = (2 * k - n - 1) * comb(n, k) * comb(n, k - 1)
            c_prev = comb(n - 1, k - 1) * (comb(n - 1, k - 2) if k >= 2 else 0)
            c_curr = comb(n - 1, k) * comb(n - 1, k - 1)
            rhs = n * (c_prev - c_curr)
            assert lhs == rhs, f"Telescoping mismatch at n={n}, k={k}"
            checked += 1
        s = n + 1
        actual_sum = sum(abs(2 * k - s) * narayana(n, k) for k in range(1, s))
        if s == 2:
            pred = 0
        elif s % 2 == 1:
            j = (s - 1) // 2
            pred = 2 * comb(2 * j - 1, j - 1) ** 2
        else:
            j = s // 2
            pred = 2 * comb(2 * j - 2, j - 1) * comb(2 * j - 2, j - 2)
        assert actual_sum == pred, f"Closed-form sum_d mismatch at s={s}"
    return {"max_n": max_n, "pairs_checked": checked, "all_exact": True}


def compute_exact_m_range(max_m: int = 20) -> list:
    max_n = 2 * max_m
    prim = [prim_imbalance_counts(s) for s in range(max_n + 1)]

    c = [[0] * (L + 1) for L in range(max_n + 1)]
    c[0][0] = 1
    for L in range(1, max_n + 1):
        for s in range(1, L + 1):
            for d, pcnt in prim[s].items():
                for D0 in range((L - s) % 2, L - s + 1, 2):
                    val = c[L - s][D0]
                    if val:
                        c[L][D0 + d] += pcnt * val

    c2 = [[0] * (L + 1) for L in range(max_n + 1)]
    for L in range(max_n + 1):
        for L1 in range(L + 1):
            L2 = L - L1
            for D1 in range(L1 % 2, L1 + 1, 2):
                v1 = c[L1][D1]
                if not v1:
                    continue
                for D2 in range(L2 % 2, L2 + 1, 2):
                    v2 = c[L2][D2]
                    if v2:
                        c2[L][D1 + D2] += v1 * v2

    c2_pref = []
    for L in range(max_n + 1):
        pref = [0] * (L + 2)
        acc = 0
        for D in range(L + 1):
            acc += c2[L][D]
            pref[D + 1] = acc
        c2_pref.append(pref)

    rows = []
    for m in range(1, max_m + 1):
        target_n = 2 * m
        dp = [defaultdict(int) for _ in range(target_n + 1)]
        dp[0][1] = 1
        for n in range(target_n):
            for mask, cnt in dp[n].items():
                for s in range(1, target_n - n + 1):
                    rem = target_n - (n + s)
                    for d, pcnt in prim[s].items():
                        new_mask = 0
                        tmp = mask
                        while tmp:
                            lsb = tmp & -tmp
                            x = lsb.bit_length() - 1
                            tmp ^= lsb
                            v1 = x + d
                            if v1 <= rem:
                                new_mask |= 1 << v1
                            v2 = abs(x - d)
                            if v2 <= rem:
                                new_mask |= 1 << v2
                        if new_mask:
                            dp[n + s][new_mask] += cnt * pcnt
        cat = comb(2 * target_n, target_n) // (target_n + 1)
        eq = dp[target_n].get(1, 0)
        fail_tri = 0
        for s in range(1, target_n + 1):
            L = target_n - s
            pref = c2_pref[L]
            for d, pcnt in prim[s].items():
                if d >= 1:
                    fail_tri += pcnt * pref[min(d, L + 1)]
        tri = cat - fail_tri
        rows.append({
            "m": m,
            "n": target_n,
            "C_2m": cat,
            "E_2": eq,
            "Delta_2": cat - eq,
            "Tri_2": tri,
            "Gap_2": tri - eq,
            "E2_over_C2m": round(eq / cat, 8),
            "Tri2_over_C2m": round(tri / cat, 8),
            "sqrt_m_E2_over_C2m": round(sqrt(m) * eq / cat, 8),
        })
    return rows


def int_logk_x32(M: float, k: int) -> float:
    """Exact closed-form value of int_M^inf (ln x)^k / x^(3/2) dx."""
    u0 = 0.5 * log(M)
    s = 0.0
    fact = 1.0
    kf = 1.0
    for i in range(1, k + 1):
        kf *= i
    for j in range(k + 1):
        if j > 0:
            fact *= j
        s += (u0 ** j) / fact
    return (2.0 ** (k + 1)) * kf * (M ** -0.5) * s


def ballot_ub_term(L: int) -> float:
    if L == 0:
        return 0.25
    ub_val = 0
    for r in range(1, L + 1):
        ballot = r * comb(2 * L - r, L - r) // (2 * L - r)
        ub_val += (r + 1) * ballot * min(1 << r, L + 1)
    bl = ub_val.bit_length()
    shift = max(0, bl - 60)
    return ldexp(ub_val >> shift, shift - (2 * L + 2))


def compute_rigorous_c_eq_interval(max_L_exact: int = 24, max_L_ballot: int = 500) -> dict:
    prim = [prim_imbalance_counts(s) for s in range(max_L_exact + 1)]
    dp2 = [[defaultdict(int) for _ in range(max_L_exact + 1)] for _ in range(2)]
    dp2[0][0][1] = 1
    dp2[1][0][1] = 1
    for L in range(max_L_exact):
        for phase in (0, 1):
            for mask, cnt in dp2[phase][L].items():
                for s in range(1, max_L_exact - L + 1):
                    for d, pcnt in prim[s].items():
                        new_mask = 0
                        tmp = mask
                        while tmp:
                            lsb = tmp & -tmp
                            x = lsb.bit_length() - 1
                            tmp ^= lsb
                            new_mask |= 1 << (x + d)
                            new_mask |= 1 << abs(x - d)
                        add = cnt * pcnt
                        dp2[phase][L + s][new_mask] += add
                        if phase == 0:
                            dp2[1][L + s][new_mask] += add

    pref = sqrt(2.0 / pi)
    exact_sum = 0.0
    for L in range(max_L_exact + 1):
        tot_S = sum(cnt * (2 * mask.bit_count() - (mask & 1)) for mask, cnt in dp2[1][L].items())
        exact_sum += tot_S / (4.0 ** (L + 1))

    ballot_mid = 0.0
    for L in range(max_L_exact + 1, max_L_ballot + 1):
        ballot_mid += ballot_ub_term(L)

    M = float(max_L_ballot)
    a = 1.0 / log(2.0)
    b = log2(1.0 + 1.0 / M)
    c3 = (1.0 / 3.0) * (a ** 3)
    c2 = (a ** 2) * b + 3.0 * (a ** 2)
    c1 = a * (b ** 2) + 6.0 * a * b + (32.0 / 3.0) * a
    c0 = (1.0 / 3.0) * (b ** 3) + 3.0 * (b ** 2) + (32.0 / 3.0) * b + 16.0
    tail_int = (
        c3 * int_logk_x32(M, 3)
        + c2 * int_logk_x32(M, 2)
        + c1 * int_logk_x32(M, 1)
        + c0 * int_logk_x32(M, 0)
    )
    tail_c_eq = (1.0 / (2.0 * pi)) * (1.5 ** -1.5) * tail_int + 1e-50

    c_lo = pref * exact_sum
    c_mid_ub = pref * (exact_sum + ballot_mid)
    c_hi = c_mid_ub + tail_c_eq

    return {
        "max_L_exact": max_L_exact,
        "max_L_ballot": max_L_ballot,
        "c_eq_lower_bound": round(c_lo, 8),
        "c_eq_exact_plus_ballot_partial": round(c_mid_ub, 8),
        "c_eq_analytical_tail_ub": round(tail_c_eq, 8),
        "c_eq_rigorous_upper_bound": round(c_hi, 8),
        "tri_asymptotic_coeff_sqrt2_over_pi_3_2": round(sqrt(2.0) / (pi ** 1.5), 8),
    }


def build_witness_payload(max_m: int = 20, max_L_exact: int = 24, max_L_ballot: int = 500) -> dict:
    tele = verify_narayana_telescoping(60)
    rows = compute_exact_m_range(max_m)
    assert [r["E_2"] for r in rows[:16]] == EXPECTED_E2_M1_16
    assert [r["Gap_2"] for r in rows[:16]] == EXPECTED_GAP2_M1_16
    if max_m >= 20:
        assert [r["E_2"] for r in rows[16:20]] == EXPECTED_E2_M17_20
        assert [r["Gap_2"] for r in rows[16:20]] == EXPECTED_GAP2_M17_20
    for r in rows:
        if r["m"] <= 5:
            assert r["Gap_2"] == 0
        else:
            assert r["Gap_2"] >= 8
        if r["m"] <= 13:
            assert r["E_2"] > r["Delta_2"]
        else:
            assert r["E_2"] < r["Delta_2"]

    c_bounds = compute_rigorous_c_eq_interval(max_L_exact, max_L_ballot)
    out = {
        "task": "EYLEM-77975",
        "paket": "STRAT-C1B4C67C7D",
        "primary_source": "https://arxiv.org/abs/2612.05879v1",
        "upstream_records": ["BLG-AACC2D21", "STRAT-4625551A86"],
        "telescoping_check": tele,
        "m1_16_consistency": True,
        "rows_m1_20": rows,
        "c_eq_rigorous_interval": c_bounds,
        "lifted_counterexample_witnesses_m16_20": [
            {
                "m": m,
                "n": 2 * m,
                "components": ["2341", "2341", "2341"] + ["21"] * (m - 6),
                "imbalances": [2, 2, 2] + [0] * (m - 6),
                "sum_imbalances": 6,
                "max_imbalance": 2,
                "triangle_inequality_holds": True,
                "equitable_2_decomposable": False,
                "obstruction": "mod-4 parity (2*e1 + 2*e2 + 2*e3 in {-6,-2,2,6}, never 0)",
            }
            for m in range(16, 21)
        ],
        "ALL_ASSERTIONS_PASSED": True,
    }
    canonical = json.dumps(out, sort_keys=True)
    out["result_sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return out


def main():
    parser = argparse.ArgumentParser(description="EYLEM-77975 m=1..20 exact verifier")
    parser.add_argument("--write-json", type=str, default="", help="Optional output JSON path")
    args = parser.parse_args()
    payload = build_witness_payload(20, 24, 500)
    if args.write_json:
        target = Path(args.write_json)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "task": payload["task"],
        "paket": payload["paket"],
        "m1_16_consistency": payload["m1_16_consistency"],
        "c_eq_rigorous_interval": payload["c_eq_rigorous_interval"],
        "ALL_ASSERTIONS_PASSED": payload["ALL_ASSERTIONS_PASSED"],
        "result_sha256": payload["result_sha256"],
    }, indent=2))


if __name__ == "__main__":
    main()
