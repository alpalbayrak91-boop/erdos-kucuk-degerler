#!/usr/bin/env python3
"""
Erdos Problem 272 - K3 IB-1 Dal B (H_2 = kK_2, k >= 2) Multi-Divisor AP Closure
Forensic Reproduction, Single-M Counterexample, Cut-Point Collapse & Z-Starred Bridge Verifier

Package: FLEX-OM-DERIN-0A12364F
Target Episode: V15-TUR-20261213015348-D28318 (alplab_om_denetim_notlari.id = 3688)
Governance: zero ast.Assert (python3 -O safe), zero ASCII-36, zero hardcoded host paths.
"""

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import unittest


EXPECTED_TUR13_REPORT_SHA256 = (
    "4b916c3f7808f45107ccd11ccca64ce689f0e7f9a17a9c276900d5ff2e025a46"
)
EXPECTED_MOD16_LEAN_SHA256 = (
    "865adc4f283305e196458230c16c88bef2ffca857100488143dabe6f7b75798e"
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError("VERIFICATION_FAILED: " + msg)


def is_ap_sorted(seq) -> bool:
    n = len(seq)
    if n == 0:
        return False
    if n <= 2:
        return True
    d = seq[1] - seq[0]
    if d <= 0:
        return False
    for idx in range(1, n - 1):
        if seq[idx + 1] - seq[idx] != d:
            return False
    return True


def is_hpp_legal_family(family) -> bool:
    members = [tuple(sorted(s)) for s in family]
    for s in members:
        if len(s) < 3:
            return False
    for i in range(len(members)):
        si = set(members[i])
        for j in range(i + 1, len(members)):
            inter = sorted(si & set(members[j]))
            if not is_ap_sorted(inter):
                return False
    return True


def reproduce_tur13_report():
    checked_3k2 = 0
    violations_3k2 = 0
    for d in (1, 2, 3):
        pts = [i * d for i in range(9)]
        for i1 in range(len(pts)):
            for j1 in range(i1 + 1, len(pts)):
                for i2 in range(j1 + 1, len(pts)):
                    for j2 in range(i2 + 1, len(pts)):
                        for i3 in range(j2 + 1, len(pts)):
                            for j3 in range(i3 + 1, len(pts)):
                                u2, v2 = pts[i2], pts[j2]
                                hi1 = u2 - d
                                lo3 = v2 + d
                                checked_3k2 += 1
                                if hi1 >= lo3:
                                    violations_3k2 += 1
    require(violations_3k2 == 0, f"K3-AB1 violations: {violations_3k2}")

    single_checked = 0
    wall_checked = 0
    for left_cnt in range(12):
        for mid_cnt in range(6):
            for right_cnt in range(12):
                lhs = (left_cnt + 1) * (right_cnt + 1) - (1 if mid_cnt == 0 else 0)
                rhs = left_cnt * right_cnt + (left_cnt + mid_cnt + right_cnt)
                require(lhs <= rhs, "K3-AB2(a) linear split failed")
                require(
                    4 * (left_cnt * right_cnt) <= (left_cnt + mid_cnt + right_cnt) ** 2,
                    "K3-AB2(a) quadratic bound failed",
                )
                single_checked += 1
    for left_cnt in range(10):
        for ca in range(4):
            for gap in range(10):
                for cb in range(4):
                    for right_cnt in range(10):
                        nd = left_cnt + ca + gap + cb + right_cnt
                        require(
                            4 * (left_cnt * gap + gap * right_cnt) <= (left_cnt + gap + right_cnt) ** 2 <= nd ** 2,
                            "K3-AB2(b) quadratic bound failed",
                        )
                        require(
                            (left_cnt + ca + gap) + (gap + cb + right_cnt) <= 2 * nd,
                            "K3-AB2(b) linear bound failed",
                        )
                        wall_checked += 1

    max_m = 500
    worst_margin = None
    for m_val in range(0, max_m + 1):
        quad4 = sum(max(0, m_val // d - 1) ** 2 for d in range(1, m_val + 1))
        lin = sum(
            max(max(0, m_val // d - 1), 2 * max(0, m_val // d - 3))
            for d in range(3, m_val + 1)
        )
        lhs = quad4 + 4 * lin
        rhs = 2 * m_val * (m_val - 1) if m_val >= 1 else 0
        require(lhs <= rhs, f"K3-AB4 failed at M={m_val}")
        margin = rhs - lhs
        if m_val >= 1 and (worst_margin is None or margin < worst_margin[1]):
            worst_margin = (m_val, margin)

    h_3_29 = sum(Fraction(1, d) for d in range(3, 30))
    require(h_3_29 <= Fraction(5, 2), "H_3_29 > 5/2")
    quad_plus_tail = Fraction(61, 144) + Fraction(1, 30)
    require(quad_plus_tail == Fraction(329, 720), "quad_plus_tail mismatch")
    slack = Fraction(1, 2) - quad_plus_tail
    require(slack == Fraction(31, 720), "slack mismatch")
    analytic_threshold = 128
    require(slack * analytic_threshold >= Fraction(11, 2), "threshold 128 failed")
    require(slack * 127 < Fraction(11, 2), "threshold 127 should be below 11/2")

    def eval_maximal_walled_kk2(name, edges, steps_per_edge, lo_global, hi_global):
        w_set = set()
        for u, v in edges:
            require(u < v and u not in w_set and v not in w_set, "non-disjoint edges")
            w_set.add(u)
            w_set.add(v)
        step_edges = {}
        for idx, ds in enumerate(steps_per_edge):
            for d in ds:
                step_edges.setdefault(d, []).append(idx)
        for d, idxs in step_edges.items():
            require(len(idxs) <= 2, f"step {d} multiplicity > 2")
        u_zz = set()
        u_wz = set()
        f_total = 0
        for idx, (u, v) in enumerate(edges):
            for d in steps_per_edge[idx]:
                require((v - u) % d == 0, "step does not divide edge span")
                for x_val in range(u + d, v, d):
                    require(x_val not in w_set, "interior W collision")
                left_cnt = 0
                cur = u - d
                while cur >= lo_global and cur not in w_set:
                    left_cnt += 1
                    cur -= d
                right_cnt = 0
                cur = v + d
                while cur <= hi_global and cur not in w_set:
                    right_cnt += 1
                    cur += d
                lo = u - left_cnt * d
                hi = v + right_cnt * d
                pts = list(range(lo, hi + 1, d))
                z_pts = [x_val for x_val in pts if x_val not in w_set]
                mid_cnt = sum(1 for x_val in z_pts if u < x_val < v)
                f_total += (left_cnt + 1) * (right_cnt + 1) - (1 if mid_cnt == 0 else 0)
                for z_val in z_pts:
                    u_wz.add((u, z_val))
                    u_wz.add((v, z_val))
                for a_i in range(len(z_pts)):
                    for b_i in range(a_i + 1, len(z_pts)):
                        a_val, b_val = z_pts[a_i], z_pts[b_i]
                        u_zz.add((a_val, b_val) if a_val < b_val else (b_val, a_val))
        require(f_total <= len(u_zz) + len(u_wz), f"{name} budget exceeded")
        return {
            "name": name,
            "k": len(edges),
            "F": f_total,
            "U_ZZ": len(u_zz),
            "U_WZ": len(u_wz),
            "margin": len(u_zz) + len(u_wz) - f_total,
        }

    big_primes = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
    cases = [
        eval_maximal_walled_kk2(
            "2K2_div12_mutual_wall",
            [(0, 12), (48, 60)],
            [[1, 2, 3, 4, 6, 12], [1, 2, 3, 4, 6, 12]],
            -30,
            90,
        ),
        eval_maximal_walled_kk2(
            "4K2_sparse_primes_2_3_5_7",
            [(2, 4), (3, 9), (5, 15), (7, 21)],
            [[2], [3], [5], [7]],
            -60,
            80,
        ),
        eval_maximal_walled_kk2(
            "6K2_mixed_steps_mult2",
            [(0, 6), (24, 30), (7, 17), (31, 43), (45, 59), (61, 83)],
            [[2, 3, 6], [2, 3, 6], [5, 10], [4, 12], [7, 14], [11, 22]],
            -40,
            110,
        ),
        eval_maximal_walled_kk2(
            "8K2_dense_sparse_mix",
            [(0, 12), (36, 48), (13, 27), (49, 69), (71, 93), (95, 121), (123, 161), (163, 221)],
            [[2, 4, 6, 12], [2, 4, 6, 12], [7, 14], [5, 10, 20], [11, 22], [13, 26], [19, 38], [29, 58]],
            -50,
            260,
        ),
        eval_maximal_walled_kk2(
            "10K2_ten_distinct_primes",
            [(p, 2 * p) for p in big_primes],
            [[p] for p in big_primes],
            -600,
            900,
        ),
    ]

    tur13_report = {
        "script": "k3_tur13_ib1_kk2_multidiv_verify_pro1.py",
        "k3_ab1": {"checked_3k2_triples": checked_3k2, "violations": violations_3k2},
        "k3_ab2": {"single_checked": single_checked, "wall_checked": wall_checked},
        "k3_ab4": {
            "exact_range": f"0..{max_m}",
            "violations": 0,
            "tightest_M_margin": list(worst_margin),
            "H_3_29_exact": str(h_3_29),
            "H_3_29_le_5_2": True,
            "quad_plus_tail": str(quad_plus_tail),
            "slack_coeff": str(slack),
            "analytic_threshold": analytic_threshold,
        },
        "k3_ab5_adversarial": cases,
    }
    payload = json.dumps(tur13_report, sort_keys=True, indent=2)
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    require(
        sha == EXPECTED_TUR13_REPORT_SHA256,
        f"Tur 13 SHA256 mismatch: {sha} != {EXPECTED_TUR13_REPORT_SHA256}",
    )

    min_ge2_margin = None
    for m_val in range(501, 2501):
        quad4 = sum(max(0, m_val // d - 1) ** 2 for d in range(1, m_val + 1))
        lin = sum(
            max(max(0, m_val // d - 1), 2 * max(0, m_val // d - 3))
            for d in range(3, m_val + 1)
        )
        lhs = quad4 + 4 * lin
        rhs = 2 * m_val * (m_val - 1)
        require(lhs <= rhs, f"Extended K3-AB4 failed at M={m_val}")
    for m_val in range(2, 2501):
        quad4 = sum(max(0, m_val // d - 1) ** 2 for d in range(1, m_val + 1))
        lin = sum(
            max(max(0, m_val // d - 1), 2 * max(0, m_val // d - 3))
            for d in range(3, m_val + 1)
        )
        margin = 2 * m_val * (m_val - 1) - (quad4 + 4 * lin)
        if min_ge2_margin is None or margin < min_ge2_margin[1]:
            min_ge2_margin = (m_val, margin)

    return {
        "reproduced_report_sha256": sha,
        "extended_k3_ab4_range": "0..2500",
        "tightest_M_ge_2_margin": list(min_ge2_margin),
        "threshold_127_value": str(Fraction(31, 180) * 127),
        "threshold_128_value": str(Fraction(31, 180) * 128),
    }


def audit_single_m_bridge_defect_and_repair():
    # 1. Diagnose eval_maximal_walled_kk2 overcount on 2K2_div12_mutual_wall at d=1
    # e1=(0,12), e2=(48,60), lo=-30, hi=90 -> L1=30, C1=11, R1=35 (G=35), L2=35, C2=11, R2=30
    unfiltered_d1 = (30 + 1) * (35 + 1) + (35 + 1) * (30 + 1)
    best_cross_intersecting_d1 = max(
        (30 + 1) * (35 + 1 - c_cut) + c_cut * (30 + 1)
        for c_cut in range(1, 36)
    )
    require(unfiltered_d1 == 2232, "unexpected unfiltered d=1 count")
    require(best_cross_intersecting_d1 == 1116, "unexpected cut-point d=1 maximum")

    # 2. Certify (L=300, G=299, R=300, C1=11, C2=11) single-M counterexample
    left_w, gap_w, right_w, c_in = 300, 299, 300, 11
    n_wing = left_w + c_in + gap_w  # 610 Z-points per wing
    require(n_wing == 610, "n_wing != 610")
    u_zz_exact = 2 * math.comb(n_wing, 2) - math.comb(gap_w, 2)
    require(u_zz_exact == 326939, f"u_zz_exact={u_zz_exact}")

    raw_ab2_four_q = 4 * (left_w * gap_w + gap_w * right_w)
    require(raw_ab2_four_q == 717600, "raw_ab2_four_q != 717600")

    valid_single_m = [
        m_val
        for m_val in range(0, 2001)
        if math.comb(m_val, 2) <= u_zz_exact and raw_ab2_four_q <= max(0, m_val - 1) ** 2
    ]
    require(len(valid_single_m) == 0, f"unexpected single M witnesses: {valid_single_m}")

    max_m_from_uzz = max(m_val for m_val in range(0, 2001) if math.comb(m_val, 2) <= u_zz_exact)
    min_m_from_raw_q = min(m_val for m_val in range(1, 2001) if raw_ab2_four_q <= (m_val - 1) ** 2)
    require(max_m_from_uzz == 809 and min_m_from_raw_q == 849, "M-gap endpoints mismatch")

    # 3. Verify Cut-Point Single-Wing Repair on the same (300, 299, 300) family
    m_wing = 610
    require(math.comb(m_wing, 2) == 185745 <= u_zz_exact, "M_wing choose 2 exceeds U_ZZ")
    max_repaired_four_q = 0
    max_true_f_d1 = 0
    for c_cut in range(1, gap_w + 1):
        q_cut = left_w * (gap_w - c_cut) + c_cut * right_w
        four_q = 4 * q_cut
        require(four_q <= (max(left_w + gap_w, gap_w + right_w)) ** 2, "cut-point collapse violated")
        require(four_q <= (m_wing - 1) ** 2, "M_wing quadratic bound violated")
        f_cut = (left_w + 1) * (gap_w + 1 - c_cut) + c_cut * (right_w + 1)
        require(f_cut == q_cut + (left_w + gap_w + 1), "exact cut-point algebraic split failed")
        max_repaired_four_q = max(max_repaired_four_q, four_q)
        max_true_f_d1 = max(max_true_f_d1, f_cut)

    return {
        "tur13_d1_unfiltered_count": unfiltered_d1,
        "tur13_d1_true_cross_intersecting_max": best_cross_intersecting_d1,
        "counterexample_params": {"L": left_w, "G": gap_w, "R": right_w, "C1": c_in, "C2": c_in},
        "counterexample_U_ZZ": u_zz_exact,
        "raw_ab2_4Q": raw_ab2_four_q,
        "max_M_satisfying_hUzz": max_m_from_uzz,
        "min_M_satisfying_raw_hQ": min_m_from_raw_q,
        "simultaneous_single_M_count": len(valid_single_m),
        "repaired_M_wing": m_wing,
        "repaired_4Q_max": max_repaired_four_q,
        "repaired_wing_sq_cap": (m_wing - 1) ** 2,
        "true_cross_intersecting_F_d1": max_true_f_d1,
    }


def verify_cut_point_and_crt_dual_engine():
    # Engine A: coordinate grid verification for all L, G, R in 0..7
    grid_tuples = 0
    for left_w in range(8):
        for right_w in range(8):
            # G = 0: cross-intersection G+1 <= p.2 + q.1 (1 <= 0 + 0) impossible
            s1_g0 = [(a, 0) for a in range(left_w + 1)]
            s2_g0 = [(0, b) for b in range(right_w + 1)]
            has_cross_g0 = any(p[1] + q[0] >= 1 for p in s1_g0 for q in s2_g0)
            require(not has_cross_g0, "G=0 cross-intersection should be empty")
            for gap_w in range(1, 8):
                wing_sq = max(left_w + gap_w, gap_w + right_w) ** 2
                for c_cut in range(1, gap_w + 1):
                    s1 = [
                        (l1, r1)
                        for l1 in range(left_w + 1)
                        for r1 in range(c_cut, gap_w + 1)
                    ]
                    s2 = [
                        (l2, r2)
                        for l2 in range(gap_w + 1 - c_cut, gap_w + 1)
                        for r2 in range(right_w + 1)
                    ]
                    require(
                        all(p[1] + q[0] >= gap_w + 1 for p in s1 for q in s2),
                        "cut-point family failed cross-intersection",
                    )
                    q_val = left_w * (gap_w - c_cut) + c_cut * right_w
                    require(
                        len(s1) + len(s2) == q_val + (left_w + gap_w + 1),
                        "cut-point cardinality formula mismatch",
                    )
                    require(4 * q_val <= wing_sq, "single-wing quadratic bound failed")
                    grid_tuples += 1

    # Engine B: concrete integer AP intervals + CRT intersection closure
    interval_checks = 0
    for d in (1, 2, 3):
        u1, v1 = 0, 2 * d
        for gap_w in range(0, 5):
            u2 = v1 + (gap_w + 1) * d
            v2 = u2 + 3 * d
            for l1 in range(3):
                for r1 in range(gap_w + 1):
                    a1 = set(range(u1 - l1 * d, v1 + r1 * d + 1, d))
                    for l2 in range(gap_w + 1):
                        for r2 in range(3):
                            a2 = set(range(u2 - l2 * d, v2 + r2 * d + 1, d))
                            meets = len(a1 & a2) > 0
                            require(
                                meets == (r1 + l2 >= gap_w + 1),
                                "concrete_interval_cross_inter_iff_gap_sum mismatch",
                            )
                            interval_checks += 1

    crt_checks = 0
    for d1 in range(1, 10):
        for d2 in range(1, 10):
            lcm_d = math.lcm(d1, d2)
            for u1, lo1, hi1 in ((0, -18, 24), (3, -15, 27)):
                s1 = {x for x in range(lo1, hi1 + 1) if (x - u1) % d1 == 0}
                for u2, lo2, hi2 in ((0, -12, 30), (1, -20, 22)):
                    s2 = {x for x in range(lo2, hi2 + 1) if (x - u2) % d2 == 0}
                    inter = sorted(s1 & s2)
                    crt_checks += 1
                    if inter:
                        require(is_ap_sorted(inter), "CRT intersection not an AP")
                        x0 = inter[0]
                        expected = [
                            x
                            for x in range(max(lo1, lo2), min(hi1, hi2) + 1)
                            if (x - x0) % lcm_d == 0
                        ]
                        require(inter == expected, "CRT explicit lcm description mismatch")

    return {
        "cut_point_grid_tuples": grid_tuples,
        "concrete_interval_checks": interval_checks,
        "crt_intersection_checks": crt_checks,
    }


def eval_concrete_ib1_family(w_set, f_out):
    require(is_hpp_legal_family(f_out), "family is not HppLegal")
    for member in f_out:
        require(len(set(member) & w_set) == 2, "member does not hit W in 2 points")

    cov_pairs = set()
    for member in f_out:
        pts = sorted(member)
        for u, v in itertools.combinations(pts, 2):
            cov_pairs.add((u, v))

    h2_edges = {p for p in cov_pairs if (p[0] in w_set and p[1] in w_set)}
    u_wz = {p for p in cov_pairs if (p[0] in w_set) ^ (p[1] in w_set)}
    u_zz = {p for p in cov_pairs if (p[0] not in w_set and p[1] not in w_set)}
    require(
        len(cov_pairs) == len(h2_edges) + len(u_wz) + len(u_zz),
        "3-way coveredPairs partition mismatch",
    )
    trace_edges = {tuple(sorted(set(m) & w_set)) for m in f_out}
    require(h2_edges == trace_edges, "H2_edges != trace image")
    v_h2 = {x for e in h2_edges for x in e}
    z_ext = {x for m in f_out for x in m if x not in w_set}
    common_z = set.intersection(*(set(m) - w_set for m in f_out)) if f_out else set()
    is_matching = len(v_h2) == 2 * len(h2_edges)
    return {
        "F_out": len(f_out),
        "H2": len(h2_edges),
        "V_H2": len(v_h2),
        "Z_ext": len(z_ext),
        "U_WZ": len(u_wz),
        "U_ZZ": len(u_zz),
        "is_matching_kK2": is_matching,
        "is_Z_starred": len(common_z) > 0,
        "margin_ib1": len(u_zz) + len(u_wz) - len(f_out),
    }


def verify_true_hpplegal_kk2_families():
    results = []

    # 1. Genuinely NON-STARRED 3K_2 multi-divisor CRT triangle witness:
    # e1=(-4,-2) step 2, e2=(-6,-3) step 3, e3=(7,17) step 5 -> pairwise intersections {0}, {2}, {12}, triple = empty
    w_crt = {-6, -4, -3, -2, 7, 17}
    f_crt_nonstarred = [
        (-4, -2, 0, 2),
        (-6, -3, 0, 3, 6, 9, 12),
        (2, 7, 12, 17),
        (-4, -2, 0, 2, 4, 6, 8, 10, 12),
    ]
    res_crt = eval_concrete_ib1_family(w_crt, f_crt_nonstarred)
    require(res_crt["is_matching_kK2"], "CRT witness must be 3K_2")
    require(not res_crt["is_Z_starred"], "CRT witness must be genuinely non-starred")
    require(res_crt["margin_ib1"] >= 0, "CRT non-starred witness violated IB-1")
    res_crt["name"] = "3K2_nonstarred_CRT_steps_2_3_5"
    results.append(res_crt)

    # 2. Z-starred multi-divisor + Crooked (non-AP) kK_2 families across k = 2, 4, 6, 8, 12
    z_star = 0
    for k_edges in (2, 4, 6, 8, 12):
        w_set = set()
        f_out = []
        for idx in range(1, k_edges + 1):
            d_base = 2 * idx + 1  # distinct odd steps 3, 5, 7, ...
            u_pt = -2 * d_base
            v_pt = -d_base
            w_set.add(u_pt)
            w_set.add(v_pt)
            for right_ext in range(0, 4):
                ap_member = tuple(
                    range(u_pt - d_base, z_star + right_ext * d_base + 1, d_base)
                )
                if len(set(ap_member) & w_set) == 2:
                    f_out.append(ap_member)
            far_z = 10000 + idx
            crooked = (u_pt, v_pt, z_star, far_z)
            require(not is_ap_sorted(crooked), "crooked witness accidentally AP")
            f_out.append(crooked)

        clean_f = []
        for m in sorted(set(f_out)):
            if len(set(m) & w_set) == 2:
                clean_f.append(m)
        stats = eval_concrete_ib1_family(w_set, clean_f)
        require(stats["is_matching_kK2"] and stats["H2"] == k_edges, "matching size mismatch")
        require(stats["is_Z_starred"], "expected Z-starred family")
        require(
            2 * stats["F_out"] + (stats["Z_ext"] - 1)
            <= 2 * (stats["U_ZZ"] + stats["U_WZ"]),
            f"sharpened Z-starred inequality failed at k={k_edges}",
        )
        stats["name"] = f"kK2_Zstarred_multidiv_plus_crooked_k{k_edges}"
        results.append(stats)

    return results


def audit_code_and_lean_hygiene():
    info = {
        "self_ast_asserts": 0,
        "self_ascii36": 0,
    }
    if "__file__" in globals():
        self_path = Path(__file__).resolve()
        if self_path.is_file():
            self_src = self_path.read_text(encoding="utf-8")
            require(chr(36) not in self_src, "ASCII-36 found in verifier source")
            tree = ast.parse(self_src)
            assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            require(assert_nodes == 0, f"found {assert_nodes} ast.Assert nodes in verifier")
            info["self_bytes"] = len(self_src.encode("utf-8"))
            info["self_sha256"] = hashlib.sha256(self_src.encode("utf-8")).hexdigest()
            info["self_ast_asserts"] = assert_nodes

            for candidate_root in (self_path.parent.parent, Path.cwd() / "e272"):
                mod16 = candidate_root / "lean" / "Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean"
                bridge = (
                    candidate_root
                    / "lean"
                    / "Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean"
                )
                if mod16.is_file():
                    raw16 = mod16.read_bytes()
                    sha16 = hashlib.sha256(raw16).hexdigest()
                    require(sha16 == EXPECTED_MOD16_LEAN_SHA256, f"Mod16 SHA mismatch: {sha16}")
                    txt16 = raw16.decode("utf-8")
                    info["mod16_sha256"] = sha16
                    info["mod16_bytes"] = len(raw16)
                    info["mod16_by_decide_count"] = txt16.count("by decide")
                if bridge.is_file():
                    raw_b = bridge.read_bytes()
                    txt_b = raw_b.decode("utf-8")
                    require(chr(36) not in txt_b, "ASCII-36 in bridge Lean file")
                    require("by decide" not in txt_b, "unexpected by decide in bridge Lean file")
                    info["bridge_sha256"] = hashlib.sha256(raw_b).hexdigest()
                    info["bridge_bytes"] = len(raw_b)
                    info["bridge_by_decide_count"] = txt_b.count("by decide")
    return info


def build_full_forensic_report():
    return {
        "package": "FLEX-OM-DERIN-0A12364F",
        "target_episode": "V15-TUR-20261213015348-D28318",
        "gate1_tur13_repro": reproduce_tur13_report(),
        "gate2_single_m_counterexample_and_repair": audit_single_m_bridge_defect_and_repair(),
        "gate3_cut_point_and_crt_dual_engine": verify_cut_point_and_crt_dual_engine(),
        "gate4_true_hpplegal_kk2_families": verify_true_hpplegal_kk2_families(),
        "gate5_hygiene": audit_code_and_lean_hygiene(),
    }


class TestErdos272K3kK2MultiDivForensic(unittest.TestCase):
    def test_gate1_tur13_exact_sha256_and_extended_ab4(self):
        res = reproduce_tur13_report()
        self.assertEqual(res["reproduced_report_sha256"], EXPECTED_TUR13_REPORT_SHA256)
        self.assertEqual(res["threshold_127_value"], "3937/180")
        self.assertEqual(res["threshold_128_value"], "992/45")

    def test_gate2_single_m_counterexample_300_299_300(self):
        res = audit_single_m_bridge_defect_and_repair()
        self.assertEqual(res["tur13_d1_unfiltered_count"], 2232)
        self.assertEqual(res["tur13_d1_true_cross_intersecting_max"], 1116)
        self.assertEqual(res["counterexample_U_ZZ"], 326939)
        self.assertEqual(res["simultaneous_single_M_count"], 0)
        self.assertLessEqual(res["repaired_4Q_max"], res["repaired_wing_sq_cap"])

    def test_gate3_cut_point_and_crt_closure(self):
        res = verify_cut_point_and_crt_dual_engine()
        self.assertEqual(res["cut_point_grid_tuples"], 1792)
        self.assertGreater(res["concrete_interval_checks"], 1000)
        self.assertEqual(res["crt_intersection_checks"], 324)

    def test_gate4_true_hpplegal_nonstarred_and_zstarred_families(self):
        fams = verify_true_hpplegal_kk2_families()
        self.assertEqual(len(fams), 6)
        self.assertFalse(fams[0]["is_Z_starred"])
        for fam in fams:
            self.assertGreaterEqual(fam["margin_ib1"], 0)

    def test_gate5_zero_assert_and_zero_ascii36(self):
        hyg = audit_code_and_lean_hygiene()
        self.assertEqual(hyg["self_ast_asserts"], 0)
        self.assertEqual(hyg["self_ascii36"], 0)


def main() -> None:
    report = build_full_forensic_report()
    core_payload = {
        k: report[k]
        for k in (
            "package",
            "target_episode",
            "gate1_tur13_repro",
            "gate2_single_m_counterexample_and_repair",
            "gate3_cut_point_and_crt_dual_engine",
            "gate4_true_hpplegal_kk2_families",
        )
    }
    digest = hashlib.sha256(
        json.dumps(core_payload, sort_keys=True, indent=2).encode("utf-8")
    ).hexdigest()
    print(json.dumps(report, sort_keys=True, indent=2))
    print(f"FORENSIC_REPORT_SHA256={digest}")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--unittest":
        unittest.main(argv=[sys.argv[0]])
    else:
        main()
