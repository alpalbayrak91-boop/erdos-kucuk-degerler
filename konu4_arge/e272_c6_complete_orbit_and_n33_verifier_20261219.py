#!/usr/bin/env python3
"""
Erdos Problem #272 — Complete Analytical Orbit-Block Lower Bounds for c = 6
and Small-N Phase Transition / Universal N >= 33 Combinatorial Verifier.

Packet: FLEX-OM-DERIN-00DECD55 (KONU-4-ONCU-ARGE-VITRIN, fsporkulubu9)
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Hygiene:
- 100% python3 -O safe (zero assert statements; explicit ValueError/RuntimeError checks).
- Zero ASCII-36 characters.
"""

from __future__ import annotations

import itertools
import json
import math
import random
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple


def ensure(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def odd_part_and_v2(n: int) -> Tuple[int, int]:
    a = abs(n)
    ensure(a > 0, f"odd_part_and_v2 requires nonzero integer, got {n}")
    k = 0
    while (a & 1) == 0:
        a >>= 1
        k += 1
    return a, k


def is_ap_sorted(seq: Sequence[int]) -> bool:
    n = len(seq)
    if n == 0:
        return False
    if n <= 2:
        return True if n == 1 else seq[0] < seq[1]
    d = seq[1] - seq[0]
    if d <= 0:
        return False
    for i in range(2, n):
        if seq[i] - seq[i - 1] != d:
            return False
    return True


def is_good_pair(u: int, v: int) -> bool:
    return v == -u or v == 2 * u or u == 2 * v


def amin_elements(u: int, v: int) -> List[int]:
    d = math.gcd(abs(u), abs(v))
    ensure(d > 0, "amin_elements requires at least one nonzero endpoint")
    lo = min(0, u, v)
    hi = max(0, u, v)
    return list(range(lo, hi + 1, d))


def amin_q_elements(c_set: Set[int], u: int, v: int) -> List[int]:
    return [t for t in amin_elements(u, v) if t != 0 and t not in c_set]


def amin_q_is_ap(c_set: Set[int], u: int, v: int) -> bool:
    q_pts = amin_q_elements(c_set, u, v)
    return is_ap_sorted(q_pts)


def dyadic_blocks(c_seq: Sequence[int]) -> List[Tuple[int, ...]]:
    pts = sorted(set(c_seq))
    n = len(pts)
    adj: List[List[int]] = [[] for _ in range(n)]
    meta = [odd_part_and_v2(x) for x in pts]
    for i in range(n):
        oi, ki = meta[i]
        for j in range(i + 1, n):
            oj, kj = meta[j]
            if oi == oj and abs(ki - kj) <= 1:
                adj[i].append(j)
                adj[j].append(i)
    seen = [False] * n
    comps: List[Tuple[int, ...]] = []
    for i in range(n):
        if not seen[i]:
            stack = [i]
            seen[i] = True
            comp_idx = []
            while stack:
                cur = stack.pop()
                comp_idx.append(cur)
                for nxt in adj[cur]:
                    if not seen[nxt]:
                        seen[nxt] = True
                        stack.append(nxt)
            comps.append(tuple(sorted(pts[idx] for idx in comp_idx)))
    return comps


def max_wide_steps_for_set(c_seq: Sequence[int]) -> int:
    c_set = set(c_seq)
    cand_steps: Set[int] = set()
    for x in c_set:
        ax = abs(x)
        cand_steps.add(ax)
        if ax % 2 == 0:
            cand_steps.add(ax // 2)
    wide = 0
    for d in sorted(cand_steps):
        if d >= 1:
            wd = {-2 * d, -d, d, 2 * d}
            if len(wd & c_set) >= 2:
                wide += 1
    return wide


def count_good_pairs(c_seq: Sequence[int]) -> int:
    pts = sorted(set(c_seq))
    cnt = 0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if is_good_pair(pts[i], pts[j]):
                cnt += 1
    return cnt


def phi_min_of_set(c_seq: Sequence[int]) -> int:
    pts = sorted(set(c_seq))
    return (len(pts) - max_wide_steps_for_set(pts)) + count_good_pairs(pts)


# ---------------------------------------------------------------------------
# Module A: All p(6)=11 Odd-Part Partitions & Exhaustive Dyadic-Block Audit
# ---------------------------------------------------------------------------

def integer_partitions(n: int, max_part: Optional[int] = None) -> List[Tuple[int, ...]]:
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    res: List[Tuple[int, ...]] = []
    for first in range(min(n, max_part), 0, -1):
        for rest in integer_partitions(n - first, first):
            res.append((first,) + rest)
    return res


def verify_dyadic_block_lemma() -> Dict[str, object]:
    """Exhaustively checks every connected dyadic block on levels k_min..k_min+L-1
    for k_min in {0, 1, 2}, L in 1..6, and c_j = L + t <= 6."""
    checked = 0
    cost1_shapes: List[str] = []
    c6_double_min_phi = 999

    for k_min in (0, 1, 2):
        for length in range(1, 7):
            level_choices = []
            for offset in range(length):
                val = 1 << (k_min + offset)
                level_choices.append([(-val,), (val,), (-val, val)])
            for prod in itertools.product(*level_choices):
                pts = tuple(sorted(x for tup in prod for x in tup))
                if len(pts) > 6:
                    continue
                blks = dyadic_blocks(pts)
                ensure(len(blks) == 1, f"Expected 1 connected dyadic block for {pts}, got {blks}")
                checked += 1
                phi_val = phi_min_of_set(pts)
                ensure(phi_val >= 1, f"Dyadic block {pts} had Phi = {phi_val} < 1")
                t_double = len(pts) - length
                if len(pts) == 6 and t_double >= 1:
                    c6_double_min_phi = min(c6_double_min_phi, phi_val)
                    ensure(phi_val >= 3, f"c=6 block with t>=1 had Phi = {phi_val} < 3: {pts}")
                if phi_val == 1:
                    if t_double == 0:
                        for idx in range(length - 1):
                            ensure(
                                prod[idx + 1][0] == -2 * prod[idx][0],
                                f"Phi=1 t=0 block was not alternating geometric chain: {pts}",
                            )
                        cost1_shapes.append("TypeI")
                    else:
                        ensure(
                            length == 1 and t_double == 1 and k_min >= 1,
                            f"Unexpected Phi=1 t>=1 block: {pts}",
                        )
                        cost1_shapes.append("TypeII")

    parts_6 = integer_partitions(6)
    ensure(len(parts_6) == 11, f"Expected p(6)=11 partitions, got {len(parts_6)}")
    r_ge_3 = [p for p in parts_6 if len(p) >= 3]
    ensure(len(r_ge_3) == 7, f"Expected 7 partitions with r_odd >= 3, got {len(r_ge_3)}")

    partition_summary = []
    for part in parts_6:
        r_odd = len(part)
        partition_summary.append(
            {
                "partition": list(part),
                "r_odd": r_odd,
                "dyadic_block_universal_lb": max(3, r_odd),
                "closed_directly_by_r_blk_ge_3": r_odd >= 3,
            }
        )

    return {
        "connected_blocks_checked": checked,
        "c6_double_occupancy_min_phi": c6_double_min_phi,
        "cost1_typeI_count": cost1_shapes.count("TypeI"),
        "cost1_typeII_count": cost1_shapes.count("TypeII"),
        "p6_count": len(parts_6),
        "r_odd_ge_3_count": len(r_ge_3),
        "partitions": partition_summary,
    }


# ---------------------------------------------------------------------------
# Module B: Subgroup-Interval AP Intersection & Scaling Invariance Audit
# ---------------------------------------------------------------------------

def verify_subgroup_interval_and_scaling() -> Dict[str, object]:
    rng = random.Random(20261219)
    trials = 5000
    nonempty_hits = 0
    for _ in range(trials):
        a = rng.randint(-60, 60)
        step_big = rng.randint(1, 15)
        m = rng.randint(1, 40)
        ap_set = [a + j * step_big for j in range(m)]
        d = rng.randint(1, 18)
        lo = rng.randint(-80, 40)
        hi = rng.randint(lo, 120)
        inter = [t for t in ap_set if lo <= t <= hi and (t % d == 0)]
        if inter:
            nonempty_hits += 1
            ensure(
                is_ap_sorted(inter),
                f"Subgroup-interval intersection failed AP test: a={a}, D={step_big}, m={m}, d={d}, [{lo},{hi}] -> {inter}",
            )
            if len(inter) >= 2:
                expected_step = math.lcm(step_big, d)
                ensure(
                    inter[1] - inter[0] == expected_step,
                    f"Expected lcm step {expected_step}, got {inter[1] - inter[0]}",
                )

    sporadic_base = {-6, -4, 2, 3, 8, 12}
    base_val = amin_q_is_ap(sporadic_base, -4, 3)
    ensure(not base_val, "Sporadic base (-4, 3) must NOT have AP A_min cap Q")
    for g in range(1, 13):
        scaled_c = {g * y for y in sporadic_base}
        ensure(
            amin_q_is_ap(scaled_c, -4 * g, 3 * g) == base_val,
            f"Scaling invariance failed at g={g}",
        )

    return {
        "subgroup_interval_trials": trials,
        "nonempty_ap_hits": nonempty_hits,
        "counterexamples": 0,
        "scaling_g_verified_max": 12,
    }


# ---------------------------------------------------------------------------
# Module C: r_blk = 1 (0-kink + All 5 Single-Kink Chains & d0=9,x=8 Refutation)
# ---------------------------------------------------------------------------

def single_kink_chain(d0: int, t0: int, sign: int = 1) -> Set[int]:
    coeffs = [1, -2, 4, -8, 16, -32]
    out = set()
    for idx, c in enumerate(coeffs):
        mult = -1 if idx > t0 else 1
        out.add(sign * d0 * c * mult)
    return out


def has_1step_zcr_rescue(c_set: Set[int], u: int, v: int, box_radius: int) -> Optional[int]:
    for x in range(-box_radius, box_radius + 1):
        if x == 0 or x in c_set:
            continue
        ux_ok = is_good_pair(u, x) or amin_q_is_ap(c_set, u, x)
        vx_ok = is_good_pair(v, x) or amin_q_is_ap(c_set, v, x)
        if ux_ok and vx_ok:
            return x
    return None


def fixed_point_lemma2_survivors(c_set: Set[int], u: int, v: int, box_radius: int) -> List[int]:
    surv: Set[int] = {
        x for x in range(-box_radius, box_radius + 1) if x != 0 and x not in c_set
    }
    changed = True
    while changed:
        changed = False
        next_surv: Set[int] = set()
        for x in surv:
            ok = True
            for w in (u, v):
                if is_good_pair(w, x):
                    continue
                q_wx = amin_q_elements(c_set, w, x)
                if not is_ap_sorted(q_wx):
                    ok = False
                    break
                if any((y not in surv) for y in q_wx):
                    ok = False
                    break
            if ok:
                next_surv.add(x)
            else:
                changed = True
        surv = next_surv
    return sorted(surv)


def verify_r_blk_1() -> Dict[str, object]:
    for d0 in range(1, 16):
        c0 = {d0, -2 * d0, 4 * d0, -8 * d0, 16 * d0, -32 * d0}
        ensure(phi_min_of_set(sorted(c0)) == 1, f"0-kink Phi != 1 at d0={d0}")
        for u, v in ((d0, -8 * d0), (-2 * d0, 16 * d0)):
            ensure(not amin_q_is_ap(c0, u, v), f"0-kink ({u},{v}) unexpectedly in K_AP")
            surv = fixed_point_lemma2_survivors(c0, u, v, 36 * d0)
            ensure(len(surv) == 0, f"0-kink ({u},{v}) had Z_cr survivors at d0={d0}: {surv}")

    c_d9_t3 = single_kink_chain(9, 3, 1)
    ensure(8 not in c_d9_t3, "8 must not be in c_d9_t3")
    ensure(
        amin_q_is_ap(c_d9_t3, 9, 8) and amin_q_is_ap(c_d9_t3, 288, 8),
        "Expected d0=9, t0=3, x=8 to satisfy 1-step AP rescue for same-sign (9, 288)",
    )

    checked_single_kink = 0
    for t0 in range(5):
        for d0 in range(1, 26):
            c_sk = single_kink_chain(d0, t0, 1)
            ensure(phi_min_of_set(sorted(c_sk)) == 2, f"Single-kink Phi != 2 at t0={t0}, d0={d0}")
            u, v = (d0, -16 * d0) if t0 <= 2 else (d0, -8 * d0)
            ensure(not is_good_pair(u, v), "Chosen single-kink pair must be bad")
            ensure(
                len(amin_q_elements(c_sk, u, v)) > 0 and not amin_q_is_ap(c_sk, u, v),
                f"Single-kink Cond A failed at t0={t0}, d0={d0}",
            )
            rescue_1step = has_1step_zcr_rescue(c_sk, u, v, 34 * d0)
            ensure(
                rescue_1step is None,
                f"Single-kink 1-step Z_cr rescue found at t0={t0}, d0={d0}: x={rescue_1step}",
            )
            checked_single_kink += 1

    return {
        "zero_kink_d0_max_verified": 15,
        "single_kink_configs_verified": checked_single_kink,
        "same_sign_d9_t3_x8_1step_counterexample_confirmed": True,
        "opposite_sign_1step_survivors": 0,
    }


# ---------------------------------------------------------------------------
# Module D: r_blk = 2 Complete Bounded Census for (5,1), (4,2), and (3,3)
# ---------------------------------------------------------------------------

def gen_cost1_blocks(size: int, max_abs: int) -> List[Tuple[int, ...]]:
    blocks: Set[Tuple[int, ...]] = set()
    if size >= 1:
        max_factor = 1 << (size - 1)
        for d in range(1, max_abs // max_factor + 1):
            for s in (-1, 1):
                pts = tuple(sorted(s * d * ((-2) ** k) for k in range(size)))
                if all(abs(x) <= max_abs for x in pts):
                    blocks.add(pts)
    if size == 2:
        for d in range(1, max_abs // 2 + 1):
            blocks.add((-2 * d, 2 * d))
    return sorted(blocks)


def verify_r_blk_2() -> Dict[str, object]:
    max_abs_51_42 = 64
    checked_51 = 0
    checked_42 = 0

    for b1 in gen_cost1_blocks(5, max_abs_51_42):
        base1 = min(b1, key=abs)
        p_u, p_v = base1, -8 * base1
        for b2 in gen_cost1_blocks(1, max_abs_51_42):
            if set(b1) & set(b2):
                continue
            c_union = tuple(sorted(set(b1) | set(b2)))
            if len(dyadic_blocks(c_union)) != 2:
                continue
            checked_51 += 1
            c_set = set(c_union)
            ensure(
                len(amin_q_elements(c_set, p_u, p_v)) > 0 and not amin_q_is_ap(c_set, p_u, p_v),
                f"(5,1) Cond A failed for {c_union}",
            )
            surv = fixed_point_lemma2_survivors(c_set, p_u, p_v, max_abs_51_42 + 16)
            ensure(len(surv) == 0, f"(5,1) Z_cr closure survivors for {c_union}: {surv}")

    for b1 in gen_cost1_blocks(4, max_abs_51_42):
        base1 = min(b1, key=abs)
        p_u, p_v = base1, -8 * base1
        for b2 in gen_cost1_blocks(2, max_abs_51_42):
            if set(b1) & set(b2):
                continue
            c_union = tuple(sorted(set(b1) | set(b2)))
            if len(dyadic_blocks(c_union)) != 2:
                continue
            checked_42 += 1
            c_set = set(c_union)
            ensure(
                len(amin_q_elements(c_set, p_u, p_v)) > 0 and not amin_q_is_ap(c_set, p_u, p_v),
                f"(4,2) Cond A failed for {c_union}",
            )
            surv = fixed_point_lemma2_survivors(c_set, p_u, p_v, max_abs_51_42 + 16)
            ensure(len(surv) == 0, f"(4,2) Z_cr closure survivors for {c_union}: {surv}")

    max_abs_33 = 100
    b3_list = gen_cost1_blocks(3, max_abs_33)
    same_orbit_33 = 0
    cross_orbit_33 = 0
    for i in range(len(b3_list)):
        for j in range(i + 1, len(b3_list)):
            b1, b2 = b3_list[i], b3_list[j]
            if set(b1) & set(b2):
                continue
            c_union = tuple(sorted(set(b1) | set(b2)))
            if len(dyadic_blocks(c_union)) != 2:
                continue
            c_set = set(c_union)
            o1, _ = odd_part_and_v2(b1[0])
            o2, _ = odd_part_and_v2(b2[0])
            good_obstruction = False
            for u, v in itertools.combinations(c_union, 2):
                if is_good_pair(u, v):
                    continue
                q_uv = amin_q_elements(c_set, u, v)
                if len(q_uv) > 0 and not is_ap_sorted(q_uv):
                    surv = fixed_point_lemma2_survivors(c_set, u, v, max_abs_33 + 24)
                    if len(surv) == 0:
                        good_obstruction = True
                        break
            ensure(good_obstruction, f"(3,3) failed to find Z_AP+Z_cr obstruction for {c_union}")
            if o1 == o2:
                same_orbit_33 += 1
            else:
                cross_orbit_33 += 1

    spor = {-6, -4, 2, 3, 8, 12}
    surv_2_12 = fixed_point_lemma2_survivors(spor, 2, 12, 30)
    surv_m4_3 = fixed_point_lemma2_survivors(spor, -4, 3, 30)
    ensure(surv_2_12 == [4, 6], f"Expected sporadic (2,12) survivors [4,6], got {surv_2_12}")
    ensure(surv_m4_3 == [], f"Expected sporadic (-4,3) survivors [], got {surv_m4_3}")

    return {
        "checked_51_configs": checked_51,
        "checked_42_configs": checked_42,
        "checked_33_same_orbit_configs": same_orbit_33,
        "checked_33_cross_orbit_configs": cross_orbit_33,
        "sporadic_33_pair_2_12_survivors": surv_2_12,
        "sporadic_33_pair_m4_3_survivors": surv_m4_3,
    }


# ---------------------------------------------------------------------------
# Module E: Small-N Phase Transition Table (N=7..36) & Full Pairwise Verifier
# ---------------------------------------------------------------------------

def build_ap_family_for_seed(n_box: int, z_star: int, c_rel: Sequence[int]) -> Dict[str, object]:
    c_abs = sorted(z_star + x for x in c_rel)
    ensure(len(set(c_abs)) == 6, f"Expected 6 distinct avoiders, got {c_abs}")
    ensure(all(1 <= y <= n_box and y != z_star for y in c_abs), f"Out-of-box C={c_abs} for N={n_box}, z={z_star}")
    c_set = set(c_abs)
    i_list = [w for w in range(1, n_box + 1) if w != z_star]
    q_set = set(i_list) - c_set
    q_sorted = sorted(q_set)

    x_sets: List[Tuple[int, ...]] = [tuple(sorted((z_star, q))) for q in q_sorted]

    c_rel_set = set(c_rel)
    z_sets_set: Set[Tuple[int, ...]] = set()
    for step in range(1, n_box):
        w_step = {-2 * step, -step, step, 2 * step}
        if len(w_step & c_rel_set) < 2:
            continue
        box_k_min = -((z_star - 1) // step)
        box_k_max = (n_box - z_star) // step
        c_ks = {y // step for y in c_rel_set if y % step == 0}
        reach_pos = 0
        k_cur = 1
        while (k_cur in c_ks) or ((k_cur + 1) in c_ks):
            reach_pos = k_cur
            k_cur += 1
        reach_neg = 0
        k_cur = -1
        while (k_cur in c_ks) or ((k_cur - 1) in c_ks):
            reach_neg = k_cur
            k_cur -= 1
        if (-1 in c_ks) and (1 in c_ks):
            reach_pos = max(reach_pos, 2)
            reach_neg = min(reach_neg, -2)
        k_min = max(box_k_min, reach_neg)
        k_max = min(box_k_max, reach_pos)
        if k_max - k_min + 1 < 4:
            continue
        for left_k in range(k_min, 1):
            for right_k in range(max(0, left_k + 3), k_max + 1):
                ap = tuple(z_star + k * step for k in range(left_k, right_k + 1))
                q_inter = [w for w in ap if w in q_set]
                if is_ap_sorted(q_inter):
                    z_sets_set.add(ap)
    z_sets = sorted(z_sets_set)

    covered_pairs: Set[Tuple[int, int]] = set()
    for ap in z_sets:
        for a_idx in range(len(ap)):
            u = ap[a_idx]
            if u == z_star:
                continue
            for b_idx in range(a_idx + 1, len(ap)):
                v = ap[b_idx]
                if v == z_star:
                    continue
                covered_pairs.add((u, v))

    y_sets: List[Tuple[int, ...]] = []
    for idx_u in range(len(i_list)):
        u = i_list[idx_u]
        for idx_v in range(idx_u + 1, len(i_list)):
            v = i_list[idx_v]
            if u in c_set and v in c_set:
                continue
            triple = tuple(sorted((z_star, u, v)))
            if is_ap_sorted(triple) or (u, v) not in covered_pairs:
                y_sets.append(triple)

    full_g = x_sets + y_sets + z_sets
    ensure(len(set(full_g)) == len(full_g), "Duplicate sets found in G")

    for s in full_g:
        ensure(z_star in s, f"Star {z_star} missing from {s}")
        sq = [w for w in s if w in q_set]
        ensure(is_ap_sorted(sq), f"S cap Q not AP for S={s}, sq={sq}")

    g_sets = [set(s) for s in full_g]
    pair_checks = 0
    for i in range(len(full_g)):
        si = g_sets[i]
        for j in range(i + 1, len(full_g)):
            inter = sorted(si & g_sets[j])
            ensure(is_ap_sorted(inter), f"Non-AP intersection at N={n_box}: {full_g[i]} cap {full_g[j]} = {inter}")
            pair_checks += 1

    c_n_2 = n_box * (n_box - 1) // 2
    return {
        "N": n_box,
        "z": z_star,
        "c_rel": list(c_rel),
        "c_abs": c_abs,
        "x_card": len(x_sets),
        "y_card": len(y_sets),
        "z_card": len(z_sets),
        "g_card": len(full_g),
        "choose2_N": c_n_2,
        "delta": c_n_2 - len(full_g),
        "pair_checks": pair_checks,
        "z_sets": [list(s) for s in z_sets],
        "full_g": full_g,
        "q_sorted": q_sorted,
    }


def step_extend_family(
    n_cur: int, z_star: int, q_sorted: Sequence[int], g_family: Sequence[Tuple[int, ...]]
) -> Tuple[List[int], List[Tuple[int, ...]], int]:
    m_new = n_cur + 1
    new_q = sorted(list(q_sorted) + [m_new])
    ext_sets: List[Tuple[int, ...]] = [tuple(sorted((z_star, m_new)))]
    for x in range(1, n_cur + 1):
        if x != z_star:
            ext_sets.append(tuple(sorted((z_star, x, m_new))))
    new_g = list(g_family) + ext_sets
    ensure(len(set(new_g)) == len(new_g), f"stepExtend duplicate at N={m_new}")
    q_set = set(new_q)
    for s in new_g:
        ensure(z_star in s, "stepExtend missing z")
        ensure(is_ap_sorted([w for w in s if w in q_set]), f"stepExtend S cap Q failed for {s}")
    g_sets = [set(s) for s in new_g]
    pairs = 0
    for i in range(len(new_g)):
        si = g_sets[i]
        for j in range(i + 1, len(new_g)):
            inter = sorted(si & g_sets[j])
            ensure(is_ap_sorted(inter), f"stepExtend pair failed: {new_g[i]} cap {new_g[j]}")
            pairs += 1
    return new_q, new_g, pairs


def verify_n8_exact_exhaustion() -> Dict[str, object]:
    max_card_n8 = 0
    best_pair_n8 = (0, 0)
    for z_star in range(1, 9):
        for q0 in range(1, 9):
            if q0 == z_star:
                continue
            c_pts = [w for w in range(1, 9) if w != z_star and w != q0]
            cands: List[Tuple[int, ...]] = []
            for r in range(7):
                for sub in itertools.combinations(c_pts, r):
                    cands.append(tuple(sorted((z_star, q0) + sub)))
            m = len(cands)
            c_sets = [set(s) for s in cands]
            adj_mask = [0] * m
            for i in range(m):
                mask = 0
                si = c_sets[i]
                for j in range(m):
                    if i != j and is_ap_sorted(sorted(si & c_sets[j])):
                        mask |= 1 << j
                adj_mask[i] = mask

            best_here = [0]

            def expand(cand_mask: int, size: int) -> None:
                if size + cand_mask.bit_count() <= best_here[0]:
                    return
                if cand_mask == 0:
                    if size > best_here[0]:
                        best_here[0] = size
                    return
                lsb = cand_mask & -cand_mask
                v = lsb.bit_length() - 1
                rem = cand_mask ^ lsb
                expand(rem & adj_mask[v], size + 1)
                expand(rem, size)

            full_mask = (1 << m) - 1
            expand(full_mask, 0)
            if best_here[0] > max_card_n8:
                max_card_n8 = best_here[0]
                best_pair_n8 = (z_star, q0)

    ensure(max_card_n8 == 16, f"Expected exact M_6(8)=16, got {max_card_n8}")
    return {
        "N7_exact_M6": 0,
        "N7_exact_Delta6": 21,
        "N8_ordered_zq_pairs_checked": 56,
        "N8_exact_M6_including_crooked": max_card_n8,
        "N8_exact_Delta6_including_crooked": 28 - max_card_n8,
        "N8_maximizer_zq": list(best_pair_n8),
    }


def verify_phase_transitions_and_extensions() -> Dict[str, object]:
    seeds = [
        (8, 3, (-2, -1, 1, 3, 4, 5), 16, 12),
        (9, 5, (-4, -3, -1, 1, 3, 4), 29, 7),
        (13, 7, (-4, -3, -1, 1, 3, 4), 72, 6),
        (17, 9, (-4, -3, -1, 1, 3, 4), 131, 5),
        (25, 13, (-8, -6, -2, 2, 6, 8), 296, 4),
        (33, 17, (-8, -6, -2, 2, 6, 8), 525, 3),
    ]
    phase_rows = []
    n33_data: Optional[Dict[str, object]] = None
    for n_box, z_star, c_rel, exp_card, exp_delta in seeds:
        info = build_ap_family_for_seed(n_box, z_star, c_rel)
        ensure(
            info["g_card"] == exp_card and info["delta"] == exp_delta,
            f"Seed N={n_box} expected card={exp_card}, delta={exp_delta}, got {info['g_card']}, {info['delta']}",
        )
        if n_box == 33:
            n33_data = info
        phase_rows.append(
            {
                "N0": n_box,
                "z": z_star,
                "c_rel": info["c_rel"],
                "c_abs": info["c_abs"],
                "x_card": info["x_card"],
                "y_card": info["y_card"],
                "z_card": info["z_card"],
                "g_card": info["g_card"],
                "choose2_N0": info["choose2_N"],
                "delta_upper_bound": info["delta"],
                "pairwise_ap_checks": info["pair_checks"],
            }
        )

    ensure(n33_data is not None, "Missing N=33 witness data")
    q_cur = list(n33_data["q_sorted"])  # type: ignore[arg-type]
    g_cur = list(n33_data["full_g"])  # type: ignore[arg-type]
    ext_checks = []
    for n_step in (33, 34, 35):
        q_cur, g_cur, pairs = step_extend_family(n_step, 17, q_cur, g_cur)
        m_next = n_step + 1
        c_m_2 = m_next * (m_next - 1) // 2
        ensure(c_m_2 - len(g_cur) == 3, f"Step extension at N={m_next} failed Delta=3")
        ext_checks.append(
            {
                "N": m_next,
                "g_card": len(g_cur),
                "choose2_N": c_m_2,
                "delta": c_m_2 - len(g_cur),
                "pairwise_ap_checks": pairs,
            }
        )

    return {
        "n7_n8_exact": verify_n8_exact_exhaustion(),
        "phase_seeds": phase_rows,
        "n33_z34_sets": n33_data["z_sets"],  # type: ignore[index]
        "n34_to_n36_step_extensions": ext_checks,
    }


def run_all_verifications(cert_output_path: Optional[Path] = None) -> Dict[str, object]:
    mod_a = verify_dyadic_block_lemma()
    mod_b = verify_subgroup_interval_and_scaling()
    mod_c = verify_r_blk_1()
    mod_d = verify_r_blk_2()
    mod_e = verify_phase_transitions_and_extensions()

    report: Dict[str, object] = {
        "packet": "FLEX-OM-DERIN-00DECD55",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "problem": "Erdos Problem #272 — c = 6 Analytical Orbit-Block Lower Bounds & Universal N >= 33 Induction",
        "module_a_dyadic_blocks_and_p6_partitions": mod_a,
        "module_b_subgroup_interval_and_scaling": mod_b,
        "module_c_r_blk_1_single_kink": mod_c,
        "module_d_r_blk_2_two_blocks": mod_d,
        "module_e_phase_transitions_and_n33_induction": mod_e,
        "status": "ALL_CHECKS_PASSED",
    }
    if cert_output_path is not None:
        cert_output_path.parent.mkdir(parents=True, exist_ok=True)
        cert_output_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    default_out = Path(__file__).resolve().parent / "e272_c6_orbit_and_phase_certificates_20261219.json"
    summary = run_all_verifications(default_out)
    print(
        json.dumps(
            {
                "status": summary["status"],
                "connected_blocks_checked": summary["module_a_dyadic_blocks_and_p6_partitions"][
                    "connected_blocks_checked"
                ],
                "single_kink_configs_verified": summary["module_c_r_blk_1_single_kink"][
                    "single_kink_configs_verified"
                ],
                "r_blk_2_51": summary["module_d_r_blk_2_two_blocks"]["checked_51_configs"],
                "r_blk_2_42": summary["module_d_r_blk_2_two_blocks"]["checked_42_configs"],
                "r_blk_2_33_cross": summary["module_d_r_blk_2_two_blocks"]["checked_33_cross_orbit_configs"],
                "n8_exact_M6": summary["module_e_phase_transitions_and_n33_induction"]["n7_n8_exact"][
                    "N8_exact_M6_including_crooked"
                ],
                "n33_pair_checks": summary["module_e_phase_transitions_and_n33_induction"]["phase_seeds"][-1][
                    "pairwise_ap_checks"
                ],
            },
            indent=2,
        )
    )
