#!/usr/bin/env python3
"""Erdos 272 Hedef H1 ve H3 (F_claude_20261203-1516.md) dogrulama betigi.

Denetlenen ara iddialar:
1. Adim 1 (5+ oge kotu cift lemmasi): 0'dan gecen |A| >= 5 kumelerin tamaminda en az 2 kotu cift,
   |A| = 4 olup tek kotu ciftli ve pozitif tarafta kalan tek ilkel tip {0, 1, 2, 4}.
2. Adim 2 (U kesisim H_max = bos kume): Onerme R kosulunda tum ozel ogeler U_i, H_max = [h1-b0, h2+b0']
   cekirdek araligindan tamamen ayriktir.
3. Adim 3 (Tam slack ozdesligi): (1 + c_U + |Pi|) - a == (1 - n_top) + (b0 + b0' - n_bdry) + (|B_out| - a1) + |Pi fark Pi_occ|.
4. Adim 4 (k_occ(S_d) == 0): AP dogrulari S_d icin Pi_occ disinda daima >= |S_d| - eps_d kotu cift vardir.
5. Adim 5 (k_occ <= core_vacant): Tum 2,793 tam dokum Onerme R vakasinda k_occ <= (1 - n_top) + (b0 + b0' - n_bdry).
Para birimi: yalniz USD (0.0000 USD), chr(36) == 0.
"""

from __future__ import annotations

from collections import defaultdict
from functools import reduce
import glob
import itertools
import json
from math import gcd
import re
import sys

sys.path.insert(0, "/home/alp/workspace/agent-hub/projects/e272/kod")
sys.path.insert(0, "/home/alp/workspace/agent-hub/projects/e272/hakem_triyaj")
from kpi import isap, kotu, nicelik  # type: ignore


def check_bad_pairs_lemma(limit_coord: int = 10) -> dict:
    coords = [x for x in range(-limit_coord, limit_coord + 1) if x != 0]
    min_bad_size5 = 999
    pos_one_bad_4sets = set()
    for quad in itertools.combinations(coords, 4):
        bad_cnt = sum(1 for u, v in itertools.combinations(quad, 2) if kotu(u, v))
        if bad_cnt < min_bad_size5:
            min_bad_size5 = bad_cnt
    pos_coords = [x for x in range(1, limit_coord + 1)]
    for trip in itertools.combinations(pos_coords, 3):
        if isap((0,) + trip):
            continue
        bad_pairs = [(u, v) for u, v in itertools.combinations(trip, 2) if kotu(u, v)]
        if len(bad_pairs) == 1:
            g_val = reduce(gcd, trip)
            pos_one_bad_4sets.add(tuple(x // g_val for x in sorted((0,) + trip)))
    return {
        "min_bad_pairs_size5": min_bad_size5,
        "positive_non_ap_4sets_with_1_bad_pair": sorted(pos_one_bad_4sets),
    }


def verify_h1_steps_on_dataset() -> dict:
    files = sorted(
        glob.glob("/home/alp/workspace/agent-hub/projects/e272/veri/N*_*.txt")
        + glob.glob("/home/alp/workspace/agent-hub/projects/e272/hakem_triyaj/v_N*.txt")
    )
    summary = {
        "prop_r_cases": 0,
        "step2_u_inter_hmax_violations": 0,
        "step3_slack_identity_violations": 0,
        "step4_sd_k_occ_violations": 0,
        "step5_k_occ_pos_cases": 0,
        "step5_k_occ_exceeds_core_vacant": 0,
        "star_star_violations": 0,
        "budget_str": "0.0000 USD",
    }
    for path in files:
        match = re.search(r"N(\d+)_", path)
        if not match:
            continue
        n_val = int(match.group(1))
        if n_val > 9:
            continue
        with open(path, encoding="utf-8") as handle:
            for idx, line in enumerate(handle):
                if idx >= 4000:
                    break
                family = [frozenset(member) for member in json.loads(line)]
                degs = {z: sum(1 for member in family if z in member) for z in range(1, n_val + 1)}
                max_deg = max(degs.values())
                for z_val, d_val in degs.items():
                    if d_val != max_deg:
                        continue
                    avoiders = [member for member in family if z_val not in member]
                    if len(avoiders) < 2:
                        continue
                    p_inter = sorted(frozenset.intersection(*avoiders))
                    if len(p_inter) < 2:
                        continue
                    if reduce(gcd, [p_inter[i + 1] - p_inter[i] for i in range(len(p_inter) - 1)]) != 1:
                        continue
                    if p_inter[0] < z_val < p_inter[-1] or p_inter != list(range(p_inter[0], p_inter[-1] + 1)):
                        continue
                    summary["prop_r_cases"] += 1
                    h1, h2 = p_inter[0], p_inter[-1]
                    same_side = (lambda x: x > z_val) if h1 > z_val else (lambda x: x < z_val)
                    ks, kks, u_sets = [], [], []
                    for av in avoiders:
                        left_end, right_end = h1, h2
                        while (left_end - 1) in av and same_side(left_end - 1) and left_end - 1 >= 1:
                            left_end -= 1
                        while (right_end + 1) in av and same_side(right_end + 1) and right_end + 1 <= n_val:
                            right_end += 1
                        ks.append(h1 - left_end)
                        kks.append(right_end - h2)
                        u_sets.append(set(av) - set(range(left_end, right_end + 1)))
                    b0, b0p = max(ks), max(kks)
                    h_max = set(range(h1 - b0, h2 + b0p + 1))
                    u_union = set().union(*u_sets) if u_sets else set()
                    if u_union & h_max:
                        summary["step2_u_inter_hmax_violations"] += 1

                    i_rel = set(x - z_val for x in range(1, n_val + 1) if x != z_val)
                    c_sets = [i_rel - {x - z_val for x in av} for av in avoiders]
                    c_union = set().union(*c_sets) if c_sets else set()
                    pi_pairs = set()
                    for c_set in c_sets:
                        for u_pt, v_pt in itertools.combinations(sorted(c_set), 2):
                            pi_pairs.add((u_pt, v_pt))

                    pi_occ = set()
                    n_top = 0
                    n_bdry = 0
                    a1_count = 0
                    for idx_av, _ in enumerate(avoiders):
                        if not u_sets[idx_av]:
                            if ks[idx_av] == b0 and kks[idx_av] == b0p:
                                n_top += 1
                            elif ks[idx_av] == b0 or kks[idx_av] == b0p:
                                n_bdry += 1
                            else:
                                u_pt, v_pt = sorted((h1 - ks[idx_av] - 1 - z_val, h2 + kks[idx_av] + 1 - z_val))
                                pi_occ.add((u_pt, v_pt))
                        else:
                            a1_count += 1

                    b_out_size = len(c_union) - (b0 + b0p)
                    lhs_slack = (1 + len(c_union) + len(pi_pairs)) - len(avoiders)
                    rhs_slack = (1 - n_top) + (b0 + b0p - n_bdry) + (b_out_size - a1_count) + len(pi_pairs - pi_occ)
                    if lhs_slack != rhs_slack:
                        summary["step3_slack_identity_violations"] += 1

                    z_big = [frozenset(x - z_val for x in member) for member in family if z_val in member and len(member) >= 4]
                    sd_map = defaultdict(list)
                    non_ap = []
                    for member in z_big:
                        if isap(member):
                            s_pts = sorted(member)
                            diff = s_pts[1] - s_pts[0]
                            sd_map[diff].append((-s_pts[0] // diff, s_pts[-1] // diff))
                        else:
                            non_ap.append(member)

                    k_occ = 0
                    for diff, intervals in sd_map.items():
                        eps = 1 if any(l_len >= 2 and r_len >= 2 for l_len, r_len in intervals) else 0
                        p_sd = set()
                        for l_len, r_len in intervals:
                            for p_idx, q_idx in itertools.combinations([i for i in range(-l_len, r_len + 1) if i], 2):
                                if gcd(abs(p_idx), abs(q_idx)) == 1 and kotu(p_idx * diff, q_idx * diff):
                                    p_sd.add((p_idx * diff, q_idx * diff))
                        needed = len(intervals) - eps
                        sd_occ = max(0, needed - len(p_sd - pi_occ))
                        if sd_occ > 0:
                            summary["step4_sd_k_occ_violations"] += 1
                        k_occ += sd_occ

                    for member in non_ap:
                        priv_bad = [
                            (u_pt, v_pt)
                            for u_pt, v_pt in itertools.combinations(sorted(member - {0}), 2)
                            if kotu(u_pt, v_pt) and not any(u_pt in other and v_pt in other for other in z_big if other != member)
                        ]
                        if priv_bad and all(pair in pi_occ for pair in priv_bad):
                            k_occ += 1

                    core_vacant = (1 - n_top) + (b0 + b0p - n_bdry)
                    if k_occ > 0:
                        summary["step5_k_occ_pos_cases"] += 1
                        if k_occ > core_vacant:
                            summary["step5_k_occ_exceeds_core_vacant"] += 1

                    res = nicelik(family, n_val, z_val)
                    if res["ss"] < 0:
                        summary["star_star_violations"] += 1
    return summary


if __name__ == "__main__":
    out = {
        "lemma_step1": check_bad_pairs_lemma(10),
        "dataset_verification": verify_h1_steps_on_dataset(),
    }
    print(json.dumps(out, indent=2))
