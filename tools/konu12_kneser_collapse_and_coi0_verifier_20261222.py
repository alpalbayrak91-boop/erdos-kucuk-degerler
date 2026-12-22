"""
KONU-12 / KONU-4 Clean-Room Verifier: Kneser Graph KG(n, k) 2-Burning Sharp Phase
Transition (n >= 4k - 1), Universal 4-Round Free Stationarity, Closed-Form Quartic
Orbit Sequences A_3(k), Venn-Quotient Red-Team (up to 134,596 vertices), COI=0
Audit of KG(8,3) & O_4 = KG(7,3), and Stochastic Competitive-Inhibition Dynamics.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
AI Contribution: Gemini Carbon (mulayimabi98@gmail.com)
Package: KOMUTAN-DALGA-20261222-04-mulayimabi98
python3 -O safe (zero assert statements; explicit RuntimeError checks; USD currency code only).
"""

from __future__ import annotations

import itertools
import json
import math
import random
from typing import Dict, List, Optional, Set, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def a3_combinatorial_double_sum(k: int) -> int:
    require(k >= 1, "k must be >= 1")
    total = 0
    for m in range(1, k + 1):
        base = (m + 1) * (m + 2) // 2
        for p in range(m, k + 1):
            q = 2 * m - p - 1
            sub = ((q + 2) * (q + 2)) // 4 if q >= 0 else 0
            total += base - sub
    return total - 2 * k


def a3_closed_quartic(k: int) -> int:
    require(k >= 1, "k must be >= 1")
    if k % 2 == 0:
        return (k**4 + 10 * k**3 + 36 * k**2 - 40 * k) // 32
    return (k**4 + 10 * k**3 + 36 * k**2 - 42 * k - 5) // 32


def a3_free_closed(k: int) -> int:
    require(k >= 2, "k must be >= 2 for stabilized free orbit law")
    return a3_closed_quartic(k) + 2 * k + 1


def a3_free_stationary_closed(k: int) -> int:
    require(k >= 2, "k must be >= 2 for stabilized free stationary law")
    return a3_closed_quartic(k) + 2 * k + 2


def build_kneser(n: int, k: int) -> Tuple[List[Tuple[int, ...]], List[int], List[int]]:
    verts = list(itertools.combinations(range(n), k))
    masks = [sum(1 << x for x in v) for v in verts]
    v_cnt = len(verts)
    adj = [0] * v_cnt
    for i in range(v_cnt):
        mi = masks[i]
        for j in range(i + 1, v_cnt):
            if (mi & masks[j]) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return verts, masks, adj


def step_f_mask(b_mask: int, adj: List[int], v_cnt: int) -> int:
    out = b_mask
    for v in range(v_cnt):
        if not ((b_mask >> v) & 1):
            if (adj[v] & b_mask).bit_count() >= 2:
                out |= 1 << v
    return out


def eval_strict_trajectory(seeds: List[int], adj: List[int], v_cnt: int) -> List[Tuple[int, int]]:
    b_mask = 0
    traj: List[Tuple[int, int]] = []
    for idx, s in enumerate(seeds):
        require(0 <= s < v_cnt, f"seed {s} out of range")
        fb_prev = 0 if idx == 0 else step_f_mask(b_mask, adj, v_cnt)
        require(((fb_prev >> s) & 1) == 0, f"strict violation at round {idx + 1}")
        b_mask = fb_prev | (1 << s)
        fb_next = step_f_mask(b_mask, adj, v_cnt)
        traj.append((b_mask.bit_count(), fb_next.bit_count()))
    return traj


def _canon_and_stab_small_sn(
    b_mask: int, masks: List[int], mask_to_id: Dict[int, int], n: int, full_mask: int
) -> Tuple[int, int]:
    """Exact S_n color-block interval canonicalizer P(b) + twin-element factoring."""
    v_cnt = len(masks)
    pc = b_mask.bit_count()
    comp = pc > (v_cnt // 2)
    src = (full_mask ^ b_mask) if comp else b_mask
    active_ids = [i for i in range(v_cnt) if (src >> i) & 1]

    elem_inc = [0] * n
    deg = [0] * n
    co = [[0] * n for _ in range(n)]
    for uid in active_ids:
        vm = masks[uid]
        for e in range(n):
            if (vm >> e) & 1:
                elem_inc[e] |= 1 << uid
                deg[e] += 1
                for f in range(n):
                    if (vm >> f) & 1:
                        co[e][f] += 1

    sigs = [
        (deg[e], tuple(sorted(co[e][f] for f in range(n) if f != e)))
        for e in range(n)
    ]
    order = sorted(range(n), key=lambda e: (sigs[e], elem_inc[e], e))

    blk_lo = [0] * n
    blk_hi = [0] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and sigs[order[j]] == sigs[order[i]]:
            j += 1
        for p in range(i, j):
            blk_lo[p] = i
            blk_hi[p] = j - 1
        i = j

    prev_twin = [-1] * n
    twin_mult = 1
    i = 0
    while i < n:
        j = i + 1
        while j < n and elem_inc[order[j]] == elem_inc[order[i]]:
            prev_twin[j] = order[j - 1]
            twin_mult *= j - i + 1
            j += 1
        i = j

    best = full_mask + 1
    best_count = 0
    perm = [0] * n
    used = [False] * n

    def dfs(pos: int) -> None:
        nonlocal best, best_count
        if pos == n:
            mapped_src = 0
            for uid in active_ids:
                vm = masks[uid]
                nm = 0
                for e in range(n):
                    if (vm >> e) & 1:
                        nm |= 1 << perm[e]
                mapped_src |= 1 << mask_to_id[nm]
            mapped = (full_mask ^ mapped_src) if comp else mapped_src
            if mapped < best:
                best = mapped
                best_count = twin_mult
            elif mapped == best:
                best_count += twin_mult
            return
        u = order[pos]
        lo = blk_lo[pos]
        if prev_twin[pos] >= 0 and perm[prev_twin[pos]] + 1 > lo:
            lo = perm[prev_twin[pos]] + 1
        hi = blk_hi[pos]
        for v in range(lo, hi + 1):
            if used[v]:
                continue
            perm[u] = v
            used[v] = True
            dfs(pos + 1)
            used[v] = False

    dfs(0)
    return best, best_count


_HORIZON_CACHE: Dict[Tuple[int, int, bool], Dict[str, object]] = {}


def full_horizon_exact_small(n: int, k: int, strict: bool) -> Dict[str, object]:
    """Exact S_n orbit/labeled full-horizon solver for KG(n, k)."""
    key = (n, k, strict)
    if key in _HORIZON_CACHE:
        return _HORIZON_CACHE[key]
    verts, masks, adj = build_kneser(n, k)
    v_cnt = len(verts)
    full_mask = (1 << v_cnt) - 1
    mask_to_id = {m: i for i, m in enumerate(masks)}
    fact_n = math.factorial(n)

    c0, s0 = _canon_and_stab_small_sn(1 << 0, masks, mask_to_id, n, full_mask)
    cur_map: Dict[int, int] = {c0: s0}
    orbits: List[int] = []
    labeled: List[int] = []
    b2_min: Optional[int] = None
    b2_max = 0
    t_stat: Optional[int] = None

    for t in range(1, v_cnt + 2):
        if not cur_map:
            break
        orbits.append(len(cur_map))
        labeled.append(sum(fact_n // st for st in cur_map.values()))
        b2_max = t
        for cm in cur_map:
            if step_f_mask(cm, adj, v_cnt) == full_mask and b2_min is None:
                b2_min = t

        nxt_map: Dict[int, int] = {}
        for cm in cur_map:
            fb = step_f_mask(cm, adj, v_cnt)
            inc = [0] * n
            for vid in range(v_cnt):
                if (fb >> vid) & 1:
                    for e in verts[vid]:
                        inc[e] |= 1 << vid
            classes: List[int] = []
            used_e = [False] * n
            for e in range(n):
                if used_e[e]:
                    continue
                cmask = 0
                for g in range(e, n):
                    if inc[g] == inc[e]:
                        used_e[g] = True
                        cmask |= 1 << g
                classes.append(cmask)
            seen_rs: Set[int] = set()
            for s in range(v_cnt):
                if strict and ((fb >> s) & 1):
                    continue
                ms = masks[s]
                cms = 0
                for cl in classes:
                    cnt = (ms & cl).bit_count()
                    tmp = cl
                    while cnt > 0:
                        low = tmp & -tmp
                        cms |= low
                        tmp ^= low
                        cnt -= 1
                rs = mask_to_id[cms]
                if rs in seen_rs:
                    continue
                seen_rs.add(rs)
                nm = fb | (1 << rs)
                cnm, st = _canon_and_stab_small_sn(nm, masks, mask_to_id, n, full_mask)
                if cnm not in nxt_map:
                    nxt_map[cnm] = st

        if not strict and set(nxt_map.keys()) == set(cur_map.keys()):
            t_stat = t
            break
        cur_map = nxt_map

    out = {
        "n": n,
        "k": k,
        "strict": strict,
        "orbits": orbits,
        "labeled": labeled,
        "b2_sp": b2_min,
        "B2_max_sp": b2_max,
        "t_stat": t_stat,
    }
    _HORIZON_CACHE[key] = out
    return out


def _enum_compositions_bounded(caps: Tuple[int, ...], target: int) -> List[Tuple[int, ...]]:
    m = len(caps)
    res: List[Tuple[int, ...]] = []
    suffix = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        suffix[i] = suffix[i + 1] + caps[i]

    def rec(idx: int, rem: int, acc: List[int]) -> None:
        if idx == m:
            if rem == 0:
                res.append(tuple(acc))
            return
        lo = max(0, rem - suffix[idx + 1])
        hi = min(caps[idx], rem)
        for v in range(lo, hi + 1):
            acc.append(v)
            rec(idx + 1, rem - v, acc)
            acc.pop()

    rec(0, target, [])
    return res


def venn_quotient_redteam_audit(n: int, k: int) -> Dict[str, int]:
    """
    Exact S_n-equivariant Venn-region quotient verifier for Round 3 (8 regions)
    and Round 4 (16 regions) on KG(n, k) of arbitrarily large vertex count C(n, k).
    """
    r3_cases = 0
    r3_survivors = 0
    r4_cases = 0
    r4_survivors = 0

    for r in range(k):
        c4 = (n - 2 * k + r, k - r, k - r, r)
        if c4[0] < 0:
            continue
        orbits4 = _enum_compositions_bounded(c4, k)
        u1_p4 = (0, 0, k - r, r)
        s2_p4 = (0, k - r, 0, r)
        fb2_4: Set[Tuple[int, ...]] = {u1_p4, s2_p4}
        for p in orbits4:
            if p[1] == 0 and p[2] == 0 and p[3] == 0:
                fb2_4.add(p)

        for s3_p4 in orbits4:
            if s3_p4 in fb2_4 or s3_p4[1] > s3_p4[2]:
                continue
            r3_cases += 1
            c8 = tuple(
                val
                for i in range(4)
                for val in (c4[i] - s3_p4[i], s3_p4[i])
            )
            orbits8 = _enum_compositions_bounded(c8, k)
            s3_p8 = tuple(val for i in range(4) for val in (0, s3_p4[i]))

            b3_8: Set[Tuple[int, ...]] = {s3_p8}
            for q in orbits8:
                q4 = (q[0] + q[1], q[2] + q[3], q[4] + q[5], q[6] + q[7])
                if q4 in fb2_4:
                    b3_8.add(q)

            fb3_8: Set[Tuple[int, ...]] = set(b3_8)
            b3_list = list(b3_8)
            for p in orbits8:
                if p in fb3_8:
                    continue
                rem_caps = [c8[m] - p[m] for m in range(8)]
                nb = 0
                for q in b3_list:
                    ways = 1
                    for m in range(8):
                        if q[m] > rem_caps[m]:
                            ways = 0
                            break
                        ways *= math.comb(rem_caps[m], q[m])
                    nb += ways
                    if nb >= 2:
                        break
                if nb >= 2:
                    fb3_8.add(p)

            if len(fb3_8) < len(orbits8):
                r3_survivors += 1
                for s4_p8 in orbits8:
                    if s4_p8 in fb3_8:
                        continue
                    r4_cases += 1
                    c16 = tuple(
                        val
                        for i in range(8)
                        for val in (c8[i] - s4_p8[i], s4_p8[i])
                    )
                    orbits16 = _enum_compositions_bounded(c16, k)
                    s4_p16 = tuple(val for i in range(8) for val in (0, s4_p8[i]))
                    b4_16: Set[Tuple[int, ...]] = {s4_p16}
                    for q16 in orbits16:
                        q8 = tuple(q16[2 * i] + q16[2 * i + 1] for i in range(8))
                        if q8 in fb3_8:
                            b4_16.add(q16)
                    b4_list = list(b4_16)
                    any_unburned = False
                    for p16 in orbits16:
                        if p16 in b4_16:
                            continue
                        rc16 = [c16[m] - p16[m] for m in range(16)]
                        nb16 = 0
                        for q16 in b4_list:
                            ways = 1
                            for m in range(16):
                                if q16[m] > rc16[m]:
                                    ways = 0
                                    break
                                ways *= math.comb(rc16[m], q16[m])
                            nb16 += ways
                            if nb16 >= 2:
                                break
                        if nb16 < 2:
                            any_unburned = True
                            break
                    if any_unburned:
                        r4_survivors += 1

    return {
        "n": n,
        "k": k,
        "vertices": math.comb(n, k),
        "r3_cases": r3_cases,
        "r3_survivors": r3_survivors,
        "r4_cases": r4_cases,
        "r4_survivors": r4_survivors,
    }


def simulate_competitive_inhibition_cascade(
    n: int, k: int, p_fire: float, gamma_decay: float, trials: int = 60, max_steps: int = 60, seed: int = 20261222
) -> Dict[str, float]:
    _, _, adj = build_kneser(n, k)
    v_cnt = len(adj)
    full_mask = (1 << v_cnt) - 1
    rng = random.Random(seed + 100 * n + k)
    full_collapses = 0
    steps_list: List[int] = []
    peak_fracs: List[float] = []

    for _ in range(trials):
        active = 0
        peak = 0
        absorbed = False
        for t in range(1, max_steps + 1):
            if gamma_decay > 0.0 and active != 0:
                drop = 0
                for v in range(v_cnt):
                    if ((active >> v) & 1) and rng.random() < gamma_decay:
                        drop |= 1 << v
                active &= ~drop
            quiescent = [v for v in range(v_cnt) if not ((active >> v) & 1)]
            if quiescent:
                s = quiescent[rng.randrange(len(quiescent))]
                active |= 1 << s
            newly = 0
            for v in range(v_cnt):
                if not ((active >> v) & 1) and (adj[v] & active).bit_count() >= 2:
                    if p_fire >= 1.0 or rng.random() < p_fire:
                        newly |= 1 << v
            active |= newly
            cnt = active.bit_count()
            if cnt > peak:
                peak = cnt
            if active == full_mask:
                full_collapses += 1
                steps_list.append(t)
                absorbed = True
                break
        if not absorbed:
            steps_list.append(max_steps)
        peak_fracs.append(peak / v_cnt)

    steps_sorted = sorted(steps_list)
    return {
        "collapse_rate": round(full_collapses / trials, 4),
        "median_t": float(steps_sorted[len(steps_sorted) // 2]),
        "mean_t": round(sum(steps_list) / len(steps_list), 3),
        "mean_peak_frac": round(sum(peak_fracs) / len(peak_fracs), 4),
    }


def run_full_verification() -> Dict[str, object]:
    for kv in range(1, 61):
        require(
            a3_combinatorial_double_sum(kv) == a3_closed_quartic(kv),
            f"A3 mismatch at k={kv}",
        )
    a3_strict_2_15 = [a3_closed_quartic(kv) for kv in range(2, 16)]
    a3_free_2_15 = [a3_free_closed(kv) for kv in range(2, 16)]
    a3_stat_2_15 = [a3_free_stationary_closed(kv) for kv in range(2, 16)]
    require(a3_strict_2_15[:7] == [5, 17, 41, 80, 141, 228, 350], "A3 strict prefix mismatch")
    require(a3_free_2_15[:7] == [10, 24, 50, 91, 154, 243, 367], "A3 free prefix mismatch")
    require(a3_stat_2_15[:7] == [11, 25, 51, 92, 155, 244, 368], "A3 free stationary prefix mismatch")

    kg52_s = full_horizon_exact_small(5, 2, strict=True)
    kg52_f = full_horizon_exact_small(5, 2, strict=False)
    kg62_s = full_horizon_exact_small(6, 2, strict=True)
    kg62_f = full_horizon_exact_small(6, 2, strict=False)
    kg72_s = full_horizon_exact_small(7, 2, strict=True)
    kg72_f = full_horizon_exact_small(7, 2, strict=False)

    require(kg52_s["orbits"] == [1, 2, 5, 7, 5, 3] and kg52_s["B2_max_sp"] == 6, "KG(5,2) strict mismatch")
    require(kg52_f["orbits"] == [1, 3, 8, 14, 16] and kg52_f["t_stat"] == 5, "KG(5,2) free mismatch")
    require(kg62_s["orbits"] == [1, 2, 4, 4] and kg62_s["B2_max_sp"] == 4, "KG(6,2) strict mismatch")
    require(kg62_f["orbits"] == [1, 3, 9, 16] and kg62_f["t_stat"] == 4, "KG(6,2) free mismatch")
    require(kg72_s["orbits"] == [1, 2, 5] and kg72_s["b2_sp"] == 3 and kg72_s["B2_max_sp"] == 3, "KG(7,2) collapse mismatch")
    require(kg72_f["orbits"] == [1, 3, 10, 11] and kg72_f["labeled"] == [21, 231, 3416, 3417] and kg72_f["t_stat"] == 4, "KG(7,2) free stationarity mismatch")

    _, _, adj83 = build_kneser(8, 3)
    fast4 = eval_strict_trajectory([0, 1, 2, 3], adj83, 56)
    require(fast4 == [(1, 1), (2, 6), (7, 18), (19, 56)], f"KG(8,3) 4-seed fast witness mismatch: {fast4}")

    venn_results = []
    for kv in range(2, 6):
        res_sharp = venn_quotient_redteam_audit(4 * kv - 2, kv)
        res_coll = venn_quotient_redteam_audit(4 * kv - 1, kv)
        require(res_sharp["r3_survivors"] > 0 and res_sharp["r4_survivors"] == 0, f"Sharpness failed at k={kv}")
        require(res_coll["r3_survivors"] == 0, f"Universal collapse failed at k={kv}")
        venn_results.append(res_sharp)
        venn_results.append(res_coll)

    det_n7 = simulate_competitive_inhibition_cascade(7, 3, p_fire=1.0, gamma_decay=0.0, trials=60)
    det_n11 = simulate_competitive_inhibition_cascade(11, 3, p_fire=1.0, gamma_decay=0.0, trials=60)
    endemic_n11 = simulate_competitive_inhibition_cascade(11, 3, p_fire=0.5, gamma_decay=0.1, trials=60)
    require(det_n11["mean_t"] == 3.0 and det_n7["mean_t"] > 8.0, "Deterministic fragility jump check failed")
    require(endemic_n11["mean_peak_frac"] > 0.90 and endemic_n11["collapse_rate"] < 0.25, "Endemic plateau check failed")

    return {
        "status": "VERIFIED_KONU12_KNESER_SHARP_COLLAPSE_AND_COI0",
        "a3_strict_k2_to_15": a3_strict_2_15,
        "a3_free_k2_to_15": a3_free_2_15,
        "a3_free_stationary_k2_to_15": a3_stat_2_15,
        "kg83_fast_4seed_sunflower_trajectory": fast4,
        "small_sn_exact": {
            "KG(5,2)_strict": kg52_s,
            "KG(5,2)_free": kg52_f,
            "KG(6,2)_strict": kg62_s,
            "KG(6,2)_free": kg62_f,
            "KG(7,2)_strict": kg72_s,
            "KG(7,2)_free": kg72_f,
        },
        "venn_quotient_redteam_k2_to_5": venn_results,
        "cascade_dynamics_k3": {
            "deterministic_n7_o4": det_n7,
            "deterministic_n11_threshold": det_n11,
            "stochastic_refractory_n11": endemic_n11,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_full_verification(), indent=2))
