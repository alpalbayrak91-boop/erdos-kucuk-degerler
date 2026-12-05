"""COI=0 independent exact verifier for Erdos #272 c >= 4 avoider sequence M_4(5..30)
using two solver families distinct from HiGHS/Z3:
  1. PySAT RC2 Exact MaxSAT (WCNF Boolean optimization)
  2. OR-Tools CP-SAT (Constraint Programming / SAT hybrid)
plus exhaustive raw IsArithInterSet pairwise-AP witness reconstruction.
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from itertools import combinations
from typing import Sequence

try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except Exception:
    HAS_ORTOOLS = False

try:
    from pysat.examples.rc2 import RC2
    from pysat.formula import WCNF
    HAS_PYSAT = True
except Exception:
    HAS_PYSAT = False


def is_bad_pair(u: int, v: int) -> bool:
    return u != 0 and v != 0 and u != v and (u + v != 0) and (2 * u != v) and (2 * v != u)


def is_ap_sorted(arr: Sequence[int]) -> bool:
    k = len(arr)
    if k == 0:
        return False
    if k <= 2:
        return True
    d = arr[1] - arr[0]
    if d <= 0:
        return False
    for i in range(2, k):
        if arr[i] - arr[i - 1] != d:
            return False
    return True


def is_spanned(s_set: set[int], u: int, v: int) -> bool:
    g = math.gcd(abs(u), abs(v))
    lo, hi = min(0, u, v), max(0, u, v)
    for tau in range(1, g + 1):
        if g % tau != 0:
            continue
        x = lo
        ok = True
        while x <= hi:
            if x not in s_set:
                ok = False
                break
            x += tau
        if ok:
            return True
    return False


def generate_candidates(n: int, z: int, cz: Sequence[int]):
    cz_set = set(cz)
    qz = sorted(x - z for x in range(1, n + 1) if x != z and (x - z) not in cz_set)
    c_sz = len(cz_set)
    if not qz:
        return 0, [], [], {}
    base_score = len(qz) + (math.comb(n - 1, 2) - math.comb(c_sz, 2))
    qz_set = set(qz)

    aps = []
    for i in range(len(qz)):
        aps.append([qz[i]])
        for j in range(i + 1, len(qz)):
            d = qz[j] - qz[i]
            cur = [qz[i], qz[j]]
            aps.append(list(cur))
            nxt = qz[j] + d
            while nxt in qz_set:
                cur.append(nxt)
                aps.append(list(cur))
                nxt += d

    cz_list = sorted(cz_set)
    seen = set()
    kept_sets = []
    kept_bps = []
    pair_id = {}
    for ap in aps:
        min_sc = max(0, 3 - len(ap))
        for cm in range(1 << c_sz):
            if cm.bit_count() < min_sc:
                continue
            sub_c = [cz_list[b] for b in range(c_sz) if (cm >> b) & 1]
            s = tuple(sorted([0] + ap + sub_c))
            if s in seen:
                continue
            seen.add(s)
            s_set = set(s)
            els = [x for x in s if x != 0]
            ok = True
            bps = []
            for i in range(len(els)):
                u = els[i]
                for j in range(i + 1, len(els)):
                    v = els[j]
                    if u in cz_set and v in cz_set:
                        continue
                    if is_bad_pair(u, v):
                        if not is_spanned(s_set, u, v):
                            ok = False
                            break
                        bps.append((u, v))
                if not ok:
                    break
            if ok:
                bp_ids = []
                for pr in bps:
                    pid = pair_id.get(pr)
                    if pid is None:
                        pid = len(pair_id)
                        pair_id[pr] = pid
                    bp_ids.append(pid)
                kept_sets.append(s)
                kept_bps.append(bp_ids)
    return base_score, kept_sets, kept_bps, pair_id


def solve_pysat_rc2(n: int, z: int, cz: Sequence[int]) -> tuple[int, list[tuple[int, ...]]]:
    if not HAS_PYSAT:
        raise RuntimeError("python-sat (pysat) is not installed")
    base_score, kept_sets, kept_bps, pair_id = generate_candidates(n, z, cz)
    m = len(kept_sets)
    if m == 0:
        return base_score, []
    num_bp = len(pair_id)
    wcnf = WCNF()
    for i in range(m):
        wcnf.append([i + 1], weight=1)
        for pid in kept_bps[i]:
            wcnf.append([-(i + 1), m + pid + 1])
    for pid in range(num_bp):
        wcnf.append([-(m + pid + 1)], weight=1)
    set_objs = [set(s) for s in kept_sets]
    for i in range(m):
        si = set_objs[i]
        for j in range(i + 1, m):
            inter = sorted(si.intersection(set_objs[j]))
            if len(inter) > 2 and not is_ap_sorted(inter):
                wcnf.append([-(i + 1), -(j + 1)])
    with RC2(wcnf) as rc2:
        model = rc2.compute()
        cost = rc2.cost
    gain = m - cost
    chosen = [kept_sets[i] for i in range(m) if model[i] > 0]
    return base_score + gain, chosen


def solve_cpsat(n: int, z: int, cz: Sequence[int]) -> tuple[int, list[tuple[int, ...]]]:
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is not installed")
    base_score, kept_sets, kept_bps, pair_id = generate_candidates(n, z, cz)
    m = len(kept_sets)
    if m == 0:
        return base_score, []
    num_bp = len(pair_id)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    y = [model.NewBoolVar(f"y_{p}") for p in range(num_bp)]
    for i, bps in enumerate(kept_bps):
        for pid in bps:
            model.Add(x[i] <= y[pid])
    set_objs = [set(s) for s in kept_sets]
    for i in range(m):
        si = set_objs[i]
        for j in range(i + 1, m):
            inter = sorted(si.intersection(set_objs[j]))
            if len(inter) > 2 and not is_ap_sorted(inter):
                model.Add(x[i] + x[j] <= 1)
    model.Maximize(sum(x) - sum(y))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    status = solver.Solve(model)
    assert status == cp_model.OPTIMAL
    gain = int(round(solver.ObjectiveValue()))
    chosen = [kept_sets[i] for i in range(m) if solver.Value(x[i]) == 1]
    return base_score + gain, chosen


def enumerate_survivors(n: int, min_c: int, max_loss: int) -> list[tuple[int, tuple[int, ...]]]:
    out = []
    for z in range(1, (n + 1) // 2 + 1):
        max_d = min(z - 1, n - z) // 2
        if max_d + max_loss < min_c:
            continue
        i_list = [x - z for x in range(1, n + 1) if x != z]
        idx_map = {v: idx for idx, v in enumerate(i_list)}
        m_i = len(i_list)
        w_masks = []
        for d in range(1, max_d + 1):
            wm = 0
            for val in (-2 * d, -d, d, 2 * d):
                if val in idx_map:
                    wm |= 1 << idx_map[val]
            w_masks.append(wm)
        good_adj = [0] * m_i
        for a in range(m_i):
            u = i_list[a]
            for b in range(a + 1, m_i):
                v = i_list[b]
                if u + v == 0 or 2 * u == v or 2 * v == u:
                    good_adj[a] |= 1 << b
                    good_adj[b] |= 1 << a
        max_gp = max_loss + max_d - min_c
        in_w_all = 0
        for wm in w_masks:
            in_w_all |= wm
        in_w_indices = [idx for idx in range(m_i) if (in_w_all >> idx) & 1]
        out_w_indices = [idx for idx in range(m_i) if not ((in_w_all >> idx) & 1)]
        k_in = len(in_w_indices)
        in_w_good = [0] * k_in
        for a in range(k_in):
            ia = in_w_indices[a]
            for b in range(a + 1, k_in):
                ib = in_w_indices[b]
                if (good_adj[ia] >> ib) & 1:
                    in_w_good[a] |= 1 << b
                    in_w_good[b] |= 1 << a
        w_masks_in = []
        for wm in w_masks:
            m2 = 0
            for a, ia in enumerate(in_w_indices):
                if (wm >> ia) & 1:
                    m2 |= 1 << a
            w_masks_in.append(m2)
        suf_mask = [0] * (k_in + 1)
        for a in range(k_in - 1, -1, -1):
            suf_mask[a] = suf_mask[a + 1] | (1 << a)

        def dfs(pos: int, mask: int, c_in: int, gp_in: int):
            if gp_in > max_gp or c_in > max_d + max_loss:
                return
            if pos == k_in:
                dcand = sum(1 for wm in w_masks_in if (mask & wm).bit_count() >= 2)
                loss_in = (c_in - dcand) + gp_in
                if loss_in > max_loss:
                    return
                max_t = max_loss - loss_in
                min_t = max(0, min_c - c_in)
                if min_t > max_t:
                    return
                full_in_mask = 0
                in_vals = []
                for a in range(k_in):
                    if (mask >> a) & 1:
                        ia = in_w_indices[a]
                        full_in_mask |= 1 << ia
                        in_vals.append(i_list[ia])
                for t in range(min_t, min(max_t, len(out_w_indices)) + 1):
                    if t == 0:
                        out.append((z, tuple(sorted(in_vals))))
                    else:
                        for comb in combinations(out_w_indices, t):
                            extra_gp = 0
                            cmask = full_in_mask
                            for oi in comb:
                                extra_gp += (good_adj[oi] & cmask).bit_count()
                                cmask |= 1 << oi
                            if loss_in + t + extra_gp <= max_loss:
                                vals_full = sorted(in_vals + [i_list[oi] for oi in comb])
                                out.append((z, tuple(vals_full)))
                return
            rem_possible_dcand = sum(
                1 for wm in w_masks_in if ((mask | suf_mask[pos]) & wm).bit_count() >= 2
            )
            if max(min_c, c_in) - rem_possible_dcand + gp_in > max_loss:
                return
            new_gp = gp_in + (in_w_good[pos] & mask).bit_count()
            if new_gp <= max_gp and c_in + 1 <= max_d + max_loss:
                dfs(pos + 1, mask | (1 << pos), c_in + 1, new_gp)
            dfs(pos + 1, mask, c_in, gp_in)

        dfs(0, 0, 0, 0)
    return out


def verify_raw_family(n: int, z: int, cz: Sequence[int], chosen_z_shifted: Sequence[Sequence[int]]) -> int:
    cz_set = set(cz)
    q_list = sorted(x for x in range(1, n + 1) if x != z and (x - z) not in cz_set)
    q_set = set(q_list)
    family = [tuple(sorted((z, q))) for q in q_list]
    killed = set()
    for s in chosen_z_shifted:
        els = [x for x in s if x != 0]
        for i in range(len(els)):
            for j in range(i + 1, len(els)):
                u, v = els[i], els[j]
                if u in cz_set and v in cz_set:
                    continue
                if is_bad_pair(u, v):
                    killed.add((min(u, v), max(u, v)))
    non_z = [x - z for x in range(1, n + 1) if x != z]
    for i in range(len(non_z)):
        for j in range(i + 1, len(non_z)):
            u, v = non_z[i], non_z[j]
            if u in cz_set and v in cz_set:
                continue
            if (u, v) in killed:
                continue
            family.append(tuple(sorted((z, z + u, z + v))))
    for s in chosen_z_shifted:
        family.append(tuple(sorted(z + x for x in s)))
    assert len(family) == len(set(family))
    for s in family:
        assert all(1 <= x <= n for x in s) and z in s
        sq = sorted(x for x in s if x in q_set)
        assert is_ap_sorted(sq)
    sets_g = [set(s) for s in family]
    for i in range(len(sets_g)):
        si = sets_g[i]
        for j in range(i + 1, len(sets_g)):
            inter = sorted(si.intersection(sets_g[j]))
            assert is_ap_sorted(inter)
    return len(family)
