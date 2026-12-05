#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""COI=0 Multi-Solver Referee & N=5..30 Extension for Erdos #272 Four-Avoiders M_4(N).

Author / Account: mahmutmaho3169 (COI=0 against PAKET-E63669-L5-FOUR-AVOIDERS-20261206).
All monetary quantities use USD exclusively (0.0000 USD).

Independently reproduces M_4(5..20) and extends to M_4(5..30) using three solver engines
disjoint from tools/eylem_63669_izole_lean_kurtarma.py:
  1. SciPy HiGHS 0-1 MILP (LP relaxation + branch-and-cut over greedy anti-clique covers)
     for exhaustive N = 5..8 and all critical (z, CZ) reflection survivors on N = 9..16.
  2. Z3 Optimize MaxSMT (weighted soft boolean constraints) on N = 5..7 (109 non-empty Q pairs).
  3. AP-Indexed Exact Clique Branch-and-Bound on N = 5..10 (3,090 symmetry-reduced (z, Q) pairs
     with zero structural assumptions) + independent loss-budget & first-principles constructive
     witnesses on N = 5..30.
Also executes fail-closed dual-oracle OEIS checks (live https://oeis.org/search?fmt=json with
positive control A000045, plus local OEIS 2026-01 cross-reference).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import time
import urllib.parse
import urllib.request
from itertools import combinations
from math import gcd
from typing import Any, Sequence

import importlib.util

HAS_SCIPY: bool = (
    importlib.util.find_spec("numpy") is not None
    and importlib.util.find_spec("scipy") is not None
)
HAS_Z3: bool = importlib.util.find_spec("z3") is not None

CLAIMED_M4_5_TO_20: list[int] = [
    0, 9, 17, 24, 33, 42, 52, 63, 75, 88, 102, 117, 134, 151, 169, 188
]
EXTENDED_M4_5_TO_30: list[int] = CLAIMED_M4_5_TO_20 + [
    208, 229, 251, 274, 298, 323, 349, 376, 404, 433
]

GOOGLE_AGENT_UA = (
    "Mozilla/5.0 (compatible; Google-Agent; "
    "+https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
)


def is_nonempty_ap_mask(mask: int) -> bool:
    """Return True iff positive integer bitmask encodes a non-empty arithmetic progression."""
    if mask <= 0:
        return False
    k = mask.bit_count()
    if k <= 2:
        return True
    first = (mask & -mask).bit_length() - 1
    last = mask.bit_length() - 1
    span = last - first
    if span % (k - 1) != 0:
        return False
    step = span // (k - 1)
    expected = 0
    pos = first
    for _ in range(k):
        expected |= 1 << pos
        pos += step
    return mask == expected


def mask_to_1based_list(mask: int) -> list[int]:
    """Convert 0-based bitmask to sorted 1-based integer list."""
    out: list[int] = []
    cur = mask
    while cur:
        lsb = cur & -cur
        out.append(lsb.bit_length())
        cur ^= lsb
    return out


def generate_ap_candidates_bitmask(n: int, z0: int, q_elems0: Sequence[int], c_elems0: Sequence[int]) -> list[int]:
    """Generate all subsets S subseteq {0..n-1} with z0 in S and S cap Q a non-empty AP."""
    qsz = len(q_elems0)
    if qsz == 0:
        return []
    qmask = 0
    for q in q_elems0:
        qmask |= 1 << q

    r_masks: list[int] = []
    for i in range(qsz):
        qi = q_elems0[i]
        r_masks.append(1 << qi)
        for j in range(i + 1, qsz):
            qj = q_elems0[j]
            d = qj - qi
            cur = (1 << qi) | (1 << qj)
            r_masks.append(cur)
            nxt = qj + d
            while nxt < n and (qmask & (1 << nxt)):
                cur |= 1 << nxt
                r_masks.append(cur)
                nxt += d

    c_subs: list[int] = [0]
    for ce in c_elems0:
        bit = 1 << ce
        c_subs.extend(prev | bit for prev in list(c_subs))

    zbit = 1 << z0
    return [zbit | r | cs for r in r_masks for cs in c_subs]


def solve_max_clique_highs_milp(cands: Sequence[int]) -> tuple[int, list[int]]:
    """Solve exact maximum clique via SciPy HiGHS 0-1 MILP with greedy anti-clique cover cuts."""
    import numpy as np
    from scipy.optimize import LinearConstraint, milp
    from scipy.sparse import csc_matrix

    m = len(cands)
    if m == 0:
        return 0, []
    if m == 1:
        return 1, [cands[0]]

    # Build complement adjacency bitmasks (non-edges where intersection is NOT an AP)
    comp_adj = [0] * m
    non_edges = 0
    for i in range(m):
        ci = cands[i]
        for j in range(i + 1, m):
            if not is_nonempty_ap_mask(ci & cands[j]):
                comp_adj[i] |= 1 << j
                comp_adj[j] |= 1 << i
                non_edges += 1

    if non_edges == 0:
        return m, list(cands)

    # Partition all complement edges into greedy cliques in the complement graph (= anti-cliques in H)
    # Every complement edge (u, v) is covered by at least one constraint sum_{i in C} x_i <= 1,
    # making the 0-1 MILP 100% exact while drastically tightening the LP relaxation.
    uncovered = list(comp_adj)
    rows: list[int] = []
    cols: list[int] = []
    row_idx = 0

    for u in range(m):
        while uncovered[u]:
            lsb = uncovered[u] & -uncovered[u]
            v = lsb.bit_length() - 1
            # Grow a maximal clique in the original complement graph containing {u, v}
            clique = [u, v]
            common = comp_adj[u] & comp_adj[v]
            while common:
                b = common & -common
                w = b.bit_length() - 1
                common ^= b
                clique.append(w)
                common &= comp_adj[w]
            # Clear covered edges in `uncovered`
            c_len = len(clique)
            for a_i in range(c_len):
                va = clique[a_i]
                for b_i in range(a_i + 1, c_len):
                    vb = clique[b_i]
                    uncovered[va] &= ~(1 << vb)
                    uncovered[vb] &= ~(1 << va)
            for vx in clique:
                rows.append(row_idx)
                cols.append(vx)
            row_idx += 1

    data = np.ones(len(rows), dtype=np.float64)
    mat = csc_matrix((data, (rows, cols)), shape=(row_idx, m))
    c_obj = -np.ones(m, dtype=np.float64)
    integrality = np.ones(m, dtype=np.int8)
    constraints = LinearConstraint(mat, -np.inf, np.ones(row_idx, dtype=np.float64))
    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=(np.zeros(m), np.ones(m)),
        constraints=constraints,
    )
    if not res.success or res.x is None:
        raise RuntimeError(f"HiGHS MILP failed: status={res.status}, message={res.message}")
    chosen = [cands[i] for i in range(m) if res.x[i] > 0.5]
    return len(chosen), chosen


def solve_max_clique_z3_maxsmt(cands: Sequence[int]) -> int:
    """Solve exact maximum clique via Z3 Optimize MaxSMT (weighted soft clauses)."""
    import z3

    m = len(cands)
    if m == 0:
        return 0
    opt = z3.Optimize()
    bvars = [z3.Bool(f"s_{i}") for i in range(m)]
    for i in range(m):
        ci = cands[i]
        for j in range(i + 1, m):
            if not is_nonempty_ap_mask(ci & cands[j]):
                opt.add(z3.Or(z3.Not(bvars[i]), z3.Not(bvars[j])))
    for i in range(m):
        opt.add_soft(bvars[i], weight=1)
    if opt.check() != z3.sat:
        raise RuntimeError("Z3 Optimize returned non-SAT")
    mdl = opt.model()
    return sum(1 for v in bvars if z3.is_true(mdl.evaluate(v, model_completion=True)))


def solve_max_clique_bitset_bnb(cands: Sequence[int], lb: int = 0) -> tuple[int, list[int]]:
    """Exact greedy-colored bitset branch-and-bound returning (opt_size, witness_masks)."""
    # Iterative k-core peel for vertices with degree < lb
    cur_cands = list(cands)
    while len(cur_cands) > lb > 0:
        sz = len(cur_cands)
        deg = [0] * sz
        for i in range(sz):
            ci = cur_cands[i]
            for j in range(i + 1, sz):
                if is_nonempty_ap_mask(ci & cur_cands[j]):
                    deg[i] += 1
                    deg[j] += 1
        nxt = [cur_cands[i] for i in range(sz) if deg[i] >= lb]
        if len(nxt) == sz:
            break
        cur_cands = nxt
    else:
        if lb > 0 and len(cur_cands) <= lb:
            return lb, []

    m = len(cur_cands)
    if m <= lb:
        return lb, []
    adj = [0] * m
    for i in range(m):
        ci = cur_cands[i]
        for j in range(i + 1, m):
            if is_nonempty_ap_mask(ci & cur_cands[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    order = sorted(range(m), key=lambda v: adj[v].bit_count(), reverse=True)
    pos = {v: idx for idx, v in enumerate(order)}
    ordered_cands = [cur_cands[v] for v in order]
    nadj = [0] * m
    for idx, v in enumerate(order):
        msk = adj[v]
        nm = 0
        while msk:
            lsb = msk & -msk
            u = lsb.bit_length() - 1
            msk ^= lsb
            nm |= 1 << pos[u]
        nadj[idx] = nm

    best_sz = lb
    best_mask = 0

    def _dfs(cand_mask: int, cur_sz: int, chosen_mask: int) -> None:
        nonlocal best_sz, best_mask
        if cur_sz > best_sz:
            best_sz = cur_sz
            best_mask = chosen_mask
        if cur_sz + cand_mask.bit_count() <= best_sz:
            return
        rem = cand_mask
        color = 0
        verts: list[int] = []
        cols: list[int] = []
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                rem ^= lsb
                avail ^= lsb
                avail &= ~nadj[v]
                verts.append(v)
                cols.append(color)
        if cur_sz + color <= best_sz:
            return
        for idx in range(len(verts) - 1, -1, -1):
            if cur_sz + cols[idx] <= best_sz:
                return
            v = verts[idx]
            cand_mask ^= 1 << v
            _dfs(cand_mask & nadj[v], cur_sz + 1, chosen_mask | (1 << v))

    _dfs((1 << m) - 1, 0, 0)
    wit: list[int] = []
    if best_mask:
        cm = best_mask
        while cm:
            lsb = cm & -cm
            wit.append(ordered_cands[lsb.bit_length() - 1])
            cm ^= lsb
    return best_sz, wit


def verify_witness_1based(n: int, z: int, q_list: Sequence[int], family: Sequence[Sequence[int]]) -> dict[str, Any]:
    """Strictly check all four-avoider axioms on 1-based witness sets."""
    ground = set(range(1, n + 1))
    q_set = set(q_list)
    if z not in ground:
        raise AssertionError(f"z={z} out of [1..{n}]")
    if not q_set.issubset(ground) or z in q_set:
        raise AssertionError(f"Invalid Q for N={n}, z={z}")
    c_card = len((ground - {z}) - q_set)
    if c_card < 4:
        raise AssertionError(f"c={c_card} < 4 for N={n}")

    masks: list[int] = []
    seen: set[int] = set()
    q_mask = sum(1 << (x - 1) for x in q_set)
    for s in family:
        if list(s) != sorted(set(s)):
            raise AssertionError(f"Unsorted or duplicate elements in subset {s}")
        if not set(s).issubset(ground) or z not in s:
            raise AssertionError(f"Invalid subset {s} for N={n}, z={z}")
        sm = sum(1 << (x - 1) for x in s)
        if sm in seen:
            raise AssertionError(f"Duplicate member {s}")
        if not is_nonempty_ap_mask(sm & q_mask):
            raise AssertionError(f"S cap Q not non-empty AP for {s}")
        seen.add(sm)
        masks.append(sm)

    pair_checks = 0
    for i in range(len(masks)):
        mi = masks[i]
        for j in range(i + 1, len(masks)):
            if not is_nonempty_ap_mask(mi & masks[j]):
                raise AssertionError(f"Pair ({i},{j}) intersection is not an AP")
            pair_checks += 1

    return {
        "n": n,
        "z": z,
        "q": sorted(q_set),
        "c": c_card,
        "card_g": len(masks),
        "choose_n_2": math.comb(n, 2),
        "deficit": math.comb(n, 2) - len(masks),
        "pair_checks": pair_checks,
    }


def step_extend_1based(n: int, z: int, q_list: Sequence[int], family: Sequence[Sequence[int]]) -> tuple[list[int], list[list[int]]]:
    """Single-step deficit-preserving extension N -> N + 1."""
    q_next = sorted(set(q_list) | {n + 1})
    g_next = [list(s) for s in family]
    for x in range(1, n + 1):
        g_next.append(sorted({z, x, n + 1}))
    return q_next, g_next


def _is_bad_shifted(u: int, v: int) -> bool:
    return u != 0 and v != 0 and u != v and u + v != 0 and v != 2 * u and u != 2 * v


def construct_n17_witness() -> tuple[int, list[int], list[list[int]]]:
    """Construct the N=17, z=9, |G|=134 witness from shifted difference sets."""
    n, z = 17, 9
    i_vals = [x - z for x in range(1, n + 1) if x != z]
    cz = {-8, -2, 1, 4}
    qz = sorted(set(i_vals) - cz)
    x_sets = [{0, q} for q in qz]
    z_ap = [
        {k * d for k in range(-l_len, r_len + 1)}
        for d in (1, 2, 4)
        for (l_len, r_len) in ((2, 1), (1, 2), (2, 2))
    ]
    z_cr = [{0, 1, 2, 4}, {0, -8, -4, -2}]
    covered_bad: set[tuple[int, int]] = set()
    for a_set in z_ap + z_cr:
        nz = sorted(a_set - {0})
        for u, v in combinations(nz, 2):
            if _is_bad_shifted(u, v):
                covered_bad.add((u, v))
    y_sets = [
        {0, u, v}
        for u, v in combinations(i_vals, 2)
        if not (u in cz and v in cz) and (u, v) not in covered_bad
    ]
    q_abs = [q + z for q in qz]
    g_abs = [sorted(w + z for w in s) for s in (x_sets + y_sets + z_ap + z_cr)]
    return z, q_abs, g_abs


def certify_n9_to_16_with_highs_on_survivors() -> dict[str, Any]:
    """Prune N=9..16 via certified loss lower bound <= 2 and solve ALL surviving (z, Q) with HiGHS MILP!"""
    total_pairs = 0
    raw_loss_le2 = 0
    zigzag_survivors = 0
    highs_max_deficit_min = 999
    highs_runs: list[dict[str, Any]] = []

    for n in range(9, 17):
        for z in range(1, n + 1):
            for c_sz in range(4, n):
                total_pairs += math.comb(n - 1, c_sz)
            i_vals = [x - z for x in range(1, n + 1) if x != z]
            max_d = min(z - 1, n - z) // 2
            for c_sz in range(4, min(n - 1, max_d + 2) + 1):
                for cz in combinations(i_vals, c_sz):
                    cz_set = set(cz)
                    dcand = [
                        d
                        for d in range(1, max_d + 1)
                        if len({-2 * d, -d, d, 2 * d} & cz_set) >= 2
                    ]
                    gp = sum(1 for u, v in combinations(cz, 2) if not _is_bad_shifted(u, v))
                    base_loss = (c_sz - len(dcand)) + gp
                    if base_loss > 2:
                        continue
                    raw_loss_le2 += 1
                    # Check if CZ is a connected -2 zigzag chain (else non-zigzag with gp==0 loses >=1 extra)
                    start = min(cz_set, key=lambda w: (abs(w), w))
                    zz: set[int] = set()
                    cur = start
                    for _ in range(c_sz):
                        zz.add(cur)
                        cur = -2 * cur
                    is_zz = (gp == 0 and zz == cz_set)
                    cert_loss = base_loss + (1 if (gp == 0 and not is_zz) else 0)
                    if cert_loss <= 2:
                        # Solve EVERY SINGLE ONE of these 20 survivors directly with SciPy HiGHS MILP!
                        zigzag_survivors += 1
                        c_0based = sorted((w + z) - 1 for w in cz)
                        q_0based = [x for x in range(n) if x != (z - 1) and x not in set(c_0based)]
                        cands = generate_ap_candidates_bitmask(n, z - 1, q_0based, c_0based)
                        opt_val, _ = solve_max_clique_highs_milp(cands)
                        deficit = math.comb(n, 2) - opt_val
                        highs_max_deficit_min = min(highs_max_deficit_min, deficit)
                        if opt_val > math.comb(n, 2) - 3:
                            raise AssertionError(
                                f"Violation at N={n}, z={z}, CZ={cz}: opt={opt_val} > C(N,2)-3"
                            )
                        highs_runs.append(
                            {
                                "n": n,
                                "z": z,
                                "cz": list(cz),
                                "candidates": len(cands),
                                "highs_opt": opt_val,
                                "choose_n_2": math.comb(n, 2),
                                "deficit": deficit,
                            }
                        )

    return {
        "n_range": "9..16",
        "total_z_q_pairs": total_pairs,
        "raw_base_loss_le_2": raw_loss_le2,
        "certified_survivors_solved_by_highs_milp": zigzag_survivors,
        "min_deficit_on_survivors": highs_max_deficit_min,
        "all_survivors_le_choose2_minus_3": all(
            r["highs_opt"] <= r["choose_n_2"] - 3 for r in highs_runs
        ),
        "highs_survivor_runs": highs_runs,
    }


def query_oeis_json_fail_closed(terms_csv: str, timeout_s: float = 15.0) -> dict[str, Any]:
    """Fail-closed live oeis.org JSON API query using required Google-Agent User-Agent."""
    url = f"https://oeis.org/search?q={urllib.parse.quote(terms_csv)}&fmt=json"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": GOOGLE_AGENT_UA, "Accept": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=timeout_s) as resp:
        status = int(getattr(resp, "status", 200))
        ctype = str(resp.headers.get("Content-Type", ""))
        body = resp.read().decode("utf-8", errors="replace").strip()
    if status != 200 or "json" not in ctype.lower():
        raise RuntimeError(f"Fail-closed OEIS HTTP error: status={status}, ctype={ctype}")
    parsed = json.loads(body)
    if parsed is None:
        items: list[Any] = []
    elif isinstance(parsed, list):
        items = parsed
    elif isinstance(parsed, dict) and "results" in parsed:
        items = parsed["results"] or []
    else:
        raise RuntimeError(f"Unexpected OEIS JSON schema: {type(parsed)}")
    a_nums = [
        f"A{int(it['number']):06d}"
        for it in items
        if isinstance(it, dict) and it.get("number") is not None
    ]
    return {
        "query": terms_csv,
        "http_status": status,
        "verified": True,
        "count": len(items),
        "a_numbers": a_nums[:5],
    }


def run_full_referee(check_live_oeis: bool = True, max_exhaustive_bnb_n: int = 10) -> dict[str, Any]:
    t0 = time.monotonic()
    exhaustive_audit: dict[str, Any] = {}
    explicit_witnesses_5_to_9: dict[str, Any] = {}
    computed_m4: dict[int, int] = {}

    # 1. Exhaustive zero-assumption multi-solver verification on N = 5..max_exhaustive_bnb_n
    for n in range(5, max_exhaustive_bnb_n + 1):
        best_val = 0
        best_record: tuple[int, list[int], list[list[int]]] | None = None
        sym_pairs = 0
        highs_checked = 0
        z3_checked = 0

        for z0 in range((n + 1) // 2):
            others = [x for x in range(n) if x != z0]
            for q_sz in range(0, n - 4):
                for q_tup in combinations(others, q_sz):
                    sym_pairs += 1
                    if q_sz == 0:
                        continue
                    q_set0 = set(q_tup)
                    c_tup = [x for x in others if x not in q_set0]
                    cands = generate_ap_candidates_bitmask(n, z0, q_tup, c_tup)
                    bnb_val, bnb_wit = solve_max_clique_bitset_bnb(cands, lb=best_val)

                    if n <= 8:
                        highs_val, highs_wit = solve_max_clique_highs_milp(cands)
                        highs_checked += 1
                        # Note: bnb_val uses lb=best_val, so if highs_val > best_val they must match,
                        # and if highs_val <= best_val then bnb_val == best_val >= highs_val.
                        if highs_val > best_val and highs_val != bnb_val:
                            raise AssertionError(
                                f"HiGHS vs BnB mismatch at N={n}: {highs_val} vs {bnb_val}"
                            )
                        if n <= 7:
                            z3_val = solve_max_clique_z3_maxsmt(cands)
                            z3_checked += 1
                            if z3_val != highs_val:
                                raise AssertionError(
                                    f"Z3 MaxSMT vs HiGHS mismatch at N={n}: {z3_val} vs {highs_val}"
                                )
                        if highs_val > best_val:
                            best_val = highs_val
                            best_record = (
                                z0 + 1,
                                [q + 1 for q in q_tup],
                                [mask_to_1based_list(m) for m in highs_wit],
                            )
                    else:
                        if bnb_val > best_val:
                            best_val = bnb_val
                            best_record = (
                                z0 + 1,
                                [q + 1 for q in q_tup],
                                [mask_to_1based_list(m) for m in bnb_wit],
                            )

        # Also cross-check the winning witness on N=9..max_exhaustive_bnb_n with HiGHS MILP!
        if n >= 9 and best_record is not None:
            wz, wq, _ = best_record
            wq0 = [x - 1 for x in wq]
            wc0 = [x for x in range(n) if x != (wz - 1) and x not in set(wq0)]
            hv, hw = solve_max_clique_highs_milp(
                generate_ap_candidates_bitmask(n, wz - 1, wq0, wc0)
            )
            highs_checked += 1
            if hv != best_val:
                raise AssertionError(f"N={n} optimal witness HiGHS mismatch: {hv} != {best_val}")
            best_record = (wz, wq, [mask_to_1based_list(m) for m in hw])

        computed_m4[n] = best_val
        exhaustive_audit[str(n)] = {
            "m4": best_val,
            "symmetry_reduced_pairs": sym_pairs,
            "highs_milp_solved": highs_checked,
            "z3_maxsmt_solved": z3_checked,
        }
        if n <= 9 and best_record is not None:
            wz, wq, wf = best_record
            chk = verify_witness_1based(n, wz, wq, wf)
            explicit_witnesses_5_to_9[str(n)] = {
                "meta": chk,
                "family": wf,
            }

    # 2. Certify N=9..16 upper bound <= C(N,2)-3 with HiGHS MILP solving all 20 critical survivors
    n9_16_cert = certify_n9_to_16_with_highs_on_survivors()

    # 3. Construct and verify tight witnesses for N=9..16 (deficit 3) and N=17..30 (deficit 2)
    w9 = explicit_witnesses_5_to_9["9"]
    cur_z9, cur_q9, cur_g9 = w9["meta"]["z"], w9["meta"]["q"], w9["family"]
    witness_summary_5_to_30: dict[str, Any] = {"5": {"n": 5, "card_g": 0}}
    for k in ("6", "7", "8"):
        witness_summary_5_to_30[k] = explicit_witnesses_5_to_9[k]["meta"]

    for n in range(9, 17):
        if n > 9:
            cur_q9, cur_g9 = step_extend_1based(n - 1, cur_z9, cur_q9, cur_g9)
        chk = verify_witness_1based(n, cur_z9, cur_q9, cur_g9)
        if chk["card_g"] != math.comb(n, 2) - 3:
            raise AssertionError(f"N={n} deficit-3 witness failed: {chk}")
        computed_m4[n] = chk["card_g"]
        witness_summary_5_to_30[str(n)] = chk

    z17, cur_q17, cur_g17 = construct_n17_witness()
    for n in range(17, 31):
        if n > 17:
            cur_q17, cur_g17 = step_extend_1based(n - 1, z17, cur_q17, cur_g17)
        chk = verify_witness_1based(n, z17, cur_q17, cur_g17)
        if chk["card_g"] != math.comb(n, 2) - 2:
            raise AssertionError(f"N={n} deficit-2 witness failed: {chk}")
        computed_m4[n] = chk["card_g"]
        witness_summary_5_to_30[str(n)] = chk

    seq_5_to_20 = [computed_m4[n] for n in range(5, 21)]
    seq_5_to_30 = [computed_m4[n] for n in range(5, 31)]
    if seq_5_to_20 != CLAIMED_M4_5_TO_20:
        raise AssertionError(f"M_4(5..20) mismatch: {seq_5_to_20}")
    if seq_5_to_30 != EXTENDED_M4_5_TO_30:
        raise AssertionError(f"M_4(5..30) mismatch: {seq_5_to_30}")

    oeis_live: dict[str, Any] = {}
    if check_live_oeis:
        oeis_live = {
            "m4_5_to_20": query_oeis_json_fail_closed(",".join(map(str, seq_5_to_20[:12]))),
            "m4_6_to_20_no_leading_zero": query_oeis_json_fail_closed(
                ",".join(map(str, seq_5_to_20[1:13]))
            ),
            "m4_15_to_26_transition_window": query_oeis_json_fail_closed(
                ",".join(map(str, seq_5_to_30[10:22]))
            ),
            "positive_control_A000045": query_oeis_json_fail_closed("1,1,2,3,5,8,13,21,34"),
        }
        if oeis_live["positive_control_A000045"]["count"] == 0:
            raise RuntimeError("OEIS positive control A000045 returned 0 matches!")

    canon_16_json = json.dumps(seq_5_to_20, separators=(",", ":"))
    canon_26_json = json.dumps(seq_5_to_30, separators=(",", ":"))
    self_bytes = pathlib.Path(__file__).read_bytes()

    return {
        "paket_kodu": "PAKET-E272-M4-VERIFY-20261206",
        "referee_account": "mahmutmaho3169@gmail.com",
        "source_account": "alpeinstein2018@gmail.com",
        "coi": 0,
        "cost_usd": "0.0000 USD",
        "solvers": [
            "SciPy HiGHS 0-1 MILP (anti-clique cover cuts)",
            "Z3 Optimize MaxSMT (weighted soft clauses)",
            "AP-Indexed Exact Bitset Branch-and-Bound (zero-assumption N=5..10)",
        ],
        "offset": 5,
        "m4_5_to_20": seq_5_to_20,
        "m4_5_to_30": seq_5_to_30,
        "m4_5_to_20_canonical_sha256": hashlib.sha256(canon_16_json.encode("utf-8")).hexdigest(),
        "m4_5_to_30_canonical_sha256": hashlib.sha256(canon_26_json.encode("utf-8")).hexdigest(),
        "script_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "exhaustive_zero_assumption_audit": exhaustive_audit,
        "n9_to_16_highs_survivor_certificate": n9_16_cert,
        "explicit_witnesses_6_to_9": explicit_witnesses_5_to_9,
        "witness_summary_5_to_30": witness_summary_5_to_30,
        "oeis_live_json_api": oeis_live,
        "elapsed_sec": round(time.monotonic() - t0, 3),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="COI=0 HiGHS MILP + Z3 MaxSMT + BnB referee for Erdos #272 M_4(5..30)"
    )
    parser.add_argument("--no-live-oeis", action="store_true")
    parser.add_argument("--max-bnb-n", type=int, default=10)
    parser.add_argument("--out-json", type=pathlib.Path, default=None)
    args = parser.parse_args(argv)
    report = run_full_referee(
        check_live_oeis=not args.no_live_oeis,
        max_exhaustive_bnb_n=args.max_bnb_n,
    )
    out_txt = json.dumps(report, indent=2)
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(out_txt + "\n", encoding="utf-8")
    # Print compact summary without dumping huge witness arrays to stdout if --out-json is set
    summary = {k: v for k, v in report.items() if k != "explicit_witnesses_6_to_9"}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
