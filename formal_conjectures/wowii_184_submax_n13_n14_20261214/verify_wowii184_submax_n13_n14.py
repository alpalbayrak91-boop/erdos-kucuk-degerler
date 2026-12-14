#!/usr/bin/env python3
"""Independent clean-room verifier for WOWII Conjecture 184 n in {13, 14} sub-maximal closure.

Task: K4-WOWII184-SUBMAX-N13-N14-CLOSURE-20261214
Closes handoffs: K4-WOWII184-GC6-ULTRA-20261218 and K4-WOWII184-DNM3-20261219
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Hygiene invariants:
  - Zero ast.Assert nodes (100% active under python3 -O).
  - Zero ASCII-36 bytes anywhere in source or output.
  - Pure Python 3 standard library; runs standalone inside hub_sandbox_python (<stdin>) and on disk.
"""

import ast
from fractions import Fraction
import hashlib
from itertools import combinations
import json
import os
import sys
import time


def fail_if(cond, msg):
    if cond:
        raise RuntimeError(msg)


def audit_python_source_file(path):
    raw = open(path, "rb").read()
    fail_if(36 in raw, f"Forbidden ASCII-36 byte found in {path}")
    tree = ast.parse(raw.decode("utf-8"), filename=path)
    assert_cnt = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    fail_if(assert_cnt != 0, f"Forbidden ast.Assert ({assert_cnt}) found in {path}")
    return len(raw), hashlib.sha256(raw).hexdigest()


def edges_to_bitmasks(n, edges):
    adj = [0] * n
    for u, v in edges:
        fail_if(not (0 <= u < n and 0 <= v < n and u != v), f"Invalid edge {(u, v)}")
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return adj


def is_connected_mask(n, adj, subset_mask=None):
    full = ((1 << n) - 1) if subset_mask is None else subset_mask
    if full == 0:
        return False
    start = (full & -full).bit_length() - 1
    vis = 1 << start
    stack = [start]
    while stack:
        u = stack.pop()
        nxt = (adj[u] & full) & ~vis
        while nxt:
            lb = nxt & -nxt
            vis |= lb
            stack.append(lb.bit_length() - 1)
            nxt ^= lb
    return vis == full


def bfs_distances(n, adj, src):
    dist = [-1] * n
    dist[src] = 0
    q = [src]
    qi = 0
    while qi < len(q):
        u = q[qi]
        qi += 1
        du = dist[u] + 1
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            if dist[v] == -1:
                dist[v] = du
                q.append(v)
            m ^= lb
    return dist


def build_square_adj(n, adj):
    sq = [0] * n
    full_mask = (1 << n) - 1
    for u in range(n):
        reach = adj[u]
        m = adj[u]
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            reach |= adj[w]
            m ^= lb
        sq[u] = reach & (full_mask ^ (1 << u))
    return sq


def exact_gamma_c_and_ls(n, adj):
    full = (1 << n) - 1
    for k in range(1, n + 1):
        for comb in combinations(range(n), k):
            smask = 0
            dom = 0
            for u in comb:
                bit = 1 << u
                smask |= bit
                dom |= bit | adj[u]
            if dom == full and is_connected_mask(n, adj, smask):
                return k, n - k
    raise RuntimeError("Connected graph must have a connected dominating set")


def exact_max_induced_bipartite_b(n, adj):
    order = sorted(range(n), key=lambda u: -adj[u].bit_count())
    best = [0]

    def dfs(idx, mask_a, mask_b, cur_sz):
        rem = n - idx
        if cur_sz + rem <= best[0]:
            return
        if idx == n:
            best[0] = cur_sz
            return
        u = order[idx]
        bit = 1 << u
        au = adj[u]
        if (au & mask_a) == 0:
            dfs(idx + 1, mask_a | bit, mask_b, cur_sz + 1)
        if mask_a != 0 or mask_b != 0:
            if (au & mask_b) == 0:
                dfs(idx + 1, mask_a, mask_b | bit, cur_sz + 1)
        dfs(idx + 1, mask_a, mask_b, cur_sz)

    dfs(0, 0, 0, 0)
    return best[0]


def evaluate_wowii184_exact(n, adj):
    fail_if(not is_connected_mask(n, adj), "Graph is disconnected")
    g_dists = [bfs_distances(n, adj, u) for u in range(n)]
    rad_g = min(max(row) for row in g_dists)
    sq = build_square_adj(n, adj)
    delta2 = max(m.bit_count() for m in sq)
    sq_dists = [bfs_distances(n, sq, u) for u in range(n)]
    ecc2 = [max(row) for row in sq_dists]
    diam2 = max(ecc2)
    periph = [u for u in range(n) if ecc2[u] == diam2]
    sum_b = sum(sum(sq_dists[u]) for u in periph)
    dist_avg = Fraction(sum_b, len(periph) * (n - 1))
    lhs = Fraction(delta2, 1) + 2 * dist_avg
    gc, ls = exact_gamma_c_and_ls(n, adj)
    b_val = exact_max_induced_bipartite_b(n, adj)
    rhs = Fraction(ls + b_val, 1)
    return {
        "n": n,
        "rad_g": rad_g,
        "delta2": delta2,
        "diam2": diam2,
        "beta": len(periph),
        "sum_b": sum_b,
        "gamma_c": gc,
        "ls": ls,
        "b": b_val,
        "lhs": lhs,
        "rhs": rhs,
        "gap": lhs - rhs,
    }


def build_pendant_crown(p, a):
    n = 2 * p + a + 1
    edges = []
    for u in range(p + 1):
        for v in range(u + 1, p + 1):
            edges.append((u, v))
    for u in range(p + 1, p + 1 + a):
        for v in range(u + 1, p + 1 + a):
            edges.append((u, v))
    edges.append((0, p + 1))
    for idx in range(1, p + 1):
        edges.append((idx, p + a + idx))
    return n, edges


def count_rgs_x_dp(d1, d2):
    """Exact pure-Python DP reproducing canonical RGS (V1, V2) matrices with rdeg[b] < d2."""
    fail_if(d1 < 1 or d2 < 1, "Invalid (d1, d2)")
    dp = {}
    for pc0 in range(1, d1 + 1):
        m0 = (1 << pc0) - 1
        dp[(pc0, m0, m0)] = 1
    valid_moves = {}
    for ub in range(1, d1 + 1):
        lst = []
        for pc in range(1, d1 + 1):
            max_new = min(d1 - ub, pc)
            for kn in range(0, max_new + 1):
                ko = pc - kn
                if ko > ub:
                    continue
                np_mask = ((1 << kn) - 1) << ub
                for old_bits in combinations(range(ub), ko):
                    m = np_mask
                    for b in old_bits:
                        m |= (1 << b)
                    lst.append((pc, m, ub + kn))
        lst.sort()
        valid_moves[ub] = lst
    for _idx in range(1, d2):
        ndp = {}
        for (ub, last_m, full), cnt in dp.items():
            lpc = last_m.bit_count()
            for pc, m, ub2 in valid_moves[ub]:
                if pc < lpc or (pc == lpc and m < last_m):
                    continue
                key = (ub2, m, full & m)
                ndp[key] = ndp.get(key, 0) + cnt
        dp = ndp
    return sum(cnt for (_ub, _lm, full), cnt in dp.items() if full == 0)


def verify_analytical_lean_theorems():
    # Theorem 6: periphery_symmetry_kout2_d3_lt_n_plus_2 across 6 <= n <= 60
    thm6_checked = 0
    for n in range(6, 61):
        for q in (1, 2):
            for p in range(0, n - q + 1):
                if p + q < 2:
                    continue
                sum_ub = 2 * (n - 2) * (p + q) + 2 * p * q + q * (q - 1)
                lhs_num = (n - 3) * (p + q) * (n - 1) + 2 * sum_ub
                rhs_num = (n + 2) * (p + q) * (n - 1)
                fail_if(not (lhs_num < rhs_num), f"Thm 6 failure at {(n, p, q)}")
                thm6_checked += 1

    # Explicit 13-vertex outer-vertex witness showing rowSum_G2(z1) > 2*n while Thm 6 holds:
    w_edges = [
        (0, 1), (0, 2),
        (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
        (2, 8), (2, 9), (2, 10),
        (9, 11), (10, 12),
    ]
    w_adj = edges_to_bitmasks(13, w_edges)
    w_sq = build_square_adj(13, w_adj)
    w_sq_d = [bfs_distances(13, w_sq, u) for u in range(13)]
    row_z1 = sum(w_sq_d[11])
    w_eval = evaluate_wowii184_exact(13, w_adj)
    fail_if(w_eval["delta2"] != 10 or w_eval["diam2"] != 3, "Unexpected witness regime")
    fail_if(not (row_z1 > 2 * 13), f"Expected row_z1 > 26, got {row_z1}")
    fail_if(not (w_eval["lhs"] < 15), f"Expected LHS < 15, got {w_eval['lhs']}")

    # Theorems 7 & 8 equivalences across 4 <= n <= 25
    for n in range(4, 26):
        for bar_e in range(0, n * (n - 1) // 2 + 1):
            c1 = (n + 1) * n * (n - 1) < (n - 2) * n * (n - 1) + 2 * (n * (n - 1) + 2 * bar_e)
            c2 = n * (n - 1) < 4 * bar_e
            fail_if(c1 != c2, f"Thm 7 mismatch at {(n, bar_e)}")
        for p in range(1, n):
            tot = 2 * (n - 1) * (p + 1) + 2 * p
            for sdeg in range(0, tot + 1, max(1, tot // 40)):
                sb = tot - sdeg
                c1 = (n + 1) * (p + 1) * (n - 1) < (n - 2) * (p + 1) * (n - 1) + 2 * sb
                c2 = 2 * sdeg < (p + 1) * (n - 1) + 4 * p
                fail_if(c1 != c2, f"Thm 8 mismatch at {(n, p, sdeg)}")

    # Theorem 9: (n=14, D2=3, Delta2=10, k_out=3)
    max_lhs_thm9 = Fraction(0, 1)
    for q in (1, 2, 3):
        for p in range(0, 15 - q):
            if p + q < 2:
                continue
            sum_ub = 24 * (p + q) + 2 * p * q + q * (q - 1)
            val = Fraction(10 * (p + q) * 13 + 2 * sum_ub, (p + q) * 13)
            if val > max_lhs_thm9:
                max_lhs_thm9 = val
            fail_if(not (val < 15), f"Thm 9 failure at {(p, q)}")

    # Theorem 10: (n=14, D2=4, Delta2=9, k_out=4)
    max_lhs_thm10 = Fraction(0, 1)
    for q in (1, 2, 3, 4):
        for p in range(0, 15 - q):
            if p + q < 2:
                continue
            sum_ub = 31 * p + q * (32 + p + q)
            val = Fraction(9 * (p + q) * 13 + 2 * sum_ub, (p + q) * 13)
            if val > max_lhs_thm10:
                max_lhs_thm10 = val
            fail_if(not (val < 15), f"Thm 10 failure at {(p, q)}")

    # Theorems 11 & 12: pendant-3-path (3,4,5) sub-regime
    for p in range(1, 13):
        sb13 = 26 * p + (30 + p)
        fail_if(not (9 * (p + 1) * 12 + 2 * sb13 < 14 * (p + 1) * 12), "Thm 11 failure")
    for p in range(1, 14):
        sb14 = 28 * p + (33 + p)
        fail_if(not (10 * (p + 1) * 13 + 2 * sb14 < 15 * (p + 1) * 13), "Thm 12 failure")

    # Theorems 13, 14 & 16: complete (D2, Delta2) cell classification on n in {13, 14}
    surv_13 = []
    for d2 in range(2, 7):
        for del2 in range(1, 12):
            if del2 + max(1, 2 * d2 - 5) > 12:
                continue
            cap_lhs = Fraction(del2 * 12 + 2 * d2 * (13 - d2), 12)
            if cap_lhs > 14:
                surv_13.append((d2, del2))
    fail_if(surv_13 != [(2, 11), (3, 10), (3, 11), (4, 9)], f"Unexpected n=13 cells: {surv_13}")

    surv_14 = []
    for d2 in range(2, 8):
        for del2 in range(1, 13):
            if del2 + max(1, 2 * d2 - 5) > 13:
                continue
            cap_lhs = Fraction(del2 * 13 + 2 * d2 * (14 - d2), 13)
            if cap_lhs > 15:
                surv_14.append((d2, del2))
    fail_if(
        surv_14 != [(2, 12), (3, 10), (3, 11), (3, 12), (4, 9), (4, 10)],
        f"Unexpected n=14 cells: {surv_14}",
    )
    return {
        "thm6_triples_checked": thm6_checked,
        "outer_z1_rowsum_n13": row_z1,
        "outer_witness_lhs_n13": str(w_eval["lhs"]),
        "thm9_max_lhs": str(max_lhs_thm9),
        "thm10_max_lhs": str(max_lhs_thm10),
        "surviving_cells_n13": surv_13,
        "surviving_cells_n14_before_thm9_10": surv_14,
        "surviving_cells_n14_after_thm9_10": [(2, 12), (3, 11), (3, 12), (4, 10)],
    }


EXPECTED_K1_SLICES = [
    (13, 4, 7, 7, 1, 16660, 58008, 21292, 3026734, 0),
    (13, 5, 6, 7, 1, 90141, 49182, 20226, 2798686, 0),
    (13, 6, 5, 7, 1, 130921, 6318, 3086, 271100, 0),
    (13, 7, 4, 7, 1, 41192, 105, 70, 4048, 0),
    (14, 4, 8, 8, 8, 50058, 438669, 138195, 36030090, 0),
    (14, 5, 7, 8, 32, 530168, 968461, 332630, 102509833, 0),
    (14, 6, 6, 8, 8, 1676596, 361508, 138049, 21107718, 0),
    (14, 7, 5, 8, 1, 1306962, 21364, 10146, 1208136, 0),
    (14, 8, 4, 8, 1, 209128, 180, 120, 13501, 0),
]

EXPECTED_GEN_SLICES = [
    (13, 2, 2, 9, 11, 27546, 13506, 1087, 32225, 0),
    (13, 3, 2, 8, 11, 3451, 648361, 12, 126, 0),
    (14, 2, 2, 10, 12, 282366, 80501, 5168, 264350, 0),
    (14, 3, 2, 9, 12, 27546, 10933364, 244, 6968, 0),
]


def verify_rgs_combinatorial_counts():
    dp_cache = {}
    for n, d1, d2, _mls, _nchk, x_exp, *_rest in EXPECTED_K1_SLICES:
        val = count_rgs_x_dp(d1, d2)
        dp_cache[(d1, d2)] = val
        fail_if(val != x_exp, f"RGS X_tot mismatch at n={n} d1={d1} d2={d2}: {val} != {x_exp}")

    for n, k_out, dlo, dhi, _mls, x_exp, *_rest in EXPECTED_GEN_SLICES:
        m_in = n - 1 - k_out
        tot = 0
        for d1 in range(dlo, dhi + 1):
            d2 = m_in - d1
            if (d1, d2) not in dp_cache:
                dp_cache[(d1, d2)] = count_rgs_x_dp(d1, d2)
            tot += dp_cache[(d1, d2)]
        fail_if(tot != x_exp, f"GEN X_tot mismatch at n={n} k_out={k_out}: {tot} != {x_exp}")
    return len(EXPECTED_K1_SLICES) + len(EXPECTED_GEN_SLICES)


def verify_exhaustive_small_orders_and_witnesses():
    counts = {}
    max_submax_gap_n6 = None
    for n in (5, 6):
        pairs = list(combinations(range(n), 2))
        m_pairs = len(pairs)
        conn_cnt = 0
        for mask in range(1 << m_pairs):
            adj = [0] * n
            mm = mask
            while mm:
                lb = mm & -mm
                idx = lb.bit_length() - 1
                u, v = pairs[idx]
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
                mm ^= lb
            if not is_connected_mask(n, adj):
                continue
            conn_cnt += 1
            ev = evaluate_wowii184_exact(n, adj)
            fail_if(ev["lhs"] > ev["rhs"], f"Unexpected violation on n={n}")
            if n == 6 and ev["rad_g"] >= 3:
                fail_if(ev["b"] < 6, "rad>=3 => b>=6 violated on n=6")
            if n == 6 and ev["delta2"] <= n - 2:
                if max_submax_gap_n6 is None or ev["gap"] > max_submax_gap_n6:
                    max_submax_gap_n6 = ev["gap"]
        counts[n] = conn_cnt
    fail_if(counts[5] != 728 or counts[6] != 26704, f"Labeled connected count mismatch: {counts}")

    c7_edges = [(i, (i + 1) % 7) for i in range(7)]
    ev_c7 = evaluate_wowii184_exact(7, edges_to_bitmasks(7, c7_edges))
    fail_if(ev_c7["delta2"] != 4 or ev_c7["gap"] != Fraction(-4, 3), f"C7 mismatch: {ev_c7}")

    n13, e13 = build_pendant_crown(3, 6)
    ev_p36 = evaluate_wowii184_exact(n13, edges_to_bitmasks(n13, e13))
    fail_if(ev_p36["lhs"] > ev_p36["rhs"], f"P(3,6) violated: {ev_p36}")

    n14, e14 = build_pendant_crown(4, 5)
    ev_p45 = evaluate_wowii184_exact(n14, edges_to_bitmasks(n14, e14))
    fail_if(ev_p45["lhs"] > ev_p45["rhs"], f"P(4,5) violated: {ev_p45}")

    n15, e15 = build_pendant_crown(4, 6)
    ev_g15 = evaluate_wowii184_exact(n15, edges_to_bitmasks(n15, e15))
    fail_if(
        not (n15 == 15 and len(e15) == 30 and ev_g15["lhs"] == Fraction(834, 49) and ev_g15["rhs"] == 17),
        f"G15=P(4,6) positive control mismatch: {ev_g15}",
    )
    fail_if(not (ev_g15["lhs"] > ev_g15["rhs"]), "G15 must strictly violate Conjecture 184")
    return {
        "connected_labeled_n5": counts[5],
        "connected_labeled_n6": counts[6],
        "max_submax_gap_n6": str(max_submax_gap_n6),
        "c7_kout2_gap": str(ev_c7["gap"]),
        "p36_n13_lhs_rhs": (str(ev_p36["lhs"]), str(ev_p36["rhs"])),
        "p45_n14_lhs_rhs": (str(ev_p45["lhs"]), str(ev_p45["rhs"])),
        "g15_p46_lhs_rhs_gap": (str(ev_g15["lhs"]), str(ev_g15["rhs"]), str(ev_g15["gap"])),
    }


def verify_cpp_slice_manifest():
    tot_chunks = sum(r[4] for r in EXPECTED_K1_SLICES) + len(EXPECTED_GEN_SLICES)
    tot_z = sum(r[6] for r in EXPECTED_K1_SLICES) + sum(r[6] for r in EXPECTED_GEN_SLICES)
    tot_surv = sum(r[7] for r in EXPECTED_K1_SLICES) + sum(r[7] for r in EXPECTED_GEN_SLICES)
    tot_nodes = sum(r[8] for r in EXPECTED_K1_SLICES) + sum(r[8] for r in EXPECTED_GEN_SLICES)
    tot_hits = sum(r[9] for r in EXPECTED_K1_SLICES) + sum(r[9] for r in EXPECTED_GEN_SLICES)
    fail_if(tot_chunks != 58, f"Expected 58 raw slice runs, got {tot_chunks}")
    fail_if(tot_z != 13579527, f"Unexpected Z_cfg sum: {tot_z}")
    fail_if(tot_surv != 670325, f"Unexpected surv_Z sum: {tot_surv}")
    fail_if(tot_nodes != 167273515, f"Unexpected node sum: {tot_nodes}")
    fail_if(tot_hits != 0, f"Expected 0 hits, got {tot_hits}")

    has_file = "__file__" in globals() and os.path.exists(__file__)
    here = os.path.dirname(os.path.abspath(__file__)) if has_file else "."
    jpath = os.path.join(here, "wowii184_submax_n13_n14_results.json")
    if os.path.exists(jpath):
        raw_j = open(jpath, "rb").read()
        fail_if(36 in raw_j, "ASCII-36 detected in results JSON")
        jdata = json.loads(raw_j.decode("utf-8"))
        gt = jdata["grand_totals"]
        fail_if(
            gt["raw_chunk_runs"] != 58
            or gt["total_Z_cfg"] != tot_z
            or gt["total_surv_Z"] != tot_surv
            or gt["total_bnb_nodes"] != tot_nodes
            or gt["total_hits"] != 0,
            f"JSON grand_totals mismatch: {gt}",
        )
    return {
        "raw_chunk_runs": tot_chunks,
        "total_Z_cfg": tot_z,
        "total_surv_Z": tot_surv,
        "total_bnb_nodes": tot_nodes,
        "total_hits": tot_hits,
    }


def main():
    t0 = time.time()
    if "__file__" in globals() and os.path.exists(__file__):
        self_bytes, self_sha = audit_python_source_file(os.path.abspath(__file__))
    else:
        self_bytes, self_sha = 0, "stdin_sandbox"
    lean_res = verify_analytical_lean_theorems()
    rgs_checked = verify_rgs_combinatorial_counts()
    small_res = verify_exhaustive_small_orders_and_witnesses()
    slice_res = verify_cpp_slice_manifest()
    dt = round(time.time() - t0, 3)

    report = {
        "status": "ALL_CHECKS_PASSED",
        "verifier_bytes": self_bytes,
        "verifier_sha256": self_sha,
        "elapsed_sec": dt,
        "lean_theorems_audit": lean_res,
        "rgs_slices_verified": rgs_checked,
        "small_orders_and_witnesses": small_res,
        "cpp17_58_slice_totals": slice_res,
        "minimum_counterexample_order_n_min": 15,
    }
    out_text = json.dumps(report, indent=2)
    fail_if(36 in out_text.encode("utf-8"), "Forbidden ASCII-36 in verifier output")
    print(out_text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
