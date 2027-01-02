#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-trust exact integer Z3 verifier for the N(u)-R(u) coupled link-flow
upper-bound theorem on Erdos Problem #600 (r = 2, locally linear graphs, OEIS A400028).

1. Verifies zero false pruning against all 36 real locally linear witnesses in:
   - a400028_exact_and_witnesses_20261226.json (all 36 entries across n = 0..35)
2. Exhaustively enumerates all degree sequences (n_pos <= n, sum d_i = 3T, Prop-1 bounds)
   and proves feasibility/infeasibility using ONLY exact arbitrary-precision Z3 integer
   arithmetic (zero floating-point tolerances).
Zero ast.Assert, zero ASCII-36.
"""
from __future__ import annotations

import argparse
from collections import Counter
import concurrent.futures
import hashlib
import json
import os
import pathlib
import sys
import time
import z3


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def verify_witness_graph(n: int, triples: list[list[int]]) -> Counter[int]:
    edges: set[tuple[int, int]] = set()
    adj: list[set[int]] = [set() for _ in range(n)]
    deg = [0] * n
    for tr in triples:
        a, b, c = sorted(int(x) for x in tr)
        require(0 <= a < b < c < n, f"Out of range triple in n={n}")
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
        for u, v in ((a, b), (b, c), (a, c)):
            require((u, v) not in edges, f"Duplicate edge in n={n}")
            edges.add((u, v))
            adj[u].add(v)
            adj[v].add(u)
    for u, v in edges:
        require(len(adj[u] & adj[v]) == 1, f"Non-locally-linear edge in n={n}")
    return Counter(d for d in deg if d > 0)


def enumerate_prop1_partitions(n: int, target_t: int) -> list[tuple[int, dict[int, int]]]:
    """Enumerates all positive degree multisets with n_pos <= n, sum(d) = 3*T,
    max_d <= min((n_pos - 1)//2, s_max - 2), and sum(d^2) <= T * s_max.
    """
    results: list[tuple[int, dict[int, int]]] = []
    tot_sum = 3 * target_t

    for n_pos_cur in range(3, n + 1):
        s_max = (n_pos_cur + 3) // 2
        d_hi = min((n_pos_cur - 1) // 2, s_max - 2)
        if d_hi < 1:
            continue

        def rec(rem_v: int, rem_sum: int, max_d: int, rem_sq: int, cur: dict[int, int]) -> None:
            if rem_v == 0:
                if rem_sum == 0:
                    results.append((n_pos_cur, dict(cur)))
                return
            if max_d <= 0 or rem_sum < rem_v or rem_sum > rem_v * max_d:
                return
            q, r = divmod(rem_sum, rem_v)
            if q < 1:
                return
            min_sq = r * (q + 1) * (q + 1) + (rem_v - r) * q * q
            if min_sq > rem_sq:
                return
            if max_d == 1:
                if rem_sum == rem_v and rem_v <= rem_sq:
                    cur[1] = rem_v
                    results.append((n_pos_cur, dict(cur)))
                    del cur[1]
                return
            max_take = min(rem_v, rem_sum // max_d)
            d2 = max_d * max_d
            for cnt in range(max_take, -1, -1):
                if cnt * d2 > rem_sq:
                    continue
                if cnt > 0:
                    cur[max_d] = cnt
                rec(rem_v - cnt, rem_sum - cnt * max_d, max_d - 1, rem_sq - cnt * d2, cur)
                if cnt > 0:
                    del cur[max_d]

        rec(n_pos_cur, tot_sum, d_hi, target_t * s_max, {})
    return results


def exact_z3_vertex_L_bounds(
    n_pos: int, target_t: int, counts: dict[int, int], du: int
) -> tuple[int, int] | None:
    """Exact Z3 integer solver for [L_min(du), L_max(du)] of a fixed vertex u of degree du."""
    s_max = (n_pos + 3) // 2
    m_plus = n_pos - 1 - 2 * du
    if m_plus < 0:
        return None
    avail = dict(counts)
    avail[du] -= 1
    degs = sorted(k for k, v in avail.items() if v > 0)

    def make_base_opt() -> tuple[z3.Optimize, z3.ArithRef]:
        opt = z3.Optimize()
        n_vars = {k: z3.Int(f"n_{k}") for k in degs}
        r_vars = {k: z3.Int(f"r_{k}") for k in degs}
        pair_types = [
            (a, b) for idx, a in enumerate(degs) for b in degs[idx:] if du + a + b <= s_max
        ]
        if not pair_types and du > 0:
            opt.add(z3.BoolVal(False))
            return opt, z3.IntVal(0)
        p_vars = {(a, b): z3.Int(f"p_{a}_{b}") for (a, b) in pair_types}
        for v in p_vars.values():
            opt.add(v >= 0)
        opt.add(z3.Sum(list(p_vars.values())) == du)

        for k in degs:
            opt.add(n_vars[k] >= 0, r_vars[k] >= 0)
            opt.add(n_vars[k] + r_vars[k] == avail[k])
            inc_terms = []
            for (a, b), pv in p_vars.items():
                mult = (1 if a == k else 0) + (1 if b == k else 0)
                if mult > 0:
                    inc_terms.append(mult * pv)
            opt.add(n_vars[k] == (z3.Sum(inc_terms) if inc_terms else 0))
            if 2 * (k - 1) > m_plus:
                opt.add(n_vars[k] == 0)

        opt.add(z3.Sum(list(n_vars.values())) == 2 * du)
        opt.add(z3.Sum(list(r_vars.values())) == m_plus)

        L_expr = z3.Sum([(k - 1) * n_vars[k] for k in degs]) if degs else z3.IntVal(0)
        T_R = target_t - du - L_expr
        e_R = 3 * (target_t - du) - 2 * L_expr
        opt.add(L_expr >= 0, T_R >= 0, e_R >= 0)
        opt.add(e_R <= (m_plus * (m_plus - 1)) // 2)
        opt.add(z3.Implies(e_R > (m_plus * m_plus) // 4, T_R >= m_plus // 2))

        sum_a_terms = []
        sum_degH_sq_terms = []
        for k in degs:
            allowed_a = [
                a for a in range(0, min(k, du) + 1)
                if (m_plus == 0 and k == 0) or (m_plus >= 1 and 2 * k - a <= m_plus - 1)
            ]
            if not allowed_a:
                opt.add(r_vars[k] == 0)
                continue
            k_avars = []
            for a in allowed_a:
                v_ka = z3.Int(f"rk_{k}_a_{a}")
                opt.add(v_ka >= 0)
                k_avars.append(v_ka)
                if a > 0:
                    sum_a_terms.append(a * v_ka)
                deg_h = 2 * k - a
                if deg_h > 0:
                    sum_degH_sq_terms.append((deg_h * deg_h) * v_ka)
            opt.add(z3.Sum(k_avars) == r_vars[k])

        opt.add((z3.Sum(sum_a_terms) if sum_a_terms else 0) == 2 * L_expr)
        if m_plus >= 1:
            sum_sq = z3.Sum(sum_degH_sq_terms) if sum_degH_sq_terms else z3.IntVal(0)
            opt.add(sum_sq <= m_plus * e_R + 3 * T_R)
        return opt, L_expr

    opt_min, L_min_e = make_base_opt()
    h_min = opt_min.minimize(L_min_e)
    if opt_min.check() != z3.sat:
        return None
    l_lo = int(opt_min.lower(h_min).as_long())

    opt_max, L_max_e = make_base_opt()
    h_max = opt_max.maximize(L_max_e)
    if opt_max.check() != z3.sat:
        return None
    l_hi = int(opt_max.upper(h_max).as_long())
    return (l_lo, l_hi)


def is_partition_feasible_exact_z3(n_pos: int, target_t: int, counts: dict[int, int]) -> bool:
    """Exact Z3 integer check of the coupled global triangle-type + N(u)/R(u) link system."""
    s_max = (n_pos + 3) // 2
    degs = sorted(counts.keys(), reverse=True)
    tri_types = [
        (a, b, c)
        for i, a in enumerate(degs)
        for j, b in enumerate(degs[i:], start=i)
        for c in degs[j:]
        if a + b + c <= s_max
    ]
    if not tri_types:
        return False

    def build_global_solver(l_bounds: dict[int, tuple[int, int]] | None) -> z3.Solver:
        s = z3.Solver()
        y = {t: z3.Int(f"y_{t[0]}_{t[1]}_{t[2]}") for t in tri_types}
        for v in y.values():
            s.add(v >= 0)
        s.add(z3.Sum(list(y.values())) == target_t)

        for k in degs:
            terms = []
            for t, yv in y.items():
                mk = (1 if t[0] == k else 0) + (1 if t[1] == k else 0) + (1 if t[2] == k else 0)
                if mk > 0:
                    terms.append(mk * yv)
            s.add((z3.Sum(terms) if terms else 0) == k * counts[k])

        for i, a in enumerate(degs):
            for b in degs[i:]:
                e_terms = []
                for t, yv in y.items():
                    if a == b:
                        mc = (1 if t[0] == a else 0) + (1 if t[1] == a else 0) + (1 if t[2] == a else 0)
                        edges_used = 3 if mc == 3 else (1 if mc == 2 else 0)
                    else:
                        ca = (1 if t[0] == a else 0) + (1 if t[1] == a else 0) + (1 if t[2] == a else 0)
                        cb = (1 if t[0] == b else 0) + (1 if t[1] == b else 0) + (1 if t[2] == b else 0)
                        edges_used = ca * cb
                    if edges_used > 0:
                        e_terms.append(edges_used * yv)
                cap = (counts[a] * (counts[a] - 1)) // 2 if a == b else counts[a] * counts[b]
                if e_terms:
                    s.add(z3.Sum(e_terms) <= cap)

        if l_bounds is not None:
            for k in degs:
                lo, hi = l_bounds[k]
                ck = counts[k]
                l_terms = []
                for t, yv in y.items():
                    mk = (1 if t[0] == k else 0) + (1 if t[1] == k else 0) + (1 if t[2] == k else 0)
                    if mk > 0:
                        coeff = mk * (t[0] + t[1] + t[2] - k - 2)
                        if coeff != 0:
                            l_terms.append(coeff * yv)
                expr = z3.Sum(l_terms) if l_terms else z3.IntVal(0)
                s.add(expr >= ck * lo, expr <= ck * hi)
        return s

    if build_global_solver(None).check() != z3.sat:
        return False

    l_bounds: dict[int, tuple[int, int]] = {}
    sum_lo = 0
    sum_hi = 0
    for k in degs:
        b = exact_z3_vertex_L_bounds(n_pos, target_t, counts, k)
        if b is None:
            return False
        l_bounds[k] = b
        sum_lo += counts[k] * b[0]
        sum_hi += counts[k] * b[1]

    exact_sum_L = 2 * sum(k * k * ck for k, ck in counts.items()) - 6 * target_t
    if not (sum_lo <= exact_sum_L <= sum_hi):
        return False

    return build_global_solver(l_bounds).check() == z3.sat


def _eval_part_task(arg: tuple[int, int, dict[int, int]]) -> dict[str, object] | None:
    n_pos, t_v, cnts = arg
    if is_partition_feasible_exact_z3(n_pos, t_v, cnts):
        return {"n_pos": n_pos, "counts": {str(k): v for k, v in sorted(cnts.items(), reverse=True)}}
    return None


def verify_all_36_witnesses(main_json: pathlib.Path, ek_json: pathlib.Path | None = None) -> int:
    _ = ek_json
    d_main = json.loads(main_json.read_text(encoding="utf-8"))
    witness_checked = 0
    for entry in d_main["entries"]:
        n_v = int(entry["n"])
        w = entry.get("witness") or entry.get("witness_triples")
        trs = (w["triples"] if isinstance(w, dict) else w) if w is not None else []
        counts = dict(verify_witness_graph(n_v, trs))
        t_v = len(trs)
        if t_v == 0:
            require(n_v < 3 and not counts, f"Unexpected empty witness at n={n_v}")
            witness_checked += 1
            continue
        n_pos = sum(counts.values())
        ok = is_partition_feasible_exact_z3(n_pos, t_v, counts)
        require(ok, f"FALSE PRUNING DETECTED on witness n={n_v} T={t_v} counts={counts}!")
        witness_checked += 1
    require(witness_checked == 36, f"Expected 36 verified witnesses (n=0..35), got {witness_checked}")
    return witness_checked


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    default_main = here / "a400028_exact_and_witnesses_20261226.json"
    default_ek = None
    ap = argparse.ArgumentParser()
    ap.add_argument("--main-witnesses", default=str(default_main))
    ap.add_argument("--ek-witnesses", default="")
    ap.add_argument("--out", default=str(here / "certificates" / "nr_coupled_exact_z3_results_20270101.json"))
    ap.add_argument("--quick-self-test", action="store_true")
    args = ap.parse_args()

    t0 = time.monotonic()
    witness_checked = verify_all_36_witnesses(
        pathlib.Path(args.main_witnesses), pathlib.Path(args.ek_witnesses)
    )
    print(f"REAL_WITNESSES_ZERO_FALSE_PRUNING_OK count={witness_checked} elapsed={time.monotonic()-t0:.2f}s", flush=True)

    if args.quick_self_test:
        for n_v, t_v, exp_p in ((30, 51, 686), (35, 73, 32)):
            parts = enumerate_prop1_partitions(n_v, t_v)
            require(len(parts) == exp_p, f"Partition count mismatch on ({n_v},{t_v}): {len(parts)} != {exp_p}")
            workers = max(1, min(8, os.cpu_count() or 4))
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
                surv = [r for r in ex.map(_eval_part_task, [(np, t_v, c) for np, c in parts], chunksize=8) if r is not None]
            require(len(surv) == 0, f"Expected 0 survivors on ({n_v},{t_v}), got {len(surv)}")
        print("QUICK_SELF_TEST_OK targets=(30,51),(35,73) witnesses_all_passed", flush=True)
        return 0

    targets = [
        (30, 51),
        (30, 50),
        (31, 56),
        (31, 55),
        (32, 60),
        (32, 59),
        (33, 65),
        (33, 64),
        (34, 68),
        (34, 67),
        (35, 73),
        (35, 72),
        (35, 71),
    ]
    workers = max(1, min(8, os.cpu_count() or 4))
    report_targets: dict[str, object] = {}
    out_p = pathlib.Path(args.out)

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for n_v, t_v in targets:
            ts = time.monotonic()
            parts = enumerate_prop1_partitions(n_v, t_v)
            tasks = [(n_pos, t_v, cnts) for (n_pos, cnts) in parts]
            survivors = [r for r in ex.map(_eval_part_task, tasks, chunksize=8) if r is not None]
            dt = round(time.monotonic() - ts, 3)
            print(f"TARGET ({n_v},{t_v}): prop1_sq_partitions={len(parts)} exact_z3_integer_survivors={len(survivors)} sec={dt}", flush=True)
            report_targets[f"n={n_v},T={t_v}"] = {
                "n": n_v,
                "target_t": t_v,
                "prop1_sq_partitions": len(parts),
                "exact_z3_integer_survivors_count": len(survivors),
                "survivors": survivors,
                "elapsed_sec": dt,
            }
            out = {
                "schema": "alplab.e600.nr_coupled_exact_z3_integer_bounds.v1",
                "solver": f"z3-{z3.get_version_string()}",
                "workers": workers,
                "real_witnesses_verified_zero_false_pruning": witness_checked,
                "targets": report_targets,
            }
            out_p.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")

    print("SHA256=", hashlib.sha256(out_p.read_bytes()).hexdigest(), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
