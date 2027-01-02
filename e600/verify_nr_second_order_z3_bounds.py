#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Second-Order Configuration-Coupled N(u)-R(u) Exact Integer Z3 Prover
for Erdos Problem #600 (r = 2, locally linear graphs, OEIS A400028).

Strengthens verify_nr_exact_z3_bounds.py with four exact integer constraints:
  1. Degree-typed cross-triangle variables c_{d,(k1,k2)} (d + k1 + k2 <= s_max)
  2. Degree-typed internal R_+(u)-triangle variables h_{k1,k2,k3} (k1 + k2 + k3 <= s_max)
  3. Exact internal-triangle incidence balance sum_a (k - a)*r_{k,a} == sum m_k(t)*h_t
  4. Exact degree-block edge capacities inside H = G[R_+(u)] and matching-pair
     cross-capacities (pairs_with_d * r_k), coupled globally via w_{du,(p,L)} <-> y_{t1,t2,t3}.

Verified 0% false pruning across all 36/36 witnesses (n = 0..35); eliminates
partition 6^19 5^11 4^2 on (32, 59) (2 -> 1 unique survivor 6^18 5^13 4^1).
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import pathlib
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


def enumerate_pair_configs(pair_types: list[tuple[int, int]], du: int) -> list[tuple[int, ...]]:
    m = len(pair_types)
    if m == 0:
        return [()] if du == 0 else []
    out: list[tuple[int, ...]] = []

    def rec(idx: int, rem: int, cur: list[int]) -> None:
        if idx == m - 1:
            cur.append(rem)
            out.append(tuple(cur))
            cur.pop()
            return
        for v in range(rem + 1):
            cur.append(v)
            rec(idx + 1, rem - v, cur)
            cur.pop()

    rec(0, du, [])
    return out


def is_vertex_p_config_feasible_z3(
    n_pos: int,
    target_t: int,
    counts: dict[int, int],
    du: int,
    pair_types: list[tuple[int, int]],
    p_tuple: tuple[int, ...],
) -> bool:
    s_max = (n_pos + 3) // 2
    m_plus = n_pos - 1 - 2 * du
    if m_plus < 0:
        return False
    avail = dict(counts)
    avail[du] -= 1
    degs = sorted(k for k, v in avail.items() if v > 0)

    p_map = dict(zip(pair_types, p_tuple))
    n_d: dict[int, int] = {k: 0 for k in degs}
    for (a, b), pv in p_map.items():
        if pv == 0:
            continue
        if a not in n_d or b not in n_d:
            return False
        n_d[a] += pv
        n_d[b] += pv

    r_d: dict[int, int] = {}
    for k in degs:
        if n_d[k] > avail[k]:
            return False
        if n_d[k] > 0 and 2 * (k - 1) > m_plus:
            return False
        r_d[k] = avail[k] - n_d[k]

    if sum(n_d.values()) != 2 * du or sum(r_d.values()) != m_plus:
        return False

    l_val = sum((k - 1) * n_d[k] for k in degs)
    t_r = target_t - du - l_val
    e_r = 3 * (target_t - du) - 2 * l_val
    if l_val < 0 or t_r < 0 or e_r < 0:
        return False
    if e_r > (m_plus * (m_plus - 1)) // 2:
        return False
    if e_r > (m_plus * m_plus) // 4 and t_r < m_plus // 2:
        return False

    r_degs = [k for k in degs if r_d[k] > 0]
    n_degs = [d for d in degs if n_d[d] > 0 and d > 1]

    if m_plus == 0:
        return l_val == 0 and t_r == 0 and e_r == 0

    s = z3.Solver()
    r_ka: dict[tuple[int, int], z3.ArithRef] = {}
    sum_a_terms = []
    sum_degh_sq_terms = []
    for k in r_degs:
        allowed_a = [a for a in range(0, min(k, du) + 1) if 2 * k - a <= m_plus - 1]
        if not allowed_a:
            return False
        k_vars = []
        for a in allowed_a:
            v = z3.Int(f"r_{k}_{a}")
            s.add(v >= 0)
            r_ka[(k, a)] = v
            k_vars.append(v)
            if a > 0:
                sum_a_terms.append(a * v)
            dh = 2 * k - a
            if dh > 0:
                sum_degh_sq_terms.append((dh * dh) * v)
        s.add(z3.Sum(k_vars) == r_d[k])

    s.add((z3.Sum(sum_a_terms) if sum_a_terms else 0) == 2 * l_val)
    s.add((z3.Sum(sum_degh_sq_terms) if sum_degh_sq_terms else 0) <= m_plus * e_r + 3 * t_r)

    c_vars: dict[tuple[int, int, int], z3.ArithRef] = {}
    for d in n_degs:
        d_c_list = []
        for idx1, k1 in enumerate(r_degs):
            for k2 in r_degs[idx1:]:
                if d + k1 + k2 <= s_max:
                    if k1 == k2 and r_d[k1] < 2:
                        continue
                    cv = z3.Int(f"c_{d}_{k1}_{k2}")
                    s.add(cv >= 0)
                    c_vars[(d, k1, k2)] = cv
                    d_c_list.append(cv)
        if not d_c_list:
            return False
        s.add(z3.Sum(d_c_list) == (d - 1) * n_d[d])

    for k in r_degs:
        lhs = [a * r_ka[(k, a)] for a in range(1, min(k, du) + 1) if (k, a) in r_ka]
        rhs = []
        for (d, k1, k2), cv in c_vars.items():
            mult = (1 if k1 == k else 0) + (1 if k2 == k else 0)
            if mult > 0:
                rhs.append(mult * cv)
        s.add((z3.Sum(lhs) if lhs else 0) == (z3.Sum(rhs) if rhs else 0))

    for d in n_degs:
        pairs_with_d = sum(pv for (a, b), pv in p_map.items() if a == d or b == d)
        for k in r_degs:
            ce_terms = []
            for (d2, k1, k2), cv in c_vars.items():
                if d2 != d:
                    continue
                mult = (1 if k1 == k else 0) + (1 if k2 == k else 0)
                if mult > 0:
                    ce_terms.append(mult * cv)
            if ce_terms:
                s.add(z3.Sum(ce_terms) <= pairs_with_d * r_d[k])

    h_vars: dict[tuple[int, int, int], z3.ArithRef] = {}
    for i1, k1 in enumerate(r_degs):
        for i2, k2 in enumerate(r_degs[i1:], start=i1):
            for k3 in r_degs[i2:]:
                if k1 + k2 + k3 <= s_max:
                    if k1 == k2 == k3 and r_d[k1] < 3:
                        continue
                    if k1 == k2 and r_d[k1] < 2:
                        continue
                    if k2 == k3 and r_d[k2] < 2:
                        continue
                    hv = z3.Int(f"h_{k1}_{k2}_{k3}")
                    s.add(hv >= 0)
                    h_vars[(k1, k2, k3)] = hv

    s.add((z3.Sum(list(h_vars.values())) if h_vars else 0) == t_r)

    for k in r_degs:
        lhs_b = [(k - a) * r_ka[(k, a)] for a in range(0, min(k, du) + 1) if (k, a) in r_ka and k - a > 0]
        rhs_b = []
        for (k1, k2, k3), hv in h_vars.items():
            mult = (1 if k1 == k else 0) + (1 if k2 == k else 0) + (1 if k3 == k else 0)
            if mult > 0:
                rhs_b.append(mult * hv)
        s.add((z3.Sum(lhs_b) if lhs_b else 0) == (z3.Sum(rhs_b) if rhs_b else 0))

    for idx1, k1 in enumerate(r_degs):
        for k2 in r_degs[idx1:]:
            he_terms = []
            for (d, c1, c2), cv in c_vars.items():
                if c1 == k1 and c2 == k2:
                    he_terms.append(cv)
            for (t1, t2, t3), hv in h_vars.items():
                if k1 == k2:
                    mc = (1 if t1 == k1 else 0) + (1 if t2 == k1 else 0) + (1 if t3 == k1 else 0)
                    eu = 3 if mc == 3 else (1 if mc == 2 else 0)
                else:
                    ca = (1 if t1 == k1 else 0) + (1 if t2 == k1 else 0) + (1 if t3 == k1 else 0)
                    cb = (1 if t1 == k2 else 0) + (1 if t2 == k2 else 0) + (1 if t3 == k2 else 0)
                    eu = ca * cb
                if eu > 0:
                    he_terms.append(eu * hv)
            cap = (r_d[k1] * (r_d[k1] - 1)) // 2 if k1 == k2 else r_d[k1] * r_d[k2]
            if he_terms:
                s.add(z3.Sum(he_terms) <= cap)

    return s.check() == z3.sat


def is_partition_feasible_second_order_z3(n_pos: int, target_t: int, counts: dict[int, int]) -> bool:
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

    feasible_configs: dict[int, tuple[list[tuple[int, int]], list[tuple[int, ...]]]] = {}
    for du in degs:
        avail_degs = sorted(k for k, v in counts.items() if (v - (1 if k == du else 0)) > 0)
        pair_types = [
            (a, b)
            for idx, a in enumerate(avail_degs)
            for b in avail_degs[idx:]
            if du + a + b <= s_max
        ]
        all_p = enumerate_pair_configs(pair_types, du)
        good_p = [
            pt for pt in all_p
            if is_vertex_p_config_feasible_z3(n_pos, target_t, counts, du, pair_types, pt)
        ]
        if not good_p:
            return False
        feasible_configs[du] = (pair_types, good_p)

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
                    eu = 3 if mc == 3 else (1 if mc == 2 else 0)
                else:
                    ca = (1 if t[0] == a else 0) + (1 if t[1] == a else 0) + (1 if t[2] == a else 0)
                    cb = (1 if t[0] == b else 0) + (1 if t[1] == b else 0) + (1 if t[2] == b else 0)
                    eu = ca * cb
                if eu > 0:
                    e_terms.append(eu * yv)
            cap = (counts[a] * (counts[a] - 1)) // 2 if a == b else counts[a] * counts[b]
            if e_terms:
                s.add(z3.Sum(e_terms) <= cap)

    for du in degs:
        pair_types, good_p = feasible_configs[du]
        w_vars = [z3.Int(f"w_{du}_{idx}") for idx in range(len(good_p))]
        for wv in w_vars:
            s.add(wv >= 0)
        s.add(z3.Sum(w_vars) == counts[du])

        p_idx_map = {pt_ab: idx for idx, pt_ab in enumerate(pair_types)}
        for t in tri_types:
            mk = (1 if t[0] == du else 0) + (1 if t[1] == du else 0) + (1 if t[2] == du else 0)
            if mk == 0:
                continue
            rem = list(t)
            rem.remove(du)
            ab = (min(rem[0], rem[1]), max(rem[0], rem[1]))
            if ab not in p_idx_map:
                s.add(y[t] == 0)
                continue
            j_ab = p_idx_map[ab]
            lhs_w = [good_p[c_i][j_ab] * w_vars[c_i] for c_i in range(len(good_p)) if good_p[c_i][j_ab] > 0]
            s.add((z3.Sum(lhs_w) if lhs_w else 0) == mk * y[t])

    return s.check() == z3.sat


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--pkg-dir", default=str(here))
    ap.add_argument("--quick-self-test", action="store_true")
    args = ap.parse_args()
    pkg = pathlib.Path(args.pkg_dir)
    ds = json.loads((pkg / "a400028_exact_and_witnesses_20261226.json").read_text(encoding="utf-8"))
    t0 = time.monotonic()
    checked = 0
    for row in ds["entries"]:
        trs = row["witness"]
        if not trs:
            require(int(row["n"]) < 3, f"Unexpected empty witness at n={row['n']}")
            checked += 1
            continue
        cnts = dict(verify_witness_graph(int(row["n"]), trs))
        ok = is_partition_feasible_second_order_z3(sum(cnts.values()), len(trs), cnts)
        require(ok, f"FALSE PRUNING on witness n={row['n']} T={len(trs)} cnts={cnts}!")
        checked += 1
    require(checked == 36, f"Expected 36 witnesses, got {checked}")
    print(f"SECOND_ORDER_ZERO_FALSE_PRUNING_OK count={checked}/36 sec={time.monotonic()-t0:.2f}s")

    z3_old = json.loads((pkg / "certificates/nr_coupled_exact_z3_results_20270101.json").read_text(encoding="utf-8"))
    target_items = list(z3_old["targets"].items())
    if args.quick_self_test:
        target_items = [(k, v) for (k, v) in target_items if k == "n=32,T=59"]
    for key, info in target_items:
        old_surv = info["survivors"]
        if not old_surv:
            continue
        new_surv = []
        ts = time.monotonic()
        for sv in old_surv:
            cnts = {int(k): int(v) for k, v in sv["counts"].items()}
            if is_partition_feasible_second_order_z3(int(sv["n_pos"]), int(info["target_t"]), cnts):
                new_surv.append(sv)
        print(f"  {key}: {len(old_surv)} -> {len(new_surv)} ({time.monotonic()-ts:.2f}s) remaining={new_surv}")
        if key == "n=32,T=59":
            require(len(new_surv) == 1 and new_surv[0]["counts"] == {"6": 18, "5": 13, "4": 1}, "Expected unique 6^18 5^13 4^1 survivor on (32,59)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
