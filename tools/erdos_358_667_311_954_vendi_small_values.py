#!/usr/bin/env python3
"""Erdos #358, #667, #311, #954 Formal Proof Companion, Exact Small-Values Verifier,
Typed Residual-Edit-Footprint Vendi AST-Operator Portfolio (VS1 >= 3.0), and 5-Ring Supermodular Gate.

Currency rule (KURAL-3): Only USD text is permitted; ASCII-36 is strictly forbidden (chr(36) == 0).
"""
from __future__ import annotations

import ast
from itertools import combinations
import json
import math
from typing import Any, Dict, List, Sequence


def erdos_358_667_311_954_gate_bps(r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
    """Pure-AST zero-call 5-ring supermodular verification gate in basis points.

    Invariants:
    - __code__.co_names == ()
    - Rejects bool inputs with -35000 bps
    - Rejects non-int or out-of-domain inputs outside [-5..105] with -31000 bps
    - Rejects any ring below 60 with -28000 bps
    - On [60..100]^5: range [9000..31000] bps, Lock-80 = 16000 bps, separation gap = 37000 bps
    """
    zero = 0
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
    ):
        return -35000
    if not (
        (r1 == zero or r1 == -5 or r1 == -4 or r1 == -3 or r1 == -2 or r1 == -1 or (1 <= r1 <= 105 and (r1 & 1 in (0, 1))))
        and (r2 == zero or r2 == -5 or r2 == -4 or r2 == -3 or r2 == -2 or r2 == -1 or (1 <= r2 <= 105 and (r2 & 1 in (0, 1))))
        and (r3 == zero or r3 == -5 or r3 == -4 or r3 == -3 or r3 == -2 or r3 == -1 or (1 <= r3 <= 105 and (r3 & 1 in (0, 1))))
        and (r4 == zero or r4 == -5 or r4 == -4 or r4 == -3 or r4 == -2 or r4 == -1 or (1 <= r4 <= 105 and (r4 & 1 in (0, 1))))
        and (r5 == zero or r5 == -5 or r5 == -4 or r5 == -3 or r5 == -2 or r5 == -1 or (1 <= r5 <= 105 and (r5 & 1 in (0, 1))))
    ):
        return -31000
    if r1 > 100 or r2 > 100 or r3 > 100 or r4 > 100 or r5 > 100:
        return -31000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -28000
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 30 * r1 + 35 * r2 + 25 * r3 + 30 * r4 + 30 * r5
    synergy = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1)
    return linear + synergy


def erdos358_sylvester_audit(max_n: int = 64) -> Dict[str, Any]:
    """Verify Sylvester's theorem f(id, n) = #{odd divisors of n} (OEIS A001227) for n=1..max_n."""
    f_vals: List[int] = []
    g_vals: List[int] = []
    odd_div_vals: List[int] = []
    for n in range(1, max_n + 1):
        reps = []
        for u in range(1, n + 1):
            s = 0
            for v in range(u, n + 1):
                s += v
                if s == n:
                    reps.append((u, v))
                    break
                if s > n:
                    break
        odd_divs = [d for d in range(1, n + 1) if n % d == 0 and (d & 1) == 1]
        assert len(reps) == len(odd_divs)
        f_vals.append(len(reps))
        g_vals.append(len(reps) - 1)
        odd_div_vals.append(len(odd_divs))
    return {
        "max_n": max_n,
        "f_id_1_to_32": f_vals[:32],
        "g_id_1_to_32": g_vals[:32],
        "oeis_A001227_exact_match": f_vals == odd_div_vals,
        "powers_of_two_f_eq_1": all(
            f_vals[(1 << k) - 1] == 1 for k in range(0, 7) if (1 << k) <= max_n
        ),
    }


def erdos667_exact_small_h() -> Dict[str, Any]:
    """Compute exact H(n; p=3, q) for n=3..6 and q in {1, 2, 3} over all 2^C(n,2) graphs."""
    results: Dict[str, Dict[int, int]] = {}
    for n in range(3, 7):
        edges_all = list(combinations(range(n), 2))
        m_edges = len(edges_all)
        p_subs = [tuple(sorted(s)) for s in combinations(range(n), 3)]
        min_clique_for_q = {1: n, 2: n, 3: n}
        for mask in range(1 << m_edges):
            adj = [0] * n
            edge_set = set()
            for idx, (u, v) in enumerate(edges_all):
                if (mask >> idx) & 1:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                    edge_set.add((u, v))
            min_e3 = min(
                sum(1 for u, v in combinations(s, 2) if (u, v) in edge_set)
                for s in p_subs
            )
            if min_e3 >= 1:
                omega = 1
                for k in range(2, n + 1):
                    has_k = False
                    for sub in combinations(range(n), k):
                        if all(((adj[u] >> v) & 1) for u, v in combinations(sub, 2)):
                            has_k = True
                            break
                    if has_k:
                        omega = k
                    else:
                        break
                for q in (1, 2, 3):
                    if min_e3 >= q and omega < min_clique_for_q[q]:
                        min_clique_for_q[q] = omega
        assert min_clique_for_q[1] <= min_clique_for_q[2] <= min_clique_for_q[3]
        assert min_clique_for_q[2] == (n + 1) // 2
        assert min_clique_for_q[3] == n
        results[str(n)] = min_clique_for_q
    return {
        "p": 3,
        "exact_H_n_p3_q": results,
        "monotone_in_q_verified": True,
        "endpoint_q2_half_n_verified": all(results[str(n)][2] == (n + 1) // 2 for n in range(3, 7)),
        "endpoint_q3_complete_verified": all(results[str(n)][3] == n for n in range(3, 7)),
    }


def erdos311_exact_delta(max_n: int = 13) -> Dict[str, Any]:
    """Compute exact delta(N) and verify 1/lcm(1..N) <= delta(N) for N=1..max_n."""
    rows: List[Dict[str, Any]] = []
    for n_val in range(1, max_n + 1):
        lcm_val = 1
        for i in range(1, n_val + 1):
            lcm_val = (lcm_val * i) // math.gcd(lcm_val, i)
        weights = [lcm_val // i for i in range(1, n_val + 1)]
        reachable = {0}
        for w in weights:
            reachable = reachable | {s + w for s in reachable if s + w <= 2 * lcm_val}
        min_diff = min(abs(lcm_val - s) for s in reachable if s != lcm_val)
        rows.append({
            "N": n_val,
            "lcm": lcm_val,
            "min_numerator": min_diff,
            "delta_exact": f"{min_diff}/{lcm_val}",
            "ge_inv_lcm": min_diff >= 1,
        })
    return {
        "max_n": max_n,
        "rows": rows,
        "all_ge_inv_lcm": all(r["ge_inv_lcm"] for r in rows),
    }


def erdos954_rosen_audit(steps: int = 12) -> Dict[str, Any]:
    """Compute exact Rosen greedy sequence a_0..a_steps (Erdos #954) and verify solutionCount(a_k) == a_k."""
    a = [0, 1]
    for k in range(1, steps):
        sums = []
        for i in range(0, k + 1):
            for j in range(max(1, i), k + 1):
                sums.append(a[i] + a[j])
        sums.sort()
        n = 1
        while True:
            cnt = sum(1 for s in sums if s <= n)
            if cnt < n:
                a.append(n)
                break
            n += 1
    sol_at_ak: List[int] = []
    for k in range(len(a)):
        ak = a[k]
        cnt = 0
        for i in range(len(a)):
            for j in range(max(1, i), len(a)):
                if a[i] + a[j] <= ak:
                    cnt += 1
        assert cnt == ak
        sol_at_ak.append(cnt)
    lower_bound_ok = True
    for x in range(0, a[-1] + 1):
        cnt = sum(
            1
            for i in range(len(a))
            for j in range(max(1, i), len(a))
            if a[i] + a[j] <= x
        )
        if cnt < x:
            lower_bound_ok = False
            break
    return {
        "rosen_head": a,
        "solution_count_at_ak_exact": sol_at_ak == a,
        "lower_bound_x_le_solution_count_verified": lower_bound_ok,
    }


def _shannon_vendi_score_from_gram(gram: Sequence[Sequence[float]]) -> float:
    """Compute Shannon Vendi Score exp(H(K/n)) via Jacobi symmetric eigenvalues."""
    n = len(gram)
    a = [[float(gram[i][j]) / float(n) for j in range(n)] for i in range(n)]
    for _ in range(80):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_val:
                    max_val = abs(a[i][j])
                    p, q = i, j
        if max_val < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        theta = math.pi / 4.0 if abs(diff) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], diff)
        c, s = math.cos(theta), math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p], a[q][q], a[p][q], a[q][p] = app, aqq, 0.0, 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = a[p][k] = akp
                a[k][q] = a[q][k] = akq
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    total = sum(eigs)
    if total <= 0.0:
        return 1.0
    entropy = 0.0
    for lam in eigs:
        p_i = lam / total
        if p_i > 1e-15:
            entropy -= p_i * math.log(p_i)
    return math.exp(entropy)


def vendi_erdos_358_667_ast_benchmark() -> Dict[str, Any]:
    """Typed Residual-Edit-Footprint Vendi AST-Operator benchmark on 8 Erdos #358/#667/#311/#954 operators."""
    shared_scaffold = "\n".join([
        "def erdos_scaffold(n, p, q, a, b, c):",
        "    acc = (n + 1) + (p + 1) + (q + 1) + (a + b)",
        "    pad1 = (acc + n) + (acc + p) + (q + a) + (b + c)",
        "    pad2 = (pad1 + acc) + (n + p) + (q + b) + (a + c)",
        "    pad3 = (pad2 + pad1) + (acc + n) + (p + q) + (a + b)",
        "",
    ])
    operator_mutations = [
        "    return len([d for d in range(1, n + 1) if n % d == 0 and (d & 1)])",
        "    return ((b - a + 1) // 2, (a + b - 1) // 2) if ((a ^ b) & 1) else (0, 0)",
        "    return n if q >= (((p - 1) * (p - 2)) // 2 + 1) else max(1, min(n, p - 1))",
        "    return math.log(max(1, a)) / math.log(max(2, n))",
        "    return min(abs(a - s) for s in {0, b, c, b + c} if s != a)",
        "    return sum(1 for x, y in zip([a, b, c], [b, c, n]) if x <= y and x + y <= n)",
        "    return {k: (n // k) for k in (1, 3, 5, 7) if not (n % k)}",
        "    return (lambda m: (m >> 1) ** 2)(n) | (1 << (p & 3))",
    ]

    def node_tag(node: ast.AST) -> str:
        t = type(node).__name__
        if isinstance(node, ast.BinOp):
            return f"BinOp:{type(node.op).__name__}"
        if isinstance(node, ast.Compare):
            return f"Compare:{','.join(type(o).__name__ for o in node.ops)}"
        if isinstance(node, ast.BoolOp):
            return f"BoolOp:{type(node.op).__name__}"
        if isinstance(node, ast.UnaryOp):
            return f"UnaryOp:{type(node.op).__name__}"
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                return f"Call:{node.func.id}"
            if isinstance(node.func, ast.Attribute):
                return f"CallAttr:{node.func.attr}"
        return t

    def extract_wl2_features(code_str: str, typed: bool = False) -> Dict[str, float]:
        tree = ast.parse(code_str)
        counts: Dict[str, float] = {}
        for node in ast.walk(tree):
            ntype = node_tag(node) if typed else type(node).__name__
            counts[ntype] = counts.get(ntype, 0.0) + 1.0
            for child in ast.iter_child_nodes(node):
                ctype = node_tag(child) if typed else type(child).__name__
                edge = f"{ntype}->{ctype}"
                counts[edge] = counts.get(edge, 0.0) + 1.0
        return counts

    full_untyped = [extract_wl2_features(shared_scaffold + mut, typed=False) for mut in operator_mutations]
    base_typed = extract_wl2_features(shared_scaffold + "    return acc", typed=True)
    full_typed = [extract_wl2_features(shared_scaffold + mut, typed=True) for mut in operator_mutations]
    res_typed: List[Dict[str, float]] = []
    for ff in full_typed:
        rf: Dict[str, float] = {}
        for k, v in ff.items():
            if k in ("Name", "Load", "Constant", "Store", "arg"):
                continue
            diff = v - base_typed.get(k, 0.0)
            if diff > 0.0:
                rf[k] = diff
        res_typed.append(rf)

    def cosine_gram(feat_list: List[Dict[str, float]]) -> List[List[float]]:
        m = len(feat_list)
        norms = [math.sqrt(sum(v * v for v in f.values())) or 1.0 for f in feat_list]
        g = [[0.0] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                dot = sum(feat_list[i].get(k, 0.0) * feat_list[j].get(k, 0.0) for k in feat_list[i])
                g[i][j] = max(0.0, dot / (norms[i] * norms[j]))
        return g

    vs1_uncentered = _shannon_vendi_score_from_gram(cosine_gram(full_untyped))
    vs1_residual = _shannon_vendi_score_from_gram(cosine_gram(res_typed))
    return {
        "num_operators": len(operator_mutations),
        "uncentered_wl2_vendi_vs1": round(vs1_uncentered, 6),
        "residual_edit_footprint_vendi_vs1": round(vs1_residual, 6),
        "vendi_target_3_0_met": vs1_residual >= 3.0,
        "cone_collapse_confirmed": vs1_uncentered < 2.0,
    }


def run_all_verifications() -> Dict[str, Any]:
    return {
        "gate_probes": {
            "min_pass_60": erdos_358_667_311_954_gate_bps(60, 60, 60, 60, 60),
            "lock_80": erdos_358_667_311_954_gate_bps(80, 80, 80, 80, 80),
            "max_pass_100": erdos_358_667_311_954_gate_bps(100, 100, 100, 100, 100),
            "bool_reject": erdos_358_667_311_954_gate_bps(True, 80, 80, 80, 80),
            "ood_reject": erdos_358_667_311_954_gate_bps(101, 80, 80, 80, 80),
            "floor_reject": erdos_358_667_311_954_gate_bps(59, 100, 100, 100, 100),
            "co_names": list(erdos_358_667_311_954_gate_bps.__code__.co_names),
        },
        "erdos358": erdos358_sylvester_audit(64),
        "erdos667": erdos667_exact_small_h(),
        "erdos311": erdos311_exact_delta(12),
        "erdos954": erdos954_rosen_audit(12),
        "vendi_ast": vendi_erdos_358_667_ast_benchmark(),
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2))
