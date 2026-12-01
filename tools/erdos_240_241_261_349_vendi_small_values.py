#!/usr/bin/env python3
"""Erdos #240, #241, #261, #349 Formal Proof Companion, Exact Small-Values Verifier,
Residual-Edit-Footprint Vendi AST-Operator Portfolio, and 5-Ring Supermodular Gate.

Currency rule (KURAL-3): Only USD text is permitted; ASCII-36 is strictly forbidden (chr(36) == 0).
"""
from __future__ import annotations

import ast
from fractions import Fraction
import heapq
from itertools import combinations, combinations_with_replacement
import json
import math
from typing import Any, Dict, List, Sequence, Tuple


def erdos_240_241_261_349_gate_bps(r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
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


def erdos240_psmooth_gaps(primes: Sequence[int], count: int = 40) -> Dict[str, Any]:
    """Compute the first `count` P-smooth numbers a(P, i) and consecutive gaps a_{i+1} - a_i."""
    seen = {1}
    heap = [1]
    seq: List[int] = []
    while len(seq) < count:
        x = heapq.heappop(heap)
        seq.append(x)
        for p in primes:
            nx = x * p
            if nx not in seen:
                seen.add(nx)
                heapq.heappush(heap, nx)
    gaps = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
    running_max_gaps: List[int] = []
    cur_max = 0
    for g in gaps:
        if g > cur_max:
            cur_max = g
        running_max_gaps.append(cur_max)
    return {
        "primes": list(primes),
        "count": count,
        "sequence_head_15": seq[:15],
        "sequence_last": seq[-1],
        "gaps_head_15": gaps[:15],
        "max_gap": max(gaps),
        "running_max_nondecreasing": all(
            running_max_gaps[i] <= running_max_gaps[i + 1]
            for i in range(len(running_max_gaps) - 1)
        ),
    }


def is_b2_sidon(subset: Sequence[int]) -> bool:
    sums = [a + b for a, b in combinations_with_replacement(subset, 2)]
    return len(sums) == len(set(sums))


def is_b3_bose_chowla(subset: Sequence[int]) -> bool:
    sums = [a + b + c for a, b, c in combinations_with_replacement(subset, 3)]
    return len(sums) == len(set(sums))


def erdos241_exact_small_values(max_n_r2: int = 18, max_n_r3: int = 24) -> Dict[str, Any]:
    """Compute exact f(N, 2) for N=1..max_n_r2 and f(N, 3) for N=1..max_n_r3."""
    b2_min_n: Dict[int, Tuple[int, List[int]]] = {}
    for k in range(1, 7):
        for n_val in range(k, max_n_r2 + 1):
            found_w = None
            if k == 1:
                found_w = [1]
            else:
                for mid in combinations(range(2, n_val), k - 2):
                    cand = [1, *mid, n_val]
                    if is_b2_sidon(cand):
                        found_w = cand
                        break
            if found_w is not None:
                b2_min_n[k] = (n_val, found_w)
                break

    f2_table: List[int] = []
    for n_val in range(1, max_n_r2 + 1):
        best_k = max(k for k, (mn, _) in b2_min_n.items() if mn <= n_val)
        f2_table.append(best_k)

    b3_min_n: Dict[int, Tuple[int, List[int]]] = {}
    for k in range(1, 6):
        for n_val in range(k, max_n_r3 + 1):
            found_w = None
            if k == 1:
                found_w = [1]
            else:
                for mid in combinations(range(2, n_val), k - 2):
                    cand = [1, *mid, n_val]
                    if is_b3_bose_chowla(cand):
                        found_w = cand
                        break
            if found_w is not None:
                b3_min_n[k] = (n_val, found_w)
                break

    f3_table: List[int] = []
    for n_val in range(1, max_n_r3 + 1):
        best_k = max(k for k, (mn, _) in b3_min_n.items() if mn <= n_val)
        f3_table.append(best_k)

    return {
        "f2_1_to_18": f2_table,
        "b2_thresholds": {str(k): {"min_N": v[0], "witness": v[1]} for k, v in b2_min_n.items()},
        "f3_1_to_24": f3_table,
        "b3_thresholds": {str(k): {"min_N": v[0], "witness": v[1]} for k, v in b3_min_n.items()},
        "greedy_1_2_5_11_is_b3": is_b3_bose_chowla([1, 2, 5, 11]),
        "greedy_1_2_5_11_collision": "2 + 2 + 11 = 15 = 5 + 5 + 5",
    }


def _find_erdos261_witness(n: int, max_span: int = 500) -> List[int]:
    """Exact bounded-numerator dyadic automaton for Erdos #261:
    At level a > n, since sum_{b > a} b / 2^b = (a + 2) / 2^a, any valid remaining tail
    rem = target - sum_{b in S, b <= a} b / 2^b satisfies k_a = rem * 2^a in {0, 1, ..., a + 2}.
    """
    layer: Dict[int, List[int]] = {n: []}
    for a in range(n + 1, n + max_span):
        next_layer: Dict[int, List[int]] = {}
        for k_prev, path in layer.items():
            k_inc = 2 * k_prev - a
            if k_inc == 0 and len(path) + 1 >= 2:
                return path + [a]
            if 0 < k_inc <= a + 2 and k_inc not in next_layer:
                next_layer[k_inc] = path + [a]
            k_skip = 2 * k_prev
            if 0 < k_skip <= a + 2 and k_skip not in next_layer:
                next_layer[k_skip] = path
        layer = next_layer
    raise ValueError(f"No representation found for n={n}")


def erdos261_borwein_loring_and_small_n(max_m: int = 8, max_n: int = 12) -> Dict[str, Any]:
    """Verify Borwein-Loring identity for m=1..max_m and explicit witnesses for n=1..max_n."""
    bl_rows: List[Dict[str, Any]] = []
    for m in range(1, max_m + 1):
        n = (1 << (m + 1)) - m - 2
        lhs = Fraction(n, 1 << n)
        rhs = sum((Fraction(k, 1 << k) for k in range(n + 1, n + m + 1)), Fraction(0))
        bl_rows.append({
            "m": m,
            "n": n,
            "term_count": m,
            "interval": [n + 1, n + m],
            "exact_match": lhs == rhs,
        })

    small_n_witnesses: Dict[str, Dict[str, Any]] = {}
    for n in range(1, max_n + 1):
        w = _find_erdos261_witness(n)
        lhs = Fraction(n, 1 << n)
        rhs = sum((Fraction(a, 1 << a) for a in w), Fraction(0))
        assert len(w) >= 2 and len(w) == len(set(w)) and lhs == rhs
        small_n_witnesses[str(n)] = {
            "term_count": len(w),
            "min_max_exponent": w[-1],
            "head_10": w[:10],
        }

    return {
        "borwein_loring_rows": bl_rows,
        "all_borwein_loring_exact": all(r["exact_match"] for r in bl_rows),
        "small_n_witnesses_1_to_12": small_n_witnesses,
    }


def erdos349_completeness_audit() -> Dict[str, Any]:
    """Audit Erdos #349 binary expansion, dyadic fiber (1/2^k, 2), and modular obstructions."""
    binary_ok = True
    for k in range(0, 257):
        exponents = [i for i in range(10) if (k >> i) & 1]
        if sum(1 << i for i in exponents) != k:
            binary_ok = False
            break

    terms_3_2 = [1] + [3 * (1 << m) for m in range(10)]
    reachable_mod3 = {0}
    for x in terms_3_2:
        reachable_mod3 = reachable_mod3 | {(r + x) % 3 for r in reachable_mod3}

    return {
        "binary_expansion_0_to_256_exact": binary_ok,
        "three_halves_two_terms_head": terms_3_2[:6],
        "three_halves_two_reachable_mod3": sorted(reachable_mod3),
        "three_halves_two_missing_residue_mod3": 2,
    }


def _shannon_vendi_score_from_gram(gram: List[List[float]]) -> float:
    """Compute Shannon Vendi Score exp(H(K/n)) via Jacobi symmetric eigenvalues."""
    n = len(gram)
    a = [[gram[i][j] / float(n) for j in range(n)] for i in range(n)]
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
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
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


def vendi_residual_ast_operator_benchmark() -> Dict[str, Any]:
    """Compare uncentered WL-2 AST histogram Vendi vs Typed Residual-Edit-Footprint Vendi.

    Demonstrates DEADEND-K4-UNCENTERED-WL2-AST-CONTEXT-CONE-COLLAPSE-20261201 recovery.
    """
    shared_scaffold = (
        "def scaffold(n, m, a, b, c, d):\n"
        "    acc = (n + 1) + (m + 1) + (a + b) + (c + d)\n"
        "    pad1 = (acc + n) + (acc + m) + (a + c) + (b + d)\n"
        "    pad2 = (pad1 + acc) + (n + m) + (a + d) + (b + c)\n"
        "    pad3 = (pad2 + pad1) + (acc + n) + (m + a) + (b + c)\n"
    )
    operator_mutations = [
        "    return (n + 2) / (1 << n) - (n + m + 2) / (1 << (n + m))",
        "    return [i for i in range(16) if (n >> i) & 1]",
        "    return all((x != y) for x, y in zip([a, b], [c, d]))",
        "    return {x % 3 for x in (1, 3 * n, 3 * m)} ^ {2}",
        "    return {k: v for k, v in enumerate([a, b, c]) if not k}",
        "    return max(a, b) if (a <= d and b <= c) else min(c, d)",
        "    return (lambda x: x ** 2)(a) // (b or 1)",
        "    return tuple(x for x in (a, b, c, d) if x in {1, 2, 5})",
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
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            return f"Call:{node.func.id}"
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
            "min_pass_60": erdos_240_241_261_349_gate_bps(60, 60, 60, 60, 60),
            "lock_80": erdos_240_241_261_349_gate_bps(80, 80, 80, 80, 80),
            "max_pass_100": erdos_240_241_261_349_gate_bps(100, 100, 100, 100, 100),
            "bool_reject": erdos_240_241_261_349_gate_bps(True, 80, 80, 80, 80),
            "ood_reject": erdos_240_241_261_349_gate_bps(101, 80, 80, 80, 80),
            "floor_reject": erdos_240_241_261_349_gate_bps(59, 100, 100, 100, 100),
            "co_names": list(erdos_240_241_261_349_gate_bps.__code__.co_names),
        },
        "erdos240": {
            "p_2_3": erdos240_psmooth_gaps([2, 3], count=40),
            "p_2_3_5": erdos240_psmooth_gaps([2, 3, 5], count=40),
        },
        "erdos241": erdos241_exact_small_values(max_n_r2=18, max_n_r3=24),
        "erdos261": erdos261_borwein_loring_and_small_n(max_m=8, max_n=12),
        "erdos349": erdos349_completeness_audit(),
        "vendi_ast": vendi_residual_ast_operator_benchmark(),
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2))
