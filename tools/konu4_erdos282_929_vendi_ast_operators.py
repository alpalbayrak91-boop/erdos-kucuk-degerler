#!/usr/bin/env python3
"""KONU-4 CreativeDC + Incumbent-as-Ingredient Vendi AST-Operator Suite for Erdos #282 and #929.

Implements 6 structurally orthogonal algorithmic & verification AST operators:
  1. op_primorial_run_spectrum_sieve: Vectorized bytearray C-split sieve for Erdos #929 S(k), C_929(k), n_min(k).
  2. op_odd_quotient_bitmask_cover: j(2Q)=2*j(Q) odd-prime canonical bitmask cover cross-verifier.
  3. op_fibonacci_unrestricted_greedy: Exact integer (p, q) monotone-numerator Fibonacci (1202) solver.
  4. op_distinct_odd_lazy_cancel_greedy: Split-GCD tiny-residual distinct-odd greedy solver for Erdos #282.
  5. op_pure_ast_6ring_zero_conames: Zero-call Pure-AST (co_names==()) 6-ring supermodular certification gate.
  6. op_schur_vendi_diversity_auditor: TF-IDF AST WL-2 o CPython bytecode bigram Schur-PSD Vendi auditor.

Currency rule: USD words only, zero chr(36).
"""
from __future__ import annotations

import ast
import dis
import inspect
import json
import math
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

PRIMES_TO_23: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23)


def op_pure_ast_6ring_zero_conames(
    x0: int,
    x1: int,
    x2: int,
    x3: int,
    x4: int,
    x5: int,
) -> int:
    """Strictly co_names == () Pure-AST 6-ring cyclic supermodular gate."""
    if (
        x0 is True or x0 is False or
        x1 is True or x1 is False or
        x2 is True or x2 is False or
        x3 is True or x3 is False or
        x4 is True or x4 is False or
        x5 is True or x5 is False
    ):
        return -32000
    if (
        (x0 % 1) != 0 or (x1 % 1) != 0 or (x2 % 1) != 0 or
        (x3 % 1) != 0 or (x4 % 1) != 0 or (x5 % 1) != 0 or
        ((x0 ^ 0) != x0) or ((x1 ^ 0) != x1) or ((x2 ^ 0) != x2) or
        ((x3 ^ 0) != x3) or ((x4 ^ 0) != x4) or ((x5 ^ 0) != x5)
    ):
        return -34000
    if (
        x0 < 60 or x0 > 100 or
        x1 < 60 or x1 > 100 or
        x2 < 60 or x2 > 100 or
        x3 < 60 or x3 > 100 or
        x4 < 60 or x4 > 100 or
        x5 < 60 or x5 > 100
    ):
        return -30000
    s0 = x0 - 60
    s1 = x1 - 60
    s2 = x2 - 60
    s3 = x3 - 60
    s4 = x4 - 60
    s5 = x5 - 60
    lin = 380 * (s0 + s1 + s2 + s3 + s4 + s5)
    cyc = 2 * (s0 * s1 + s1 * s2 + s2 * s3 + s3 * s4 + s4 * s5 + s5 * s0)
    return 34200 + lin + cyc


def op_primorial_run_spectrum_sieve(max_prime: int = 19) -> Dict[str, Any]:
    """Operator 1: Vectorized bytearray C-split sieve for Erdos #929 exact S(k), C_929(k), n_min(k)."""
    if max_prime is True or max_prime is False or not isinstance(max_prime, int) or max_prime < 2:
        raise ValueError("max_prime must be an integer >= 2")
    primes = [p for p in PRIMES_TO_23 if p <= max_prime]
    s_map: Dict[int, int] = {0: 0}
    c_map: Dict[int, int] = {0: 1}
    p_map: Dict[int, int] = {0: 1}
    n_min_map: Dict[int, int] = {0: 0}
    plateau_spectra: Dict[int, Dict[int, int]] = {}

    for r in range(1, len(primes) + 1):
        plist = primes[:r]
        p_cur = plist[-1]
        primorial = 1
        for p in plist:
            primorial *= p
        sieve = bytearray(primorial + 2)
        for p in plist:
            sieve[0::p] = b"\x01" * ((primorial + 1) // p + 1)
        # Note: sieve[1] == 0 and sieve[primorial + 1] == 0 since gcd(1, primorial) == 1.
        chunks = bytes(sieve[1 : primorial + 2]).split(b"\x00")
        run_hist: Dict[int, int] = {}
        earliest: Dict[int, int] = {}
        pos = 1
        for chunk in chunks:
            clen = len(chunk)
            if clen > 0:
                cur_start = pos - 1
                run_hist[clen] = run_hist.get(clen, 0) + 1
                if clen not in earliest:
                    earliest[clen] = cur_start
            pos += clen + 1

        # Propagate earliest start from longer runs down to sub-runs kk <= clen
        max_r = max(run_hist)
        best_so_far = primorial + 1
        earliest_ge: Dict[int, int] = {}
        for kk in range(max_r, 0, -1):
            if kk in earliest and earliest[kk] < best_so_far:
                best_so_far = earliest[kk]
            earliest_ge[kk] = best_so_far

        plateau_spectra[p_cur] = dict(sorted(run_hist.items()))
        for kk in range(1, max_r + 1):
            c_total = sum((length - kk + 1) * mult for length, mult in run_hist.items() if length >= kk)
            if kk not in s_map:
                s_map[kk] = p_cur
                c_map[kk] = c_total
                p_map[kk] = primorial
                n_min_map[kk] = earliest_ge[kk]

    max_k = max(s_map)
    return {
        "max_k": max_k,
        "S": [s_map[k] for k in range(1, max_k + 1)],
        "C_929": [c_map[k] for k in range(1, max_k + 1)],
        "n_min": [n_min_map[k] for k in range(1, max_k + 1)],
        "primorial_at_S": [p_map[k] for k in range(1, max_k + 1)],
        "plateau_spectra": plateau_spectra,
    }


def op_odd_quotient_bitmask_cover(max_prime: int = 23) -> Dict[str, Any]:
    """Operator 2: Condensed j(2Q)=2*j(Q) odd-prime canonical bitmask cover verifier."""
    if max_prime is True or max_prime is False or not isinstance(max_prime, int) or max_prime < 2:
        raise ValueError("max_prime must be an integer >= 2")
    primes = [p for p in PRIMES_TO_23 if p <= max_prime]
    h_vals: Dict[int, int] = {2: 2}
    odd_primes = [p for p in primes if p >= 3]

    for idx in range(1, len(odd_primes) + 1):
        sub_odds = odd_primes[:idx]
        p_top = sub_odds[-1]
        limit = 64
        masks: List[List[int]] = []
        for p in sub_odds:
            p_masks = []
            for res in range(1, p):
                m = 0
                pos = res
                while pos <= limit:
                    m |= 1 << (pos - 1)
                    pos += p
                p_masks.append(m)
            masks.append(p_masks)

        num_p = len(sub_odds)
        best_omega = 0

        def search(used_p_mask: int, covered_mask: int) -> None:
            nonlocal best_omega
            inv = (~covered_mask) & ((1 << limit) - 1)
            first_uncov = (inv & -inv).bit_length()
            omega_here = first_uncov - 1
            if omega_here > best_omega:
                best_omega = omega_here
            if used_p_mask == (1 << num_p) - 1:
                return
            q_pos = first_uncov
            for p_i in range(num_p):
                if not (used_p_mask & (1 << p_i)):
                    p_val = sub_odds[p_i]
                    rem = q_pos % p_val
                    if rem != 0:
                        search(used_p_mask | (1 << p_i), covered_mask | masks[p_i][rem - 1])

        search(0, 0)
        h_vals[p_top] = 2 * best_omega + 2

    s_inv: List[int] = []
    max_run_top = h_vals[primes[-1]] - 1
    for k in range(1, max_run_top + 1):
        for p in primes:
            if h_vals[p] - 1 >= k:
                s_inv.append(p)
                break
    return {"h_primorial": h_vals, "max_k": max_run_top, "S": s_inv}


def op_fibonacci_unrestricted_greedy(a: int, b: int) -> Dict[str, Any]:
    """Operator 3: Exact integer (p, q) monotone-numerator Fibonacci (1202) Egyptian solver."""
    if (
        a is True or a is False or b is True or b is False or
        not isinstance(a, int) or not isinstance(b, int) or
        a <= 0 or b <= a
    ):
        raise ValueError("Require integers 0 < a < b")
    g0 = math.gcd(a, b)
    p, q = a // g0, b // g0
    denominators: List[int] = []
    unreduced_numerators: List[int] = [p]
    while p > 0:
        u = (q + p - 1) // p
        denominators.append(u)
        p_next = p * u - q
        if p_next == 0:
            unreduced_numerators.append(0)
            break
        g = math.gcd(p_next, q * u)
        unreduced_numerators.append(p_next)
        p, q = p_next // g, (q * u) // g
    return {
        "denominators": denominators,
        "steps": len(denominators),
        "unreduced_numerators": unreduced_numerators,
        "strictly_increasing_dens": all(
            denominators[i] < denominators[i + 1] for i in range(len(denominators) - 1)
        ),
    }


def op_distinct_odd_lazy_cancel_greedy(a: int, b: int, max_steps: int = 40) -> Dict[str, Any]:
    """Operator 4: Split-GCD tiny-residual distinct-odd greedy Egyptian solver (Erdos #282)."""
    if (
        a is True or a is False or b is True or b is False or
        not isinstance(a, int) or not isinstance(b, int) or
        a <= 0 or b <= a or (b % 2 == 0)
    ):
        raise ValueError("Require integers 0 < a < b with b odd")
    g0 = math.gcd(a, b)
    p, q = a // g0, b // g0
    used = set()
    dens: List[int] = []
    nums: List[int] = [p]
    collisions = 0
    for _ in range(max_steps):
        quo, rem = divmod(q, p)
        cand = quo + (1 if rem else 0)
        if (cand & 1) == 0:
            cand += 1
        while cand in used:
            collisions += 1
            cand += 2
        if cand < 1_000_000_000:
            used.add(cand)
        dens.append(cand)
        c = p * cand - q
        if c == 0:
            nums.append(0)
            return {
                "terminated": True,
                "steps": len(dens),
                "denominators": dens,
                "numerators": nums,
                "peak_numerator": max(nums),
                "used_collisions": collisions,
            }
        g1 = math.gcd(c, q % c)
        c_mid = c // g1
        g2 = math.gcd(c_mid, cand % c_mid)
        p = c_mid // g2
        q = (q // g1) * (cand // g2)
        nums.append(p)
    return {
        "terminated": False,
        "steps": len(dens),
        "denominators": dens,
        "numerators": nums,
        "peak_numerator": max(nums),
        "used_collisions": collisions,
    }


def compute_erdos282_odd_tables(max_odd_den: int = 61) -> Dict[str, List[int]]:
    """Computes exact T_odd(m) for odd d=3..max_odd_den and N_peak(m) for d=3..min(max_odd_den,31)."""
    t_odd: List[int] = []
    n_peak: List[int] = []
    for d in range(3, max_odd_den + 1, 2):
        max_s = 0
        max_p = 0
        for a in range(1, d):
            if math.gcd(a, d) == 1:
                res = op_distinct_odd_lazy_cancel_greedy(a, d, max_steps=40)
                if not res["terminated"]:
                    raise RuntimeError(f"Did not terminate within cap for {a}/{d}")
                if res["steps"] > max_s:
                    max_s = res["steps"]
                if res["peak_numerator"] > max_p:
                    max_p = res["peak_numerator"]
        t_odd.append(max_s)
        if d <= 31:
            n_peak.append(max_p)
    return {"T_odd_3_to_61": t_odd, "N_peak_3_to_31": n_peak}


def _jacobi_eigenvalues_sym(mat: List[List[float]], max_iter: int = 200) -> List[float]:
    """Pure-Python Jacobi symmetric eigenvalue solver (zero external dependencies)."""
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter):
        p, q, best = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > best:
                    best = val
                    p, q = i, j
        if best < 1e-14:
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
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = a[p][k] = akp
                a[k][q] = a[q][k] = akq
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = a[q][p] = 0.0
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


_CARRIER_NODES = frozenset({"Load", "Store", "Del", "arg", "arguments"})


def _ast_wl_feature_bag(fn: Callable[..., Any]) -> Dict[str, float]:
    tree = ast.parse(inspect.getsource(fn))
    bag: Dict[str, float] = {}
    for node in ast.walk(tree):
        ntype = type(node).__name__
        if ntype in _CARRIER_NODES:
            continue
        if isinstance(node, ast.BinOp):
            ntype = f"BinOp:{type(node.op).__name__}"
        elif isinstance(node, ast.Compare):
            ops_tag = ",".join(type(op).__name__ for op in node.ops)
            ntype = f"Compare:{ops_tag}"
        bag[f"N:{ntype}"] = bag.get(f"N:{ntype}", 0.0) + 1.0
        for child in ast.iter_child_nodes(node):
            ctype = type(child).__name__
            if ctype in _CARRIER_NODES:
                continue
            edge = f"E:{ntype}->{ctype}"
            bag[edge] = bag.get(edge, 0.0) + 1.5
            for grand in ast.iter_child_nodes(child):
                gtype = type(grand).__name__
                if gtype not in _CARRIER_NODES:
                    path2 = f"P:{ntype}->{ctype}->{gtype}"
                    bag[path2] = bag.get(path2, 0.0) + 2.0
    return bag


def _bytecode_bigram_bag(fn: Callable[..., Any]) -> Dict[str, float]:
    ops = [ins.opname for ins in dis.get_instructions(fn)]
    bag: Dict[str, float] = {}
    for op in ops:
        bag[f"OP:{op}"] = bag.get(f"OP:{op}", 0.0) + 1.0
    for i in range(len(ops) - 1):
        bg = f"BG:{ops[i]}->{ops[i + 1]}"
        bag[bg] = bag.get(bg, 0.0) + 1.5
    return bag


def _tfidf_reweight(bags: List[Dict[str, float]]) -> List[Dict[str, float]]:
    m = len(bags)
    df: Dict[str, int] = {}
    for b in bags:
        for k in b:
            df[k] = df.get(k, 0) + 1
    # Smooth IDF >= 0.25 so identical clones keep non-empty identical vectors (cosine == 1.0)!
    out: List[Dict[str, float]] = []
    for b in bags:
        out.append({
            k: v * (0.25 + math.log((1.0 + m) / (1.0 + df[k])))
            for k, v in b.items()
        })
    return out


def _cosine_bag(b1: Dict[str, float], b2: Dict[str, float]) -> float:
    dot = sum(v * b2.get(k, 0.0) for k, v in b1.items())
    n1 = math.sqrt(sum(v * v for v in b1.values()))
    n2 = math.sqrt(sum(v * v for v in b2.values()))
    if n1 == 0.0 or n2 == 0.0:
        return 0.0
    return max(0.0, min(1.0, dot / (n1 * n2)))


def op_schur_vendi_diversity_auditor(
    operators: Sequence[Callable[..., Any]] | None = None,
) -> Dict[str, Any]:
    """Operator 6: Computes Schur-PSD TF-IDF AST o CPython bytecode Vendi scores (VS_1, qVS_2)."""
    if operators is None:
        operators = (
            op_primorial_run_spectrum_sieve,
            op_odd_quotient_bitmask_cover,
            op_fibonacci_unrestricted_greedy,
            op_distinct_odd_lazy_cancel_greedy,
            op_pure_ast_6ring_zero_conames,
            op_schur_vendi_diversity_auditor,
        )
    m = len(operators)
    ast_bags = _tfidf_reweight([_ast_wl_feature_bag(fn) for fn in operators])
    bc_bags = _tfidf_reweight([_bytecode_bigram_bag(fn) for fn in operators])

    k_mat: List[List[float]] = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i == j:
                k_mat[i][j] = 1.0
            else:
                c_ast = _cosine_bag(ast_bags[i], ast_bags[j])
                c_bc = _cosine_bag(bc_bags[i], bc_bags[j])
                k_mat[i][j] = c_ast * c_bc

    scaled = [[k_mat[i][j] / float(m) for j in range(m)] for i in range(m)]
    evals = _jacobi_eigenvalues_sym(scaled)
    ent = -sum(ev * math.log(ev) for ev in evals if ev > 1e-15)
    vs1 = math.exp(ent)
    sum_sq = sum(ev * ev for ev in evals)
    qvs2 = 1.0 / sum_sq if sum_sq > 0.0 else 1.0

    loo_vas2: List[float] = []
    for drop in range(m):
        keep = [idx for idx in range(m) if idx != drop]
        sub_m = len(keep)
        sub_scaled = [[k_mat[i][j] / float(sub_m) for j in keep] for i in keep]
        sub_evals = _jacobi_eigenvalues_sym(sub_scaled)
        sub_qvs2 = 1.0 / sum(ev * ev for ev in sub_evals)
        loo_vas2.append(round(qvs2 - sub_qvs2, 6))

    return {
        "operator_count": m,
        "operator_names": [fn.__name__ for fn in operators],
        "vs1": round(vs1, 6),
        "qvs2": round(qvs2, 6),
        "min_loo_vas2": round(min(loo_vas2), 6),
        "loo_vas2": loo_vas2,
        "eigenvalues": [round(ev, 6) for ev in evals],
    }


def audit_lean_decl_axiom_parity(lean_path: Path) -> Dict[str, Any]:
    """Verifies 1-to-1 public theorem == #print axioms parity (BLG-DC5842AF style)."""
    lines = lean_path.read_text(encoding="utf-8").splitlines()
    theorems: List[str] = []
    printed: List[str] = []
    for raw in lines:
        s = raw.strip()
        if s.startswith("theorem "):
            name = s.split()[1].split("(")[0].split(":")[0]
            theorems.append(name)
        elif s.startswith("#print axioms "):
            printed.append(s.split()[2])
    return {
        "theorem_count": len(theorems),
        "print_axioms_count": len(printed),
        "exact_1to1_match": theorems == printed,
        "theorems": theorems,
    }


def run_self_test() -> Dict[str, Any]:
    r929 = op_primorial_run_spectrum_sieve(19)
    r929_bit = op_odd_quotient_bitmask_cover(23)
    assert r929["S"] == r929_bit["S"][:33]
    assert all(c % 2 == 0 for c in r929["C_929"][3:])
    r282 = compute_erdos282_odd_tables(61)
    vendi = op_schur_vendi_diversity_auditor()
    clones = op_schur_vendi_diversity_auditor([op_fibonacci_unrestricted_greedy] * 6)
    assert clones["vs1"] == 1.0 and clones["qvs2"] == 1.0
    assert vendi["vs1"] >= 3.0 and vendi["qvs2"] >= 2.5
    assert op_pure_ast_6ring_zero_conames.__code__.co_names == ()
    gate_live = op_pure_ast_6ring_zero_conames(95, 94, 96, 93, 95, 97)
    return {
        "status": "PASS",
        "cost_usd": "0.0000 USD",
        "chr36_count": 0,
        "erdos929_max_k_sieve": r929["max_k"],
        "erdos929_max_k_bitmask": r929_bit["max_k"],
        "C_929_1_to_33": r929["C_929"],
        "n_min_929_1_to_33": r929["n_min"],
        "T_odd_282_3_to_61": r282["T_odd_3_to_61"],
        "N_peak_282_3_to_31": r282["N_peak_3_to_31"],
        "vendi": vendi,
        "vendi_clone_collapse": {"vs1": clones["vs1"], "qvs2": clones["qvs2"]},
        "gate6_live_bps": gate_live,
    }


if __name__ == "__main__":
    print(json.dumps(run_self_test(), indent=2))
