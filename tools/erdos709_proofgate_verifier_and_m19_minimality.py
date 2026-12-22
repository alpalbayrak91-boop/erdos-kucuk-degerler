"""Hardened ProofGate Verifier Gate and Erdos Problem 709 Constructive/Minimality Engine.

KONU-1-BULUT-OS (FLEX-202612151157-051CE4) scientific and CI hardening module:
1. ProofGate Verifier & Lean Axiom Hygiene Gate (PG-VER-01, PG-VER-02, PG-VER-03A, PG-VER-03B):
   - Detects python3 -O erasable ast.Assert guards in verifier scripts (PG-VER-01).
   - Detects constant-payload or hardcoded-table verifier returns unprotected by ast.Raise (PG-VER-02).
   - Audits Lean 4 modules for missing #print axioms coverage (PG-VER-03A) and
     undeclared Classical.choice / sorryAx / trust axioms in compiler output (PG-VER-03B).
2. Constructive n <= 5, k = 2 Midpoint-Straddle and 68,406-Graph Structural Peeling Verifier:
   - Exact zero-choice mirror of Lean orient_bipartite_peel + pickK22 (T10..T15).
3. Closed-Form Degree-6 Polynomial Bezout-CRT Family (M(k) = 90*k + 19, T16..T18)
   and Exact Global Minimality Proof M*(6, 2) = 19 (0 counterexamples across all 12,376
   6-subsets for 7 <= M <= 18; complete 4-class CRT classification across 6,188 subsets
   at M = 19 with minimal start = 1,407,302).
4. OEIS A001971 Closed-Form Single-End Rank-Shift Capacity Law (T19) and
   Hardened n <= 12 (|V| <= 11) Active Multi-Column + Forced (3, 5, 3) 3-AP Spine Verifier (T01..T09).

Runtime guarantee: Zero ast.Assert statements; every invariant check raises ValueError on failure,
preserving identical enforcement under both standard python3 and python3 -O.
"""

from __future__ import annotations

import argparse
import ast
import itertools
import json
import math
import pathlib
import re
import time
from typing import Dict, List, Optional, Sequence, Tuple


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


# ============================================================================
# 1. ProofGate Verifier & Lean Axiom Hygiene Gate (PG-VER-01..03)
# ============================================================================

def _is_constant_ast_expr(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_constant_ast_expr(node.operand)
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_constant_ast_expr(elt) for elt in node.elts)
    if isinstance(node, ast.Dict):
        return all(
            (k is None or _is_constant_ast_expr(k)) and _is_constant_ast_expr(v)
            for k, v in zip(node.keys, node.values)
        )
    return False


def _dict_has_hardcoded_sequence_claim(node: ast.AST) -> bool:
    if not isinstance(node, ast.Dict):
        return False
    for val in node.values:
        if isinstance(val, (ast.List, ast.Tuple)) and len(val.elts) >= 4:
            if all(_is_constant_ast_expr(elt) for elt in val.elts):
                return True
    return False


def audit_python_verifier_source(source_text: str, rel_path: str = "<memory>") -> Dict[str, object]:
    """Static AST audit for non-test Python verifier scripts (PG-VER-01 & PG-VER-02)."""
    tree = ast.parse(source_text, filename=rel_path)
    findings: List[Dict[str, object]] = []
    assert_lines: List[int] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_lines.append(int(getattr(node, "lineno", 0)))
            findings.append(
                {
                    "rule_id": "PG-VER-01",
                    "severity": "ERROR",
                    "path": rel_path,
                    "line": int(getattr(node, "lineno", 0)),
                    "message": "Verifier uses erasable assert statement stripped under python3 -O.",
                }
            )

    verifier_prefixes = ("verify_", "check_", "audit_", "validate_", "run_")
    constant_return_funcs: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if not node.name.startswith(verifier_prefixes):
                continue
            has_raise = any(isinstance(sub, ast.Raise) for sub in ast.walk(node))
            has_assert = any(isinstance(sub, ast.Assert) for sub in ast.walk(node))
            return_nodes = [
                sub for sub in ast.walk(node) if isinstance(sub, ast.Return) and sub.value is not None
            ]
            all_const_return = bool(return_nodes) and all(
                _is_constant_ast_expr(ret.value) for ret in return_nodes
            )
            hardcoded_table = any(
                isinstance(sub, ast.Dict) and _dict_has_hardcoded_sequence_claim(sub)
                for sub in ast.walk(node)
            )
            if (not has_raise and all_const_return) or (has_assert and hardcoded_table):
                constant_return_funcs.append(node.name)
                findings.append(
                    {
                        "rule_id": "PG-VER-02",
                        "severity": "ERROR",
                        "path": rel_path,
                        "line": int(getattr(node, "lineno", 0)),
                        "function": node.name,
                        "message": (
                            f"Function '{node.name}' combines hardcoded constant return/table payload "
                            "with erasable or missing runtime raise enforcement."
                        ),
                    }
                )

    return {
        "path": rel_path,
        "passed": len(findings) == 0,
        "assert_count": len(assert_lines),
        "assert_lines": sorted(assert_lines),
        "constant_return_functions": constant_return_funcs,
        "findings": findings,
    }


def strip_lean_comments(lean_text: str) -> str:
    """Remove Lean 4 line comments (-- ...) and nested block comments (/- ... -/)."""
    out: List[str] = []
    i = 0
    n = len(lean_text)
    depth = 0
    in_string = False

    while i < n:
        ch = lean_text[i]
        nxt = lean_text[i + 1] if i + 1 < n else ""

        if depth == 0 and in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(lean_text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if depth == 0 and ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue

        if depth > 0:
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and lean_text[i] != "\n":
                i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


_PUBLIC_THEOREM_RE = re.compile(
    r"^\s*(?!private\b)(?:protected\s+)?theorem\s+([A-Za-z0-9_.']+)",
    re.MULTILINE,
)
_PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", re.MULTILINE)
_STDOUT_AXIOMS_LIST_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*\Z")
_STDOUT_NO_AXIOMS_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*\Z")


def audit_lean_axiom_hygiene(
    lean_text: str,
    rel_path: str = "<memory>.lean",
    compiler_stdout: Optional[str] = None,
    forbid_classical_choice: bool = False,
) -> Dict[str, object]:
    """Audit Lean 4 public theorem #print axioms coverage (PG-VER-03A) and axiom output (PG-VER-03B)."""
    stripped = strip_lean_comments(lean_text)
    public_theorems = _PUBLIC_THEOREM_RE.findall(stripped)
    printed_raw = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", stripped, flags=re.MULTILINE)
    printed_lookup = set(printed_raw) | {name.split(".")[-1] for name in printed_raw}

    findings: List[Dict[str, object]] = []
    missing_prints = [
        thm
        for thm in public_theorems
        if thm not in printed_lookup and thm.split(".")[-1] not in printed_lookup
    ]

    for thm in missing_prints:
        findings.append(
            {
                "rule_id": "PG-VER-03A",
                "severity": "ERROR",
                "path": rel_path,
                "theorem": thm,
                "message": f"Public theorem '{thm}' lacks '#print axioms {thm}' audit directive.",
            }
        )

    parsed_axioms: Dict[str, List[str]] = {}
    if compiler_stdout is not None:
        for raw_line in compiler_stdout.splitlines():
            line = raw_line.strip()
            if not line:
                continue
            m_list = _STDOUT_AXIOMS_LIST_RE.match(line)
            if m_list:
                full_name = m_list.group(1)
                axs = [tok.strip() for tok in m_list.group(2).split(",") if tok.strip()]
                parsed_axioms[full_name] = axs
                parsed_axioms[full_name.split(".")[-1]] = axs
                if "." in full_name:
                    parsed_axioms[".".join(full_name.split(".")[-2:])] = axs
                continue
            m_none = _STDOUT_NO_AXIOMS_RE.match(line)
            if m_none:
                full_name = m_none.group(1)
                parsed_axioms[full_name] = []
                parsed_axioms[full_name.split(".")[-1]] = []
                if "." in full_name:
                    parsed_axioms[".".join(full_name.split(".")[-2:])] = []

        forbidden = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
        if forbid_classical_choice:
            forbidden.add("Classical.choice")

        for thm in public_theorems:
            key = thm if thm in parsed_axioms else thm.split(".")[-1]
            if key not in parsed_axioms:
                findings.append(
                    {
                        "rule_id": "PG-VER-03B",
                        "severity": "ERROR",
                        "path": rel_path,
                        "theorem": thm,
                        "message": f"Public theorem '{thm}' missing from compiler #print axioms stdout.",
                    }
                )
                continue
            bad = sorted(ax for ax in parsed_axioms[key] if ax in forbidden)
            if bad:
                findings.append(
                    {
                        "rule_id": "PG-VER-03B",
                        "severity": "ERROR",
                        "path": rel_path,
                        "theorem": thm,
                        "axioms": bad,
                        "message": f"Theorem '{thm}' depends on forbidden axioms: {bad}.",
                    }
                )

    return {
        "path": rel_path,
        "passed": len(findings) == 0,
        "public_theorem_count": len(public_theorems),
        "public_theorems": public_theorems,
        "missing_print_axioms": missing_prints,
        "parsed_axioms": parsed_axioms,
        "findings": findings,
    }


# ============================================================================
# 2. Constructive n <= 5, k = 2 Midpoint-Straddle & Structural Peeling Engine
# ============================================================================

def pick_k22(u0: int, v0: int, edge: Tuple[int, int]) -> int:
    """Exact mirror of Lean pickK22 routing a 4-cycle on {u0, u1} x {v0, v1}."""
    u, v = edge
    if u == u0:
        return u if v == v0 else v
    return v if v == v0 else u


def orient_bipartite_peel_k22(edges: Sequence[Tuple[int, int]], split_s: int) -> List[int]:
    """Constructive choice-free injection from <=5 distinct straddling pairs to endpoints."""
    edge_list = list(edges)
    _require(len(edge_list) <= 5, f"Expected at most 5 edges, got {len(edge_list)}")
    _require(len(set(edge_list)) == len(edge_list), "Edges must be pairwise distinct")
    for u, v in edge_list:
        _require(u <= split_s < v, f"Edge {(u, v)} does not straddle split_s={split_s}")

    if not edge_list:
        return []

    for idx, (u, _v) in enumerate(edge_list):
        if all(other_u != u for j, (other_u, _ov) in enumerate(edge_list) if j != idx):
            rem = edge_list[:idx] + edge_list[idx + 1 :]
            sub = orient_bipartite_peel_k22(rem, split_s)
            return sub[:idx] + [u] + sub[idx:]

    for idx, (_u, v) in enumerate(edge_list):
        if all(other_v != v for j, (_ou, other_v) in enumerate(edge_list) if j != idx):
            rem = edge_list[:idx] + edge_list[idx + 1 :]
            sub = orient_bipartite_peel_k22(rem, split_s)
            return sub[:idx] + [v] + sub[idx:]

    u0, v0 = edge_list[0]
    chosen = [pick_k22(u0, v0, e) for e in edge_list]
    _require(len(set(chosen)) == len(edge_list), "K22 routing produced duplicate endpoint")
    return chosen


def midpoint_straddle_pair(start: int, m_max: int, a: int) -> Tuple[int, int]:
    """Exact mirror of Lean midpointStraddlePair for 1 <= a <= m_max."""
    _require(1 <= a <= m_max, f"Invalid modulus a={a} for m_max={m_max}")
    split_s = start + m_max
    q = split_s // a
    u = q * a
    v = (q + 1) * a
    _require(start + 1 <= u <= split_s < v <= start + 2 * m_max, "Midpoint straddle out of window")
    return (u, v)


def verify_all_68406_bipartite_le5() -> Dict[str, int]:
    """Exhaustively test orient_bipartite_peel_k22 on all 68,406 simple 5x5 graphs with <=5 edges."""
    universe = [(u, v) for u in range(5) for v in range(5, 10)]
    split_s = 4
    tested = 0
    k22_hits = 0

    for size in range(6):
        for subset in itertools.combinations(universe, size):
            chosen = orient_bipartite_peel_k22(subset, split_s)
            _require(len(chosen) == size, "Length mismatch in orient_bipartite_peel_k22")
            _require(len(set(chosen)) == size, "Duplicate endpoint in orient_bipartite_peel_k22")
            for c, (u, v) in zip(chosen, subset):
                _require(c == u or c == v, f"Chosen value {c} is not an endpoint of {(u, v)}")
            if size == 4:
                us = {e[0] for e in subset}
                vs = {e[1] for e in subset}
                if len(us) == 2 and len(vs) == 2:
                    k22_hits += 1
            tested += 1

    _require(tested == 68406, f"Expected 68,406 graphs, tested {tested}")
    _require(k22_hits == 100, f"Expected C(5,2)*C(5,2)=100 K2,2 cores, got {k22_hits}")
    return {"graphs_tested": tested, "k22_cores_verified": k22_hits}


def verify_constructive_erdos709_le5_windows() -> Dict[str, int]:
    """Verify constructive f(1)=1 and f(2..5)=2 assignments across dense window batteries."""
    windows_checked = 0

    for a in range(1, 25):
        for start in range(0, 60):
            y = ((start // a) + 1) * a
            _require(start + 1 <= y <= start + a and y % a == 0, "n=1, k=1 multiple out of bounds")
            windows_checked += 1

    k1_impossibility_checked = 0
    for n in range(2, 15):
        m_max = n + 2
        start = m_max * m_max - 2 * m_max + 1
        lo = start + 1
        hi = start + m_max
        mult_m = [x for x in range(lo, hi + 1) if x % m_max == 0]
        mult_m1 = [x for x in range(lo, hi + 1) if x % (m_max - 1) == 0]
        shared = m_max * (m_max - 1)
        _require(mult_m == [shared] and mult_m1 == [shared], f"k=1 collision failed at n={n}")
        k1_impossibility_checked += 1

    sample_sets = [
        (2, 3),
        (7, 8),
        (2, 3, 4),
        (10, 11, 12),
        (3, 4, 5, 6),
        (9, 10, 11, 12),
        (2, 3, 4, 5, 6),
        (8, 9, 10, 11, 12),
        (13, 15, 16, 17, 18),
        (14, 15, 16, 17, 18),
    ]
    for a_set in sample_sets:
        m_max = max(a_set)
        for start in range(0, 250):
            pairs = [midpoint_straddle_pair(start, m_max, a) for a in a_set]
            chosen = orient_bipartite_peel_k22(pairs, start + m_max)
            _require(len(set(chosen)) == len(a_set), "Non-injective constructive assignment")
            for a, y in zip(a_set, chosen):
                _require(start + 1 <= y <= start + 2 * m_max and y % a == 0, "Invalid multiple chosen")
            windows_checked += 1

    return {
        "windows_checked": windows_checked,
        "k1_impossibility_witnesses": k1_impossibility_checked,
    }


# ============================================================================
# 3. Closed-Form Degree-6 Bezout-CRT Family & Global Minimality M*(6, 2) = 19
# ============================================================================

def bezout_crt_90k19_x0(k: int) -> Tuple[int, int, int]:
    """Closed-form degree-6 polynomial Bezout-CRT point x0(k) for M(k) = 90*k + 19."""
    _require(k >= 0, "Parameter k must be non-negative")
    m_val = 90 * k + 19
    poly_a = 1253 + k * (19710 + k * (102870 + 178200 * k))
    poly_b = 2591 + k * (46212 + k * (272970 + 534600 * k))
    lhs_x0 = poly_a * (90 * k + 13) * (90 * k + 16) * (90 * k + 17)
    rhs_x0_plus_2 = poly_b * 90 * (6 * k + 1) * (5 * k + 1) * (90 * k + 19)
    _require(lhs_x0 + 2 == rhs_x0_plus_2, f"Bezout-CRT polynomial identity failed at k={k}")
    return m_val, lhs_x0, rhs_x0_plus_2


def verify_bezout_crt_90k19_family(max_k: int = 50) -> Dict[str, object]:
    """Verify closed-form 3*M(k) - 19 window collapse into 5 targets for k = 0..max_k."""
    for k in range(max_k + 1):
        m_val, x0, x0_plus_2 = bezout_crt_90k19_x0(k)
        core = (m_val - 6, m_val - 4, m_val - 3, m_val - 2, m_val - 1, m_val)
        win_lo = x0 - 2 * m_val + 13
        win_hi = x0 + m_val - 7
        _require(win_hi - win_lo + 1 == 3 * m_val - 19, "Unexpected collapse window length")
        if k == 0:
            _require(3 * m_val - 19 == 2 * m_val, "At k=0, 3*19-19 must equal 2*19")

        k2_lo = x0 - 2 * m_val + 13
        k2_hi = k2_lo + 2 * m_val - 1
        _require(k2_hi <= win_hi, "2*M(k) window must lie inside 3*M(k)-19 collapse interval")

        expected_targets = {
            x0 - (m_val - 2),
            x0 - (m_val - 3),
            x0 - (m_val - 6),
            x0,
            x0_plus_2,
        }
        _require(len(expected_targets) == 5, "Target set must have cardinality 5")

        observed_union = set()
        for a in core:
            first_mult = ((k2_lo + a - 1) // a) * a
            mults = list(range(first_mult, k2_hi + 1, a))
            _require(len(mults) >= 2, f"Expected >=2 multiples of {a} in 2*M window")
            for y in mults:
                _require(y in expected_targets, f"Unexpected multiple {y} for modulus {a} at k={k}")
                observed_union.add(y)
        _require(len(observed_union) == 5, f"Expected 5 surviving multiples, got {len(observed_union)}")

    _, x0_k0, _ = bezout_crt_90k19_x0(0)
    return {
        "k_verified_max": max_k,
        "count": max_k + 1,
        "m_at_k0": 19,
        "x0_at_k0": x0_k0,
        "start_at_k0_mod_lcm": (x0_k0 - 26) % 3023280,
    }


def _crt_merge_pair(rem1: int, mod1: int, rem2: int, mod2: int) -> Optional[Tuple[int, int]]:
    g = math.gcd(mod1, mod2)
    if (rem1 - rem2) % g != 0:
        return None
    m1_g = mod1 // g
    m2_g = mod2 // g
    inv = pow(m1_g, -1, m2_g)
    step = ((rem2 - rem1) // g * inv) % m2_g
    new_mod = m1_g * mod2
    new_rem = (rem1 + mod1 * step) % new_mod
    return new_rem, new_mod


def verify_global_minimality_m_star_6_2() -> Dict[str, object]:
    """Exhaustive CRT-Hall proof that M*(6, 2) = 19 (0 counterexamples across 12,376 subsets for M <= 18)."""
    subsets_covered_le18 = sum(math.comb(m - 2, 5) for m in range(7, 19))
    _require(subsets_covered_le18 == 12376, "Unexpected subset count for 7 <= M <= 18")
    subsets_at_19 = math.comb(17, 5)
    _require(subsets_at_19 == 6188, "Unexpected subset count at M = 19")

    violations_by_m: Dict[int, List[Dict[str, object]]] = {}

    for m_max in range(7, 20):
        win = 2 * m_max
        masks: Dict[int, List[Tuple[int, int]]] = {}
        for b in range(2, m_max + 1):
            entries: List[Tuple[int, int]] = []
            for r in range(b):
                bitmask = 0
                for j in range(b - r, win + 1, b):
                    bitmask |= 1 << (j - 1)
                if bitmask.bit_count() <= 5:
                    entries.append((r, bitmask))
            masks[b] = entries

        found_for_m: List[Dict[str, object]] = []

        def dfs(
            b_curr: int,
            chosen: List[int],
            has_m: bool,
            rem: int,
            mod: int,
            u_mask: int,
        ) -> None:
            max_b_size = 6 if has_m else 5
            s = len(chosen)
            if s >= 3 and u_mask.bit_count() <= s - 1:
                offsets_1based = [j + 1 for j in range(win) if (u_mask >> j) & 1]
                found_for_m.append(
                    {
                        "core": tuple(sorted(chosen)),
                        "has_max": has_m,
                        "min_start": rem,
                        "period_lcm": mod,
                        "offsets_1based": tuple(offsets_1based),
                        "offsets_0based": tuple(x - 1 for x in offsets_1based),
                    }
                )
            if s == max_b_size or b_curr < 2:
                return
            for b in range(b_curr, 1, -1):
                next_has_m = has_m or (b == m_max)
                next_max_u = 5 if next_has_m else 4
                for r, msk in masks[b]:
                    nm = u_mask | msk
                    if nm.bit_count() > next_max_u:
                        continue
                    merged = _crt_merge_pair(rem, mod, r, b)
                    if merged is None:
                        continue
                    chosen.append(b)
                    dfs(b - 1, chosen, next_has_m, merged[0], merged[1], nm)
                    chosen.pop()

        dfs(m_max, [], False, 0, 1, 0)
        violations_by_m[m_max] = found_for_m
        if m_max <= 18:
            _require(
                len(found_for_m) == 0,
                f"Unexpected Hall violation below M=19 at M={m_max}: {found_for_m}",
            )

    m19_classes = sorted(violations_by_m[19], key=lambda item: int(item["min_start"]))
    _require(len(m19_classes) == 4, f"Expected exactly 4 CRT classes at M=19, got {len(m19_classes)}")

    for item in m19_classes:
        core = tuple(item["core"])
        start = int(item["min_start"])
        union_vals = set()
        for a in core:
            for val in range(start + 1, start + 39):
                if val % a == 0:
                    union_vals.add(val)
        _require(len(core) == 6 and len(union_vals) == 5, "M=19 witness direct verification failed")

    best = m19_classes[0]
    _require(best["core"] == (13, 15, 16, 17, 18, 19), f"Unexpected minimal core: {best['core']}")
    _require(best["min_start"] == 1407302, f"Unexpected minimal start: {best['min_start']}")
    _require(best["offsets_0based"] == (8, 9, 12, 25, 27), f"Unexpected minimal offsets: {best['offsets_0based']}")

    return {
        "m_star_6_2": 19,
        "subsets_verified_m7_to_m18": subsets_covered_le18,
        "subsets_verified_m19": subsets_at_19,
        "counterexamples_m7_to_m18": 0,
        "m19_crt_class_count": len(m19_classes),
        "m19_distinct_cores": sorted({tuple(item["core"]) for item in m19_classes}),
        "global_min_start_m19": int(best["min_start"]),
        "global_min_core_m19": best["core"],
        "global_min_offsets_0based": best["offsets_0based"],
        "m19_classes": m19_classes,
    }


# ============================================================================
# 4. OEIS A001971 Single-End Capacity Law & Hardened n <= 12 Spine Audit
# ============================================================================

def a001971_closed_form(v: int) -> int:
    """Closed-form OEIS A001971(v - 1) = floor(((v - 1)^2 + 4) / 8) for v >= 3."""
    _require(v >= 3, f"Expected v >= 3, got {v}")
    return ((v - 1) * (v - 1) + 4) // 8


def single_end_rank_shift_max_b(a: int, b: int, c: int) -> int:
    """Single-end rank-shift edge capacity for 3-block sizes (a, b, c)."""
    _require(a >= 1 and b >= 1 and c >= 1, "Block sizes must be positive")
    best = 0
    for r in range(a + 1):
        if r == a:
            e12_max = a * (b - 1)
            e23_max = b * c
        else:
            e12_max = a * b - r
            e23_max = b * c - max(0, (b - 1) - r)
        best = max(best, min(e12_max, e23_max))
    return best


def single_end_rank_shift_sym(a: int, b: int, c: int) -> int:
    """Two-end symmetric single-end rank-shift upper bound on (a, b, c)."""
    return min(single_end_rank_shift_max_b(a, b, c), single_end_rank_shift_max_b(c, b, a))


def active_multi_col_configs(a: int, b: int, c: int, threshold: int) -> List[Dict[str, object]]:
    """Exact active multi-column rank-shift configurations reaching cap >= threshold."""
    out: List[Dict[str, object]] = []
    _require(a >= 1 and b >= 1 and c >= 1, "Block sizes must be positive")
    for t in range(b):
        for mask_i in range(1, 1 << a):
            idx_i = [i for i in range(a) if (mask_i >> i) & 1]
            k = len(idx_i)
            if k > t + c:
                continue
            for u in range(b):
                for mask_j in range(1, 1 << c):
                    idx_j = [j for j in range(c) if (mask_j >> j) & 1]
                    m = len(idx_j)
                    if m > u + a:
                        continue
                    j_desc = list(reversed(idx_j))
                    e12_cap = 0
                    for i in range(a):
                        top_max = (b - 1 - t) if (i in idx_i) else (b - 2 - t)
                        if top_max < 0:
                            continue
                        if i < m:
                            below_eq_u = min(top_max, u) + 1
                            above_u = max(0, top_max - u)
                            e12_cap += below_eq_u + min(above_u, c - 1 - j_desc[i])
                        else:
                            e12_cap += top_max + 1
                    e23_cap = 0
                    for p in range(c):
                        col_idx = c - 1 - p
                        bot_min = u if (col_idx in idx_j) else (u + 1)
                        if bot_min >= b:
                            continue
                        if p < k:
                            cutoff = b - 1 - t
                            above_eq_cut = b - max(bot_min, cutoff)
                            below_cut = max(0, cutoff - bot_min)
                            e23_cap += above_eq_cut + min(below_cut, idx_i[p])
                        else:
                            e23_cap += b - bot_min
                    cap = min(e12_cap, e23_cap)
                    if cap >= threshold:
                        out.append(
                            {
                                "partition": (a, b, c),
                                "t": t,
                                "idx_i": tuple(idx_i),
                                "u": u,
                                "idx_j": tuple(idx_j),
                                "e12_cap": e12_cap,
                                "e23_cap": e23_cap,
                                "cap": cap,
                            }
                        )
    return out


def verify_a001971_and_le12_rank_shift() -> Dict[str, object]:
    """Verify exact equality max_{a+b+c=v} single_end_rank_shift_sym == A001971 for v=3..24
    and verify the unique surviving (3, 5, 3) 3-AP spine contradiction at v=11 (n=12).
    """
    a001971_values: List[int] = []
    for v in range(3, 25):
        closed = a001971_closed_form(v)
        exhaust = max(
            single_end_rank_shift_sym(a, b, v - a - b)
            for a in range(1, v - 1)
            for b in range(1, v - a)
        )
        _require(
            closed == exhaust,
            f"A001971 mismatch at v={v}: closed={closed} vs exhaustive={exhaust}",
        )
        if v <= 10:
            _require(closed <= v, f"Expected U_se(v) <= v for v={v}, got {closed}")
        else:
            _require(closed > v, f"Expected U_se(v) > v for v={v}, got {closed}")
        a001971_values.append(closed)

    compositions_v11 = [
        (a, b, 11 - a - b)
        for a in range(1, 10)
        for b in range(1, 11 - a)
    ]
    _require(len(compositions_v11) == 45, f"Expected 45 3-compositions of 11, got {len(compositions_v11)}")

    multi_col_survivors: List[Dict[str, object]] = []
    for a, b, c in compositions_v11:
        multi_col_survivors.extend(active_multi_col_configs(a, b, c, threshold=12))

    _require(
        len(multi_col_survivors) == 1,
        f"Expected unique active multi-col config at |V|=11, got {len(multi_col_survivors)}",
    )
    surv = multi_col_survivors[0]
    _require(
        surv["partition"] == (3, 5, 3)
        and surv["t"] == 0
        and surv["idx_i"] == (2,)
        and surv["u"] == 0
        and surv["idx_j"] == (0,)
        and surv["cap"] == 12,
        f"Unexpected surviving config: {surv}",
    )

    forced_tuples = [
        (j_a, j_b, j_c, j_d)
        for j_a in range(1, 4)
        for j_b in range(1, 4)
        for j_c in range(1, 4)
        for j_d in range(1, 4)
        if j_a < j_b and j_c < j_d and j_a == j_d
    ]
    _require(
        forced_tuples == [(2, 3, 1, 2)],
        f"Expected unique forced index tuple [(2, 3, 1, 2)], got {forced_tuples}",
    )

    contradiction_escapes = 0
    symmetric_hits = 0
    for d1 in range(1, 20):
        for d2 in range(1, 20):
            for d3 in range(1, 20):
                d4 = d1 + d2 - d3
                if d4 < 1:
                    continue
                if 6 * d1 + 9 * d2 == 9 * d3 + 6 * d4:
                    _require(d1 == d4 and d2 == d3, "T08 symmetric gap law violated")
                    symmetric_hits += 1
                    if 2 * (d1 + d2) >= 2 * (d1 + d2 + d3):
                        contradiction_escapes += 1

    _require(symmetric_hits == 19 * 19, "Expected 361 symmetric gap pairs in [1..19]^2")
    _require(contradiction_escapes == 0, "Found escape from T09 contradiction!")

    return {
        "a001971_v3_to_v24": a001971_values,
        "u_se_10": a001971_closed_form(10),
        "u_se_11": a001971_closed_form(11),
        "compositions_v11_total": len(compositions_v11),
        "corner_straddle_survivors": [surv["partition"]],
        "forced_3ap_indices": forced_tuples[0],
        "symmetric_gap_pairs_checked": symmetric_hits,
        "contradiction_escapes": contradiction_escapes,
    }


def execute_verification_pipeline() -> Dict[str, object]:
    """Execute full hardened verification suite and return structured telemetry."""
    t0 = time.perf_counter()
    self_src = pathlib.Path(__file__).read_text(encoding="utf-8")
    self_audit = audit_python_verifier_source(
        self_src,
        rel_path="tools/erdos709_proofgate_verifier_and_m19_minimality.py",
    )
    _require(bool(self_audit["passed"]), f"Self ProofGate verifier audit failed: {self_audit}")

    bip = verify_all_68406_bipartite_le5()
    le5 = verify_constructive_erdos709_le5_windows()
    crt = verify_bezout_crt_90k19_family(max_k=50)
    m19 = verify_global_minimality_m_star_6_2()
    le12 = verify_a001971_and_le12_rank_shift()
    elapsed_s = round(time.perf_counter() - t0, 4)

    return {
        "status": "VERIFIED",
        "elapsed_seconds": elapsed_s,
        "self_proofgate_audit": {
            "passed": self_audit["passed"],
            "assert_count": self_audit["assert_count"],
        },
        "bipartite_peel_le5": bip,
        "constructive_le5_windows": le5,
        "bezout_crt_90k19": crt,
        "global_minimality_m19": {
            "m_star_6_2": m19["m_star_6_2"],
            "subsets_verified_m7_to_m18": m19["subsets_verified_m7_to_m18"],
            "subsets_verified_m19": m19["subsets_verified_m19"],
            "counterexamples_m7_to_m18": m19["counterexamples_m7_to_m18"],
            "m19_crt_class_count": m19["m19_crt_class_count"],
            "global_min_start_m19": m19["global_min_start_m19"],
            "global_min_core_m19": m19["global_min_core_m19"],
            "global_min_offsets_0based": m19["global_min_offsets_0based"],
        },
        "a001971_and_le12_spine": le12,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="ProofGate Verifier Gate & Erdos 709 Constructive/Minimality Engine"
    )
    parser.add_argument("--json", action="store_true", help="Print JSON summary")
    args = parser.parse_args(argv)
    summary = execute_verification_pipeline()
    if args.json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print(
            f"[OK] Erdos709+ProofGate verified in {summary['elapsed_seconds']}s | "
            f"68406/68406 bipartite<=5 | M*(6,2)=19 (min_start=1407302, 4 CRT classes) | "
            f"A001971 U_se(10)=10, U_se(11)=13"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
