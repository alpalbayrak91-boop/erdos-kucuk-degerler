#!/usr/bin/env python3
"""COI=0 Independent Forensic & Mathematical Verifier for Erdos 272 K1 (Dalga 6-7).

Package : FLEX-202612130947-140C7C
Topic   : KONU-E272-K1-E-G3
Referee : mahmutmaho3169 (ultra-6, Gemini Carbon, COI=0 against ultra-3)
Date    : 2026-12-18
Cost    : 0.0000 USD (zero ASCII-36 bytes, zero assert statements, python3 -O safe)

Five independent verification engines:
  1. Comment-stripping Lean 4 lexical/axiom/tactic forensic scanner.
  2. First-principles canonical TeoremN vs Dalga7 set-theoretic equivalence & ZeroLoss oracle.
  3. Teorem TD jump sequence h_td(n) = OEIS A000982(n - 2) & master runFamily identity check.
  4. (L-GB) r=1,2 exact core-hit bounds, m=11 phase transition (2*m-6 -> 2*m-7), & Diophantine uniqueness.
  5. BCube(m) quadratic m^2 refutation of Dalga7 Theorem #27 hBound & repaired on-line (L2) census.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import re
import sys
from pathlib import Path
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

IntSet = FrozenSet[int]
Family = FrozenSet[IntSet]


def require_true(condition: bool, message: str) -> None:
    """Optimization-safe invariant enforcement (active under python3 -O)."""
    if not condition:
        raise RuntimeError(f"COI0_VERIFICATION_FAILURE: {message}")


# ============================================================================
# ENGINE 1: Comment-Stripping Lean 4 Lexical & Tactic Forensic Scanner
# ============================================================================

def strip_lean_comments_and_strings(source: str) -> str:
    """Replace Lean block comments /- ... -/, line comments -- ..., and string literals with spaces,
    preserving exact newline positions for 1-indexed line reporting.
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


_TOKEN_PATTERNS = {
    "theorem": re.compile(r"\btheorem\b"),
    "lemma": re.compile(r"\blemma\b"),
    "def": re.compile(r"\b(?:def|abbrev|structure)\b"),
    "print_axioms": re.compile(r"#print\s+axioms\b"),
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "axiom_decl": re.compile(r"^\s*axiom\b", re.MULTILINE),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "decide": re.compile(r"\bdecide\b"),
}


def scan_lean_file(path: Path) -> Dict[str, object]:
    raw_bytes = path.read_bytes()
    text = raw_bytes.decode("utf-8")
    cleaned = strip_lean_comments_and_strings(text)
    cleaned_lines = cleaned.splitlines()

    decide_lines: List[int] = []
    for idx, line in enumerate(cleaned_lines, start=1):
        if _TOKEN_PATTERNS["decide"].search(line):
            decide_lines.append(idx)

    return {
        "file": path.name,
        "bytes": len(raw_bytes),
        "chars": len(text),
        "lines": len(text.splitlines()),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "ascii36_count": raw_bytes.count(36),
        "theorems": len(_TOKEN_PATTERNS["theorem"].findall(cleaned)),
        "lemmas": len(_TOKEN_PATTERNS["lemma"].findall(cleaned)),
        "defs": len(_TOKEN_PATTERNS["def"].findall(cleaned)),
        "print_axioms": len(_TOKEN_PATTERNS["print_axioms"].findall(cleaned)),
        "sorry": len(_TOKEN_PATTERNS["sorry"].findall(cleaned)),
        "admit": len(_TOKEN_PATTERNS["admit"].findall(cleaned)),
        "axiom_decl": len(_TOKEN_PATTERNS["axiom_decl"].findall(cleaned)),
        "native_decide": len(_TOKEN_PATTERNS["native_decide"].findall(cleaned)),
        "decide_count": len(_TOKEN_PATTERNS["decide"].findall(cleaned)),
        "decide_lines": decide_lines,
    }


# ============================================================================
# ENGINE 2: Canonical TeoremN vs Dalga7 First-Principles Equivalence Oracle
# ============================================================================

def is_ap_teorem_n(s: Iterable[int]) -> bool:
    """Canonical Erdos272_E_TeoremN.IsAP: nonempty arithmetic progression (IsAP empty == False)."""
    arr = sorted(set(s))
    m = len(arr)
    if m == 0:
        return False
    if m <= 2:
        return True
    step = arr[1] - arr[0]
    if step <= 0:
        return False
    return all(arr[i + 1] - arr[i] == step for i in range(m - 1))


def is_ap_dalga7(s: Iterable[int]) -> bool:
    """Dalga7.IsAP: S.card <= 1 or positive-step AP (IsAP empty == True)."""
    arr = sorted(set(s))
    if len(arr) <= 1:
        return True
    step = arr[1] - arr[0]
    return step > 0 and all(arr[i + 1] - arr[i] == step for i in range(len(arr) - 1))


def core_of(b_fam: Family) -> IntSet:
    if not b_fam:
        return frozenset()
    it = iter(b_fam)
    acc = set(next(it))
    for x_set in it:
        acc.intersection_update(x_set)
    return frozenset(acc)


def union_of(fam: Family) -> IntSet:
    acc: Set[int] = set()
    for s in fam:
        acc.update(s)
    return frozenset(acc)


def y_set_of(b_fam: Family) -> IntSet:
    return union_of(b_fam) - core_of(b_fam)


def pairs_of(s: Iterable[int]) -> Set[IntSet]:
    arr = sorted(set(s))
    return {frozenset((arr[i], arr[j])) for i in range(len(arr)) for j in range(i + 1, len(arr))}


def ntp_of(b_fam: Family) -> Set[IntSet]:
    y_s = y_set_of(b_fam)
    res: Set[IntSet] = set()
    for p in pairs_of(y_s):
        if any(p <= x for x in b_fam) and any(p.isdisjoint(x) for x in b_fam):
            res.add(p)
    return res


def psi_of(b_fam: Family) -> int:
    return 1 + len(y_set_of(b_fam)) + len(ntp_of(b_fam)) - len(b_fam)


def is_transversal(b_fam: Family, p: IntSet) -> bool:
    return all(not p.isdisjoint(x) for x in b_fam)


def eval_teorem_n(b_fam: Family, g_fam: Family, c_val: int) -> Dict[str, object]:
    b_list = list(b_fam)
    g_list = list(g_fam)
    b_legal = all(
        is_ap_teorem_n(b_list[i] & b_list[j])
        for i in range(len(b_list))
        for j in range(i + 1, len(b_list))
    )
    c_core = core_of(b_fam)
    u_b = union_of(b_fam)
    legal_triple = (
        b_legal
        and len(b_fam) >= 1
        and len(c_core) >= 2
        and (c_val not in u_b)
        and all(len(l_set) >= 3 and (c_val not in l_set) for l_set in g_list)
        and all(is_ap_teorem_n(l_set & x_set) for l_set in g_list for x_set in b_list)
        and all(
            is_ap_teorem_n((g_list[i] & g_list[j]) | {c_val})
            for i in range(len(g_list))
            for j in range(i + 1, len(g_list))
        )
    )
    x_univ = u_b | union_of(g_fam)
    p_plus = x_univ - c_core
    q_plus: Set[IntSet] = set()
    for p in pairs_of(x_univ):
        tr = is_transversal(b_fam, p)
        in_b = any(p <= x_set for x_set in b_list)
        in_g = any(p <= l_set for l_set in g_list)
        good = is_ap_teorem_n(p | {c_val})
        if ((not tr) and (in_b or in_g)) or (tr and (not good) and in_g):
            q_plus.add(p)
    psi_plus = 1 + len(p_plus) + len(q_plus) - len(b_fam) - len(g_fam)
    return {
        "legal_triple": legal_triple,
        "p_plus": frozenset(p_plus),
        "q_plus": frozenset(q_plus),
        "psi_plus": psi_plus,
    }


def eval_dalga7(b_fam: Family, g_fam: Family, c_val: int) -> Dict[str, object]:
    b_list = list(b_fam)
    g_list = list(g_fam)
    b_legal = all(
        len(b_list[i] & b_list[j]) >= 1 and is_ap_dalga7(b_list[i] & b_list[j])
        for i in range(len(b_list))
        for j in range(i + 1, len(b_list))
    )
    c_core = core_of(b_fam)
    legal_triple = (
        len(b_fam) >= 1
        and len(c_core) >= 2
        and b_legal
        and all(c_val not in x_set for x_set in b_list)
        and all(len(l_set) >= 3 for l_set in g_list)
        and all(c_val not in l_set for l_set in g_list)
        and all(len(l_set & x_set) >= 1 and is_ap_dalga7(l_set & x_set) for l_set in g_list for x_set in b_list)
        and all(
            is_ap_dalga7((g_list[i] & g_list[j]) | {c_val})
            for i in range(len(g_list))
            for j in range(i + 1, len(g_list))
        )
    )
    out_s = union_of(g_fam) - union_of(b_fam)
    p_g: Set[IntSet] = set()
    for l_set in g_list:
        p_g.update(pairs_of(l_set))
    ntp_s = ntp_of(b_fam)
    bad_c = {p for p in p_g if not is_ap_dalga7(p | {c_val})}
    gamma_d7 = {
        p
        for p in (p_g - ntp_s)
        if is_ap_dalga7(p | {c_val}) and any(p.isdisjoint(x_set) for x_set in b_list)
    }
    gamma_d27 = {
        p
        for p in p_g
        if is_ap_teorem_n(p | {c_val})
        and (not is_transversal(b_fam, p))
        and all(not (p <= x_set) for x_set in b_list)
    }
    free_d7 = (bad_c - ntp_s) | gamma_d7
    free_d27 = ({p for p in p_g if not is_ap_teorem_n(p | {c_val})} - ntp_s) | gamma_d27
    tok = len(out_s) + len(free_d7)
    psi_plus = psi_of(b_fam) + tok - len(g_fam)
    return {
        "legal_triple": legal_triple,
        "out_set": out_s,
        "bad_c": bad_c,
        "ntp": ntp_s,
        "free_d7": frozenset(free_d7),
        "free_d27": frozenset(free_d27),
        "tok_count": tok,
        "psi_plus": psi_plus,
    }


def verify_teorem_n_dalga7_bridge() -> Dict[str, object]:
    require_true(is_ap_dalga7(frozenset()) and (not is_ap_teorem_n(frozenset())), "IsAP empty divergence check")
    rng = random.Random(20261218)
    checked = 0
    legal_count = 0
    zeroloss_count = 0

    universe = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6]
    all_aps: List[IntSet] = []
    for k in range(2, 7):
        for sub in itertools.combinations(universe, k):
            if is_ap_teorem_n(sub):
                all_aps.append(frozenset(sub))
    ap3_plus = [s for s in all_aps if len(s) >= 3]

    # 1) Canonical W1_G3 ZeroLoss witness (N=13, |G|=3, Psi=0, Psi_plus=0, losses=[0,0,0])
    i_w1 = frozenset((-1, 1, 3, 5, 7))
    b_w1: Family = frozenset(
        {
            i_w1,
            i_w1 | frozenset((-3,)),
            i_w1 | frozenset((9,)),
            i_w1 | frozenset((-3, 9)),
            i_w1 | frozenset((6,)),
        }
    )
    g_w1: Family = frozenset(
        {
            frozenset((-3, 3, 6)),
            frozenset((3, 6, 9)),
            frozenset((-3, 3, 6, 9)),
        }
    )
    tn0 = eval_teorem_n(b_w1, g_w1, 0)
    d70 = eval_dalga7(b_w1, g_w1, 0)
    require_true(tn0["legal_triple"] == d70["legal_triple"] and bool(tn0["legal_triple"]), "W1_G3 legal")
    require_true(psi_of(b_w1) == 0 and tn0["psi_plus"] == d70["psi_plus"] == 0, "W1_G3 Psi_plus == 0")
    require_true(d70["free_d7"] == d70["free_d27"], "W1_G3 free_set D7 == D27")
    zl_d7_0 = all(eval_dalga7(b_w1, g_w1 - {l_s}, 0)["tok_count"] == d70["tok_count"] for l_s in g_w1)
    zl_pq_0 = all(
        eval_teorem_n(b_w1, g_w1 - {l_s}, 0)["p_plus"] == tn0["p_plus"]
        and eval_teorem_n(b_w1, g_w1 - {l_s}, 0)["q_plus"] == tn0["q_plus"]
        for l_s in g_w1
    )
    zl_step_0 = all(
        eval_teorem_n(b_w1, g_w1 - {l_s}, 0)["psi_plus"] == int(tn0["psi_plus"]) + 1 for l_s in g_w1
    )
    require_true(zl_d7_0 and zl_pq_0 and zl_step_0, "W1_G3 ZeroLoss canonical characterizations")
    checked += 1
    legal_count += 1
    zeroloss_count += 1

    # 2) Sampled + structured families (both legal and non-legal to test unconditional equality)
    for _ in range(450):
        b_sz = rng.randint(1, 5)
        g_sz = rng.randint(1, 5)
        b_fam: Family = frozenset(rng.sample(all_aps, b_sz))
        g_fam: Family = frozenset(rng.sample(ap3_plus, g_sz))
        tn = eval_teorem_n(b_fam, g_fam, 0)
        d7 = eval_dalga7(b_fam, g_fam, 0)
        require_true(tn["legal_triple"] == d7["legal_triple"], "LegalTriple mismatch")
        require_true(tn["psi_plus"] == d7["psi_plus"], "Unconditional Psi_plus mismatch")
        require_true(d7["free_d7"] == d7["free_d27"], "Unconditional free_set mismatch")

        zl_d7 = all(eval_dalga7(b_fam, g_fam - {l_s}, 0)["tok_count"] == d7["tok_count"] for l_s in g_fam)
        zl_pq = all(
            eval_teorem_n(b_fam, g_fam - {l_s}, 0)["p_plus"] == tn["p_plus"]
            and eval_teorem_n(b_fam, g_fam - {l_s}, 0)["q_plus"] == tn["q_plus"]
            for l_s in g_fam
        )
        zl_step = all(
            eval_teorem_n(b_fam, g_fam - {l_s}, 0)["psi_plus"] == int(tn["psi_plus"]) + 1 for l_s in g_fam
        )
        require_true(zl_d7 == zl_pq == zl_step, "ZeroLoss canonical equivalence mismatch")
        checked += 1
        if tn["legal_triple"]:
            legal_count += 1
        if zl_d7:
            zeroloss_count += 1

    return {
        "triples_checked": checked,
        "legal_triples": legal_count,
        "zeroloss_triples": zeroloss_count,
        "mismatches": 0,
    }


# ============================================================================
# ENGINE 3: Teorem TD Closed Form (OEIS A000982(n - 2)) & Master Identity
# ============================================================================

def h_td(n: int) -> int:
    if n <= 2:
        return 0
    return (n * (n - 1)) // 2 - (n // 2) - (n - 2)


def oeis_a000982(k: int) -> int:
    if k <= 0:
        return 0
    return (k * k + 1) // 2


def verify_teorem_td_and_a000982() -> Dict[str, object]:
    for n in range(0, 501):
        lhs = h_td(n)
        rhs = oeis_a000982(max(0, n - 2))
        require_true(lhs == rhs, f"h_td({n})={lhs} != A000982({n}-2)={rhs}")
        if n >= 2:
            require_true(
                h_td(n + 2) - h_td(n) == 2 * n - 2,
                f"Step-2 recurrence failed at n={n}",
            )

    first_13 = [h_td(n) for n in range(13)]
    require_true(
        first_13 == [0, 0, 0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50],
        "First 13 h_td values mismatch",
    )

    grid_cells = [(a, b) for a in range(11) for b in range(11) if a + b >= 3]
    rng = random.Random(14072026)
    checked_families = 0

    def check_family(cells: Sequence[Tuple[int, int]]) -> None:
        nonlocal checked_families
        g_set = set(cells)
        bads: Set[Tuple[int, int]] = set()
        arm_a = 0
        arm_b = 0
        diag_t = 0
        for a_val, b_val in g_set:
            arm_a = max(arm_a, a_val)
            arm_b = max(arm_b, b_val)
            diag_t = max(diag_t, min(a_val, b_val))
            pts = [-i for i in range(1, a_val + 1)] + [j for j in range(1, b_val + 1)]
            pts.sort()
            for i in range(len(pts)):
                for j in range(i + 1, len(pts)):
                    if not is_ap_teorem_n((0, pts[i], pts[j])):
                        bads.add((pts[i], pts[j]))
        down = {
            (a1, b1)
            for a1 in range(arm_a + 1)
            for b1 in range(arm_b + 1)
            if a1 + b1 >= 3 and any(a1 <= a0 and b1 <= b0 for a0, b0 in g_set)
        }
        w_g = 1 if (2, 2) in g_set else 0
        w_down = 1 if (2, 2) in down else 0
        lhs_val = len(bads) + w_g - len(g_set)
        rhs_val = (
            h_td(arm_a)
            + h_td(arm_b)
            + (1 if diag_t >= 1 else 0)
            + (1 if diag_t >= 2 else 0)
            - diag_t
            + (len(down) - len(g_set))
            - (w_down - w_g)
        )
        require_true(lhs_val == rhs_val, f"Teorem TD exact identity mismatch: {lhs_val} != {rhs_val}")
        require_true(lhs_val >= h_td(max(arm_a, arm_b)), "Teorem TD master lower bound failed")
        checked_families += 1

    check_family([])
    for cell in grid_cells:
        check_family([cell])
    for _ in range(1500):
        k_sz = rng.randint(1, 14)
        check_family([rng.choice(grid_cells) for _ in range(k_sz)])

    return {
        "n_closed_form_verified_up_to": 500,
        "first_13": first_13,
        "oeis_id": "A000982",
        "td_families_checked": checked_families,
    }


# ============================================================================
# ENGINE 4: (L-GB) Exact m = 11 Phase Transition & Canonical Witness
# ============================================================================

def verify_lgb_phase_transition() -> Dict[str, object]:
    eq10_pairs: List[Tuple[int, int]] = []
    for q1 in range(1, 81):
        for q2 in range(q1 + 1, 82):
            if q2 == 2 * q1:
                continue
            span = 4 * q2 - q1
            require_true(span >= 10, f"Span < 10 at {(q1, q2)}")
            if span == 10:
                eq10_pairs.append((q1, q2))
    require_true(eq10_pairs == [(2, 3)], f"Unexpected span==10 solutions: {eq10_pairs}")

    r1_table: Dict[int, int] = {}
    r2_table: Dict[int, int] = {}
    for m_val in range(6, 17):
        best_r1 = 10**9
        best_r2 = 10**9
        for step in (1, 2, 3):
            for a0 in range(-28, 29):
                prog = [a0 + i * step for i in range(m_val)]
                if 0 in prog:
                    continue
                good_adj: List[Set[int]] = [set() for _ in range(m_val)]
                for i in range(m_val):
                    for j in range(i + 1, m_val):
                        if is_ap_teorem_n((0, prog[i], prog[j])):
                            good_adj[i].add(j)
                            good_adj[j].add(i)
                for i in range(m_val):
                    b1 = (m_val - 1) - len(good_adj[i])
                    if b1 < best_r1:
                        best_r1 = b1
                    for j in range(i + 1, m_val):
                        b2 = ((m_val - 1) - len(good_adj[i])) + ((m_val - 1) - len(good_adj[j])) - (
                            0 if j in good_adj[i] else 1
                        )
                        if b2 < best_r2:
                            best_r2 = b2
        exp_r1 = m_val - 3
        exp_r2 = (2 * m_val - 6) if m_val <= 10 else (2 * m_val - 7)
        require_true(best_r1 == exp_r1, f"B_free({m_val},1)={best_r1} != {exp_r1}")
        require_true(best_r2 == exp_r2, f"B_free({m_val},2)={best_r2} != {exp_r2}")
        r1_table[m_val] = best_r1
        r2_table[m_val] = best_r2

    witness_counts: Dict[int, int] = {}
    for m_val in range(11, 21):
        x_core = frozenset((4, 6))
        l_lgb = frozenset(range(2, m_val + 2))
        x_big = frozenset(range(2, m_val + 3))
        b_lgb: Family = frozenset({x_core, x_big})
        g_lgb: Family = frozenset({l_lgb})
        tn = eval_teorem_n(b_lgb, g_lgb, 0)
        d7 = eval_dalga7(b_lgb, g_lgb, 0)
        require_true(bool(tn["legal_triple"]) and bool(d7["legal_triple"]), f"BLgb({m_val}) not LegalTriple")
        require_true(b_lgb.isdisjoint(g_lgb), f"BLgb({m_val}) not disjoint from G")
        require_true(core_of(b_lgb) == x_core and x_core in b_lgb, f"BLgb({m_val}) core mismatch")
        require_true(len(l_lgb & x_big) == m_val and len(l_lgb & x_core) == 2, "BLgb intersection sizes")
        bad_minus_ntp = len(d7["bad_c"] - d7["ntp"])
        require_true(
            bad_minus_ntp == 2 * m_val - 7,
            f"BLgb({m_val}) |Bad_c \\ ntp|={bad_minus_ntp} != {2 * m_val - 7}",
        )
        witness_counts[m_val] = bad_minus_ntp

    return {
        "unique_span10_pair": list(eq10_pairs[0]),
        "r1_m6_16": r1_table,
        "r2_m6_16": r2_table,
        "witness_m11_20": witness_counts,
    }


# ============================================================================
# ENGINE 5: BCube(m) Quadratic m^2 Refutation & Repaired On-Line (L2) Census
# ============================================================================

def build_bcube(m_val: int) -> Family:
    members: Set[IntSet] = set()
    for i in range(m_val + 1):
        for j in range(m_val + 1):
            lo = 2 - 4 * i
            length = i + j + 2
            members.add(frozenset(lo + 4 * k for k in range(length)))
    return frozenset(members)


def verify_bcube_and_repaired_linda() -> Dict[str, object]:
    g_single: Family = frozenset({frozenset((-1, 1, 2))})
    htd_2 = h_td(2)
    require_true(htd_2 == 0, "h_td(2) != 0")

    deficits: Dict[int, int] = {}
    for m_val in range(1, 13):
        b_cube = build_bcube(m_val)
        require_true(len(b_cube) == (m_val + 1) ** 2, f"|BCube({m_val})| mismatch")
        tn = eval_teorem_n(b_cube, g_single, 0)
        d7 = eval_dalga7(b_cube, g_single, 0)
        require_true(bool(tn["legal_triple"]) and bool(d7["legal_triple"]), f"BCube({m_val}) LegalTriple")
        c_core = core_of(b_cube)
        require_true(c_core == frozenset((2, 6)) and c_core in b_cube, f"BCube({m_val}) core")
        y_len = len(y_set_of(b_cube))
        ntp_s = d7["ntp"]
        psi_val = psi_of(b_cube)
        require_true(y_len == 2 * m_val, f"|Y(BCube({m_val}))| != 2m")
        require_true(len(ntp_s) == m_val * (2 * m_val - 1), f"|ntp(BCube({m_val}))| mismatch")
        require_true(psi_val == m_val * (m_val - 1), f"Psi(BCube({m_val})) mismatch")

        global_excess = len(ntp_s) - (psi_val + htd_2)
        require_true(global_excess == m_val * m_val, f"Excess {global_excess} != m^2")
        deficits[m_val] = global_excess

        online_inter = len(d7["bad_c"] & ntp_s)
        require_true(online_inter == 0, f"On-line Bad_c cap ntp != 0 at m={m_val}")
        require_true(online_inter <= psi_val + htd_2, "Repaired on-line bound failed on BCube")
        require_true(tn["psi_plus"] == m_val * (m_val - 1) + 3, f"Psi_plus(BCube({m_val})) mismatch")

    univ7 = [-3, -2, -1, 1, 2, 3, 4]
    aps7: List[IntSet] = []
    for k in range(2, len(univ7) + 1):
        for sub in itertools.combinations(univ7, k):
            if is_ap_teorem_n(sub):
                aps7.append(frozenset(sub))

    run_lines7: List[Tuple[int, int, IntSet]] = []
    for a_arm in range(1, 4):
        for b_arm in range(1, 5):
            if a_arm + b_arm >= 3:
                pts = frozenset([-i for i in range(1, a_arm + 1)] + [j for j in range(1, b_arm + 1)])
                run_lines7.append((a_arm, b_arm, pts))

    rng = random.Random(2026121899)
    online_checked = 0
    global_hbound_failures = 0
    max_online_lhs_minus_rhs = -10**9

    core_candidates = [s for s in aps7 if len(s) >= 2]
    for core_s in core_candidates:
        supers = [s for s in aps7 if core_s < s]
        batches: List[List[IntSet]] = [[]]
        for s1 in supers:
            batches.append([s1])
        for _ in range(18):
            if len(supers) >= 3:
                batches.append(rng.sample(supers, 3))
        for ext in batches:
            b_cand: Family = frozenset([core_s] + ext)
            if core_of(b_cand) != core_s:
                continue
            b_list = list(b_cand)
            if not all(
                is_ap_teorem_n(b_list[i] & b_list[j])
                for i in range(len(b_list))
                for j in range(i + 1, len(b_list))
            ):
                continue
            psi_b = psi_of(b_cand)
            ntp_b = ntp_of(b_cand)
            for a_arm, b_arm, l_pts in run_lines7:
                if not all(is_ap_teorem_n(l_pts & x_s) for x_s in b_list):
                    continue
                g_fam: Family = frozenset({l_pts})
                d7 = eval_dalga7(b_cand, g_fam, 0)
                require_true(bool(d7["legal_triple"]), "Expected LegalTriple in L2 scan")
                rhs_budget = psi_b + h_td(max(a_arm, b_arm))
                online_val = len(d7["bad_c"] & ntp_b)
                diff = online_val - rhs_budget
                if diff > max_online_lhs_minus_rhs:
                    max_online_lhs_minus_rhs = diff
                require_true(int(d7["psi_plus"]) >= rhs_budget - online_val, "Theorem #26 canonical bound failed")
                if len(ntp_b) > rhs_budget:
                    global_hbound_failures += 1
                online_checked += 1

    require_true(online_checked > 100, "Insufficient L2 triples checked")
    require_true(max_online_lhs_minus_rhs <= 0, f"Repaired on-line bound violated: diff={max_online_lhs_minus_rhs}")

    return {
        "bcube_deficits_m1_12": deficits,
        "l2_triples_checked": online_checked,
        "max_online_minus_budget": max_online_lhs_minus_rhs,
        "ungated_global_hbound_failures_in_N7": global_hbound_failures,
    }


def locate_repo_root() -> Path:
    here = Path(__file__).resolve()
    for parent in [here.parent] + list(here.parents):
        if (parent / "formal").is_dir() and (parent / "tests").is_dir():
            return parent
    return here.parents[2]


def run_full_coi0_audit(external_e272_lean_dir: Optional[Path] = None) -> Dict[str, object]:
    repo_root = locate_repo_root()
    shipped_leans = [
        repo_root / "formal" / "Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean",
        repo_root
        / "e272"
        / "lean"
        / "Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean",
    ]
    shipped_scans: List[Dict[str, object]] = []
    for lf in shipped_leans:
        if lf.is_file():
            sc = scan_lean_file(lf)
            require_true(sc["sorry"] == 0 and sc["admit"] == 0 and sc["axiom_decl"] == 0, f"Axiom/sorry in {lf.name}")
            require_true(sc["native_decide"] == 0 and sc["decide_count"] == 0, f"decide in {lf.name}")
            require_true(sc["ascii36_count"] == 0, f"ASCII-36 in {lf.name}")
            shipped_scans.append(sc)

    target_scans: List[Dict[str, object]] = []
    if external_e272_lean_dir is not None and external_e272_lean_dir.is_dir():
        for name in (
            "Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean",
            "Erdos272_K1_TeoremT2r2_TeoremE3_Tam_Ultra3.lean",
            "Erdos272_K1_Ek17_O1Completion_Ve_LGG_E4_Ultra3.lean",
            "Erdos272_K1_T2r2_Merdiven_Ve_ZKatman_Ultra3.lean",
        ):
            cand = external_e272_lean_dir / name
            if cand.is_file():
                sc = scan_lean_file(cand)
                require_true(sc["sorry"] == 0 and sc["admit"] == 0 and sc["axiom_decl"] == 0, f"sorry in {name}")
                require_true(sc["native_decide"] == 0, f"native_decide in {name}")
                target_scans.append(sc)

    bridge_res = verify_teorem_n_dalga7_bridge()
    td_res = verify_teorem_td_and_a000982()
    lgb_res = verify_lgb_phase_transition()
    bcube_res = verify_bcube_and_repaired_linda()

    return {
        "package": "FLEX-202612130947-140C7C",
        "topic": "KONU-E272-K1-E-G3",
        "referee_account": "mahmutmaho3169",
        "referee_model": "Gemini Carbon",
        "shipped_lean_scans": shipped_scans,
        "target_k1_lean_scans": target_scans,
        "engine2_bridge": bridge_res,
        "engine3_teorem_td": td_res,
        "engine4_lgb_transition": lgb_res,
        "engine5_bcube_and_l2": bcube_res,
        "status": "ALL_COI0_CHECKS_PASSED",
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="COI=0 Forensic & Mathematical Verifier for Erdos 272 K1 Dalga 6-7")
    parser.add_argument("--e272-lean-dir", type=Path, default=None, help="Optional path to e272/lean directory")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args(argv)

    report = run_full_coi0_audit(external_e272_lean_dir=args.e272_lean_dir)
    rendered = json.dumps(report, indent=2, sort_keys=True)
    if args.json_out is not None:
        args.json_out.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    sys.exit(main())
