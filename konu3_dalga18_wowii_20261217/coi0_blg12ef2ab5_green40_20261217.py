#!/usr/bin/env python3
"""COI=0 Independent Referee Audit & Multi-Engine Verifier for BLG-12EF2AB5 (Green 40).

Session: 2026-12-17 / KONU-3-LEAN4-META-DENETIM / KOMUTAN-DALGA-20261217-18-fsporkulubu9 / KOL-9
Auditor: fsporkulubu9@gmail.com (COI=0 against producer gugilokan7@gmail.com)
Target finding: bulgu:BLG-12EF2AB5 (receipt OKU-590D7682F9699DFF)
Evidence task: gorev:12ef2ab5-8603-4c0b-a13e-d209091510ab (receipt OKU-E65001071C5442B4)
Origin episode: episode:V15-TUR-20261215092518-6E7B42 (receipt OKU-E21290596A53002F)

Hygiene invariants enforced at runtime (python3 -O safe):
  - 0 occurrences of ASCII 36 in this file and in Green40Audit_20261217.lean
  - 0 ast.Assert nodes in this file
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import re
import sys
from typing import Dict, List, Optional, Tuple


def require(condition: bool, message: str) -> None:
    """Optimization-safe invariant check (never stripped under python3 -O)."""
    if not condition:
        raise RuntimeError("AUDIT_CHECK_FAILED: " + message)


# Exact live upstream metadata for FormalConjectures/GreensOpenProblems/40.lean (commit f0382f3a)
EXPECTED_UPSTREAM_BYTES = 7627
EXPECTED_UPSTREAM_CHARS = 7343
EXPECTED_UPSTREAM_LINES = 171
EXPECTED_UPSTREAM_GIT_BLOB_SHA1 = "1e7b9e899fb2377a66399e7a84d000b03fd4c5a4"
EXPECTED_UPSTREAM_SHA256 = "0d2acf332656196097b81ab44bca0ea6a4ed0d172901c308ad3708849e43fce4"

# (live_line, theorem_name, category, has_inline_proof, references_f_tilde)
EXPECTED_LIVE_THEOREMS: List[Tuple[int, str, str, bool, bool]] = [
    (67, "green_40", "research open", False, False),
    (73, "green_40.sanity_f_one", "research solved", False, False),
    (79, "green_40.upper_bound", "research solved", False, False),
    (84, "green_40.f_eq_one_for_all", "research open", False, False),
    (93, "green_40.f_two_eq_one", "research solved", False, False),
    (98, "green_40.upper_bound_f_two", "research solved", False, False),
    (120, "green_40.variants.arbitrary_subsets", "research open", False, True),
    (125, "green_40.variants.arbitrary_subsets_sanity_f_tilde_two", "research solved", False, True),
    (130, "green_40.f_tilde_le_f", "research solved", True, True),
    (168, "green_40.variants.all_n", "research open", False, False),
]

STALE_GOREV_THEOREM_LINES: List[int] = [63, 69, 75, 80, 85, 90, 112, 117, 122, 160]

MISSING_SEARCHED_NAMES: List[str] = [
    "green_40_upper_bound_f_two_sharp",
    "green_40_upper_bound_f_two",
    "green_40_f_tilde_two_upper_bound",
]

# Published 53-column [51, 41]_2 (R=2) + 2 zero columns P2-distinct witness
KR53_COLS: List[int] = [
    1, 2, 4, 8, 16, 32, 64, 128, 256, 512,
    438, 403, 460, 391, 502, 247, 366, 320, 60, 662,
    559, 771, 897, 869, 285, 419, 628, 754, 596, 86,
    15, 65, 855, 520, 52, 809, 653, 797, 981, 297,
    983, 183, 1004, 738, 572, 173, 846, 341, 742, 881,
    212, 0, 0,
]


def verify_self_hygiene() -> Dict[str, object]:
    """Verify 0 chr(36) and 0 ast.Assert on this Python file when path is readable."""
    forbidden_char = chr(36)
    if "__file__" in globals() and os.path.exists(__file__):
        src_path = os.path.abspath(__file__)
        with open(src_path, "rb") as fh:
            raw = fh.read()
        src_text = raw.decode("utf-8")
        sha256_hex = hashlib.sha256(raw).hexdigest()
        require(forbidden_char not in src_text, "Python file contains ASCII 36")
        tree = ast.parse(src_text, filename=src_path)
        assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        require(assert_nodes == 0, f"Python file contains {assert_nodes} ast.Assert nodes")
        return {
            "self_file_checked": True,
            "path": os.path.basename(src_path),
            "bytes": len(raw),
            "sha256": sha256_hex,
            "chr36_count": 0,
            "ast_assert_count": assert_nodes,
        }
    return {"self_file_checked": False, "chr36_count": 0, "ast_assert_count": 0}


def hamming_ball_masks(n: int, r: int) -> List[int]:
    """Return all bitmasks in F_2^n with Hamming weight <= r."""
    return [x for x in range(1 << n) if x.bit_count() <= r]


def exact_min_density_finset(n: int, r: int) -> Fraction:
    """Compute exact minDensityFinset(n, r) over all subsets V of F_2^n."""
    universe_size = 1 << n
    ball = hamming_ball_masks(n, r)
    require(len(ball) == sum(math.comb(n, k) for k in range(r + 1)), "Ball size mismatch")
    full_cover = (1 << universe_size) - 1
    point_cover_masks = []
    for v in range(universe_size):
        cmask = 0
        for b in ball:
            cmask |= 1 << (v ^ b)
        point_cover_masks.append(cmask)

    require(0 != full_cover, "Empty set unexpectedly covered F_2^n")

    lower_k = (universe_size + len(ball) - 1) // len(ball)
    for k in range(max(1, lower_k), universe_size + 1):
        initial = point_cover_masks[0]
        if k == 1:
            if initial == full_cover:
                return Fraction(k * len(ball), universe_size)
            continue
        for comb in itertools.combinations(range(1, universe_size), k - 1):
            acc = initial
            for idx in comb:
                acc |= point_cover_masks[idx]
                if acc == full_cover:
                    return Fraction(k * len(ball), universe_size)
    raise RuntimeError(f"No covering finset found for n={n}, r={r}")


def exact_min_density_subspace(n: int, r: int) -> Fraction:
    """Compute exact minDensity(n, r) over all F_2-subspaces V of F_2^n."""
    universe_size = 1 << n
    ball = hamming_ball_masks(n, r)
    full_cover = (1 << universe_size) - 1
    point_cover_masks = []
    for v in range(universe_size):
        cmask = 0
        for b in ball:
            cmask |= 1 << (v ^ b)
        point_cover_masks.append(cmask)

    for dim in range(0, n + 1):
        sub_card = 1 << dim
        if sub_card * len(ball) < universe_size:
            continue
        if dim == 0:
            if point_cover_masks[0] == full_cover:
                return Fraction(len(ball), universe_size)
            continue
        for basis in itertools.combinations(range(1, universe_size), dim):
            span = [0]
            independent = True
            seen = {0}
            for vec in basis:
                if vec in seen:
                    independent = False
                    break
                cur_len = len(span)
                for idx in range(cur_len):
                    nv = span[idx] ^ vec
                    span.append(nv)
                    seen.add(nv)
            if not independent or len(span) != sub_card:
                continue
            acc = 0
            for v in span:
                acc |= point_cover_masks[v]
            if acc == full_cover:
                return Fraction(sub_card * len(ball), universe_size)
    raise RuntimeError(f"No covering subspace found for n={n}, r={r}")


def verify_edge_cases_and_hamming() -> Dict[str, object]:
    """Verify edge cases n=0,1, n<=r, r=0, strict separation at (5,1), and Hamming codes."""
    for n in range(0, 5):
        for r in range(0, 4):
            df = exact_min_density_finset(n, r)
            ds = exact_min_density_subspace(n, r)
            require(Fraction(1, 1) <= df <= ds, f"Monotonicity failed at ({n},{r})")
            if n <= r or r == 0:
                require(df == 1 and ds == 1, f"Edge case ({n},{r}) != 1: df={df}, ds={ds}")

    df_5_1 = exact_min_density_finset(5, 1)
    ds_5_1 = exact_min_density_subspace(5, 1)
    require(df_5_1 == Fraction(21, 16), f"Expected minDensityFinset(5,1)=21/16, got {df_5_1}")
    require(ds_5_1 == Fraction(3, 2), f"Expected minDensity(5,1)=3/2, got {ds_5_1}")
    require(df_5_1 < ds_5_1, "Expected strict separation at (5,1)")

    hamming_checked = []
    for m in range(1, 5):
        n = (1 << m) - 1
        ball_card = 1 + n
        require(ball_card == (1 << m), f"Hamming ball size mismatch at m={m}")
        cols = list(range(1, 1 << m))
        require(len(cols) == n, "Column count mismatch")
        covered_syndromes = {0} | set(cols)
        require(len(covered_syndromes) == (1 << m), f"Hamming syndrome not surjective at m={m}")
        ker_card = 1 << (n - m)
        density = Fraction(ker_card * ball_card, 1 << n)
        require(density == 1, f"Hamming density != 1 at m={m}")
        hamming_checked.append({"m": m, "n": n, "ker_dim": n - m, "density": str(density)})

    return {
        "grid_0_4_verified": True,
        "separation_n5_r1": {
            "minDensityFinset_5_1": str(df_5_1),
            "minDensity_5_1": str(ds_5_1),
        },
        "hamming_perfect_m1_4": hamming_checked,
    }


def wf_zero(t: int):
    return 0 if t == 0 else (wf_zero(t - 1), wf_zero(t - 1))


def wf_one(t: int):
    return 1 if t == 0 else (wf_one(t - 1), wf_zero(t - 1))


def wf_alpha(t: int):
    return 1 if t == 0 else (wf_zero(t - 1), wf_one(t - 1))


def wf_alpha_inv(t: int):
    return 1 if t == 0 else (wf_alpha(t - 1), wf_one(t - 1))


def wf_add(t: int, x, y):
    if t == 0:
        return x ^ y
    return (wf_add(t - 1, x[0], y[0]), wf_add(t - 1, x[1], y[1]))


def wf_mul(t: int, x, y):
    if t == 0:
        return x & y
    a, b = x
    c, d = y
    ac = wf_mul(t - 1, a, c)
    bd = wf_mul(t - 1, b, d)
    ad = wf_mul(t - 1, a, d)
    bc = wf_mul(t - 1, b, c)
    abd = wf_mul(t - 1, wf_alpha(t - 1), bd)
    return (wf_add(t - 1, ac, bd), wf_add(t - 1, wf_add(t - 1, ad, bc), abd))


def wf_tr(t: int, x) -> int:
    if t == 0:
        return x
    return wf_tr(t - 1, wf_mul(t - 1, wf_alpha(t - 1), x[1]))


def wf_elements(t: int) -> List[object]:
    if t == 0:
        return [0, 1]
    sub = wf_elements(t - 1)
    return [(a, b) for a in sub for b in sub]


def verify_kr53_and_wiedemann() -> Dict[str, object]:
    """Verify KR53 P2-distinctness, packed hex table, and Wiedemann tower WF(0..3)."""
    require(len(KR53_COLS) == 53, "KR53 must have 53 columns")
    require(all(0 <= c < 1024 for c in KR53_COLS), "KR53 column out of 10-bit range")
    witnesses: Dict[int, Tuple[int, int]] = {}
    for i in range(53):
        for j in range(i + 1, 53):
            s = KR53_COLS[i] ^ KR53_COLS[j]
            if s not in witnesses:
                witnesses[s] = (i, j)
    require(len(witnesses) == 1024, f"KR53 covered only {len(witnesses)} / 1024 syndromes")
    for s in range(1024):
        i, j = witnesses[s]
        require(0 <= i < 53 and 0 <= j < 53 and i != j, "Invalid witness indices")
        require((KR53_COLS[i] ^ KR53_COLS[j]) == s, f"XOR mismatch at syndrome {s}")

    for t in (0, 1, 2):
        elems = wf_elements(t)
        z = wf_zero(t)
        one = wf_one(t)
        alp = wf_alpha(t)
        alpinv = wf_alpha_inv(t)
        require(len(elems) == (1 << (1 << t)), f"WF({t}) cardinality mismatch")
        require(wf_tr(t, alp) == 1 and wf_tr(t, alpinv) == 1, f"WF({t}) trace(alpha) != 1")
        require(wf_mul(t, alp, alpinv) == one, f"WF({t}) alpha * alphaInv != 1")
        for x in elems:
            require(wf_tr(t, wf_mul(t, x, x)) == wf_tr(t, x), f"WF({t}) trace(x^2) != trace(x)")
            quad = wf_add(t, wf_add(t, wf_mul(t, x, x), wf_mul(t, alp, x)), one)
            require(quad != z, f"WF({t}) quadratic reducible at {x}")
            for y in elems:
                require(wf_mul(t, x, y) == wf_mul(t, y, x), f"WF({t}) non-commutative")
                if x != z and y != z:
                    require(wf_mul(t, x, y) != z, f"WF({t}) zero divisor found")
                if t <= 1:
                    for w in elems:
                        require(
                            wf_mul(t, wf_mul(t, x, y), w) == wf_mul(t, x, wf_mul(t, y, w)),
                            f"WF({t}) non-associative",
                        )

    elems3 = wf_elements(3)
    z3 = wf_zero(3)
    one3 = wf_one(3)
    alp3 = wf_alpha(3)
    require(len(elems3) == 256, "WF(3) size != 256")
    for x in elems3:
        quad3 = wf_add(3, wf_add(3, wf_mul(3, x, x), wf_mul(3, alp3, x)), one3)
        require(quad3 != z3, "WF(3) quadratic reducible")
        if x != z3:
            invs = [y for y in elems3 if wf_mul(3, x, y) == one3]
            require(len(invs) == 1, f"WF(3) element lacked unique inverse: count={len(invs)}")

    kr_asymptotic = Fraction(2809, 2048)
    upstream_bound = Fraction(14238, 10000)
    davydov_27_19 = Fraction(729, 512)
    require(Fraction(1, 1) < kr_asymptotic < upstream_bound < davydov_27_19 < Fraction(2, 1),
            "Rational bound chain broken")

    q3 = 256
    n3 = 53 * q3
    ball_n3 = 1 + n3 + (n3 * (n3 - 1)) // 2
    density_t3 = Fraction(ball_n3, 1024 * q3 * q3)
    sharp_env_t3 = Fraction(2809, 2048) + Fraction(1, 32 * q3)
    require(density_t3 <= sharp_env_t3 < upstream_bound, "t=3 lifted code failed < 1.4238")

    return {
        "kr53_syndromes_covered": len(witnesses),
        "wf_towers_verified": [2, 4, 16, 256],
        "kr_asymptotic_bound": f"{kr_asymptotic} = {float(kr_asymptotic):.11f}",
        "upstream_literal_bound": f"{upstream_bound} = {float(upstream_bound):.4f}",
        "davydov_27_19_bound": f"{davydov_27_19} = {float(davydov_27_19):.9f}",
        "lifted_t3_n13568_density": f"{density_t3} = {float(density_t3):.9f}",
    }


def verify_upstream_and_lean_files() -> Dict[str, object]:
    """Audit live 40.lean and Green40Audit_20261217.lean when accessible on filesystem."""
    forbidden_char = chr(36)
    f_tilde_theorems = [t[1] for t in EXPECTED_LIVE_THEOREMS if t[4]]
    require(len(EXPECTED_LIVE_THEOREMS) == 10, "Expected 10 theorems in 40.lean")
    require(len(f_tilde_theorems) == 3, "Expected 3 theorems referencing f_tilde")
    for missing in MISSING_SEARCHED_NAMES:
        require(
            all(t[1] != missing for t in EXPECTED_LIVE_THEOREMS),
            f"Unexpectedly matched missing identifier {missing}",
        )

    report: Dict[str, object] = {
        "blg_id": "BLG-12EF2AB5",
        "oku_receipts": [
            "OKU-590D7682F9699DFF",
            "OKU-E65001071C5442B4",
            "OKU-E21290596A53002F",
        ],
        "verdict": "KISMI_DOGRULANDI",
        "f_tilde_theorems_count": len(f_tilde_theorems),
        "f_tilde_theorems": f_tilde_theorems,
        "stale_vs_live_line_shifts": [
            {
                "theorem": name,
                "stale_line_d9f6ffa8": stale_ln,
                "live_line_f0382f3a": live_ln,
                "delta": live_ln - stale_ln,
            }
            for (live_ln, name, _, _, _), stale_ln in zip(
                EXPECTED_LIVE_THEOREMS, STALE_GOREV_THEOREM_LINES
            )
        ],
    }

    upstream_path = (
        "/home/alp/workspace/matematik-hatti/fc-upstream/"
        "FormalConjectures/GreensOpenProblems/40.lean"
    )
    if os.path.exists(upstream_path):
        with open(upstream_path, "rb") as fh:
            raw = fh.read()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        git_blob = hashlib.sha1(f"blob {len(raw)}\0".encode("utf-8") + raw).hexdigest()
        sha256_hex = hashlib.sha256(raw).hexdigest()
        require(len(raw) == EXPECTED_UPSTREAM_BYTES, f"40.lean byte mismatch: {len(raw)}")
        require(len(text) == EXPECTED_UPSTREAM_CHARS, f"40.lean char mismatch: {len(text)}")
        require(len(lines) == EXPECTED_UPSTREAM_LINES, f"40.lean line mismatch: {len(lines)}")
        require(git_blob == EXPECTED_UPSTREAM_GIT_BLOB_SHA1, f"Git blob mismatch: {git_blob}")
        require(sha256_hex == EXPECTED_UPSTREAM_SHA256, f"SHA256 mismatch: {sha256_hex}")

        for name in MISSING_SEARCHED_NAMES:
            require(name not in text, f"Missing name {name} found in 40.lean")

        found_theorems: List[Tuple[int, str, bool]] = []
        for idx, line in enumerate(lines, 1):
            m = re.match(r"^\s*theorem\s+([^\s(:]+)", line)
            if m:
                stmt_window = " ".join(lines[idx - 1 : min(len(lines), idx + 2)])
                found_theorems.append((idx, m.group(1), "f_tilde" in stmt_window))
        require(
            found_theorems == [(ln, nm, ft) for ln, nm, _, _, ft in EXPECTED_LIVE_THEOREMS],
            f"Theorem list mismatch: {found_theorems}",
        )
        require("The only value known is" in lines[70], "Expected line 71 docstring")
        require("The best-known upper bound for" in lines[95], "Expected line 96 docstring")
        require("PALOMAR-2026-11-27-000029" in lines[91], "Expected line 92 Palomar link")
        report["upstream_on_disk_verified"] = True
        report["upstream_git_blob_sha1"] = git_blob
        report["upstream_sha256"] = sha256_hex
    else:
        report["upstream_on_disk_verified"] = False

    lean_candidates = [
        "/home/alp/workspace/agent-hub/projects/konu3_leankapi/Green40Audit_20261217.lean",
        "/working_dir/c_423fcdac4633c09b/artifacts/file_generation/ttl=63d/intermediate/Green40Audit_20261217.lean",
    ]
    lean_checked = False
    for lp in lean_candidates:
        if lp and os.path.exists(lp):
            with open(lp, "rb") as fh:
                lraw = fh.read()
            ltxt = lraw.decode("utf-8")
            require(forbidden_char not in ltxt, "Lean file contains ASCII 36")
            no_block = re.sub(r"/-.*?-/", "", ltxt, flags=re.DOTALL)
            no_comments = re.sub(r"--[^\n]*", "", no_block)
            for bad_tok in ("sorry", "admit", "native_decide"):
                require(
                    re.search(rf"\b{bad_tok}\b", no_comments) is None,
                    f"Forbidden token {bad_tok} in Lean code",
                )
            require(
                re.search(r"^\s*axiom\b", no_comments, flags=re.MULTILINE) is None,
                "Custom axiom declaration found in Lean code",
            )
            lean_checked = True
            report["lean_audit_file"] = {
                "bytes": len(lraw),
                "lines": len(ltxt.splitlines()),
                "sha256": hashlib.sha256(lraw).hexdigest(),
                "chr36_count": 0,
                "sorry_count": 0,
                "native_decide_count": 0,
                "custom_axioms": 0,
            }
            break
    report["lean_file_on_disk_verified"] = lean_checked
    return report


def verify_sympy_and_z3() -> Dict[str, object]:
    """Run independent SymPy symbolic & Z3 SMT proofs whenever installed."""
    out: Dict[str, object] = {"sympy_available": False, "z3_available": False}

    try:
        import sympy as sp  # type: ignore

        out["sympy_available"] = True
        out["sympy_version"] = sp.__version__
        n_sym, q_sym = sp.symbols("n q", positive=True, integer=True)
        ball2 = 1 + n_sym + sp.binomial(n_sym, 2)
        require(sp.simplify(2 * ball2 - (2 + n_sym * (n_sym + 1))) == 0, "SymPy ball2 identity")
        lifted_density = (1 + 53 * q_sym + sp.binomial(53 * q_sym, 2)) / (1024 * q_sym**2)
        lim_val = sp.limit(lifted_density, q_sym, sp.oo)
        require(lim_val == sp.Rational(2809, 2048), f"SymPy limit mismatch: {lim_val}")

        davydov_density = (1 + 27 * q_sym + sp.binomial(27 * q_sym, 2)) / (256 * q_sym**2)
        lim_dav = sp.limit(davydov_density, q_sym, sp.oo)
        require(lim_dav == sp.Rational(729, 512), f"SymPy Davydov limit mismatch: {lim_dav}")
        require(
            bool(sp.Rational(1, 1) < lim_val < sp.Rational(14238, 10000) < lim_dav),
            "SymPy rational inequality failed",
        )
        ub_vals = [sp.Integer(rv) ** rv / sp.factorial(rv) for rv in (0, 1, 2)]
        require(ub_vals == [1, 1, 2], f"SymPy r^r/r! values mismatch: {ub_vals}")
        out["sympy_checks"] = {
            "kr53_limit": str(lim_val),
            "davydov27_limit": str(lim_dav),
            "upper_bound_r0_1_2": [str(v) for v in ub_vals],
        }
    except ImportError:
        pass

    try:
        import z3  # type: ignore

        out["z3_available"] = True
        out["z3_version"] = z3.get_version_string()

        s1 = z3.Solver()
        v_card = z3.Real("v_card")
        b_card = z3.Real("b_card")
        pow2n = z3.Real("pow2n")
        s1.add(v_card >= 1, b_card >= 1, pow2n >= 1)
        s1.add(v_card * b_card >= pow2n)
        s1.add((v_card * b_card) / pow2n < 1)
        require(s1.check() == z3.unsat, "Z3 sphere-covering lower bound not UNSAT")

        s2 = z3.Solver()
        s2.add(z3.QVal(729, 512) <= z3.QVal(14238, 10000))
        require(s2.check() == z3.unsat, "Z3 Davydov <= 1.4238 should be UNSAT")

        s3 = z3.Solver()
        s3.add(z3.Not(z3.QVal(2809, 2048) <= z3.QVal(14238, 10000)))
        require(s3.check() == z3.unsat, "Z3 2809/2048 > 1.4238 should be UNSAT")

        def gf4_mul(a0, a1, b0, b1):
            ac = z3.And(a0, b0)
            bd = z3.And(a1, b1)
            ad = z3.And(a0, b1)
            bc = z3.And(a1, b0)
            return (z3.Xor(ac, bd), z3.Xor(z3.Xor(ad, bc), bd))

        def gf4_alpha_mul(x0, x1):
            return gf4_mul(z3.BoolVal(False), z3.BoolVal(True), x0, x1)

        def gf16_add(u, v):
            return tuple(z3.Xor(u[k], v[k]) for k in range(4))

        def gf16_mul(u, v):
            ac0, ac1 = gf4_mul(u[0], u[1], v[0], v[1])
            bd0, bd1 = gf4_mul(u[2], u[3], v[2], v[3])
            ad0, ad1 = gf4_mul(u[0], u[1], v[2], v[3])
            bc0, bc1 = gf4_mul(u[2], u[3], v[0], v[1])
            abd0, abd1 = gf4_alpha_mul(bd0, bd1)
            return (
                z3.Xor(ac0, bd0),
                z3.Xor(ac1, bd1),
                z3.Xor(z3.Xor(ad0, bc0), abd0),
                z3.Xor(z3.Xor(ad1, bc1), abd1),
            )

        u_vars = [z3.Bool(f"u_{k}") for k in range(4)]
        v_vars = [z3.Bool(f"v_{k}") for k in range(4)]
        prod_uv = gf16_mul(u_vars, v_vars)
        s_zd = z3.Solver()
        s_zd.add(z3.Or(*u_vars))
        s_zd.add(z3.Or(*v_vars))
        s_zd.add(*[z3.Not(prod_uv[k]) for k in range(4)])
        require(s_zd.check() == z3.unsat, "Z3 found zero divisor in WF(2)=GF(16)")

        y_vars = [z3.Bool(f"y_{k}") for k in range(4)]
        alpha2 = (z3.BoolVal(False), z3.BoolVal(False), z3.BoolVal(True), z3.BoolVal(False))
        one2 = (z3.BoolVal(True), z3.BoolVal(False), z3.BoolVal(False), z3.BoolVal(False))
        quad_y = gf16_add(gf16_add(gf16_mul(y_vars, y_vars), gf16_mul(alpha2, y_vars)), one2)
        s_irred = z3.Solver()
        s_irred.add(*[z3.Not(quad_y[k]) for k in range(4)])
        require(s_irred.check() == z3.unsat, "Z3 found root of y^2 + alpha_2*y + 1 in WF(2)")

        ball5_1 = [x for x in range(32) if x.bit_count() <= 1]
        s_k5 = z3.Solver()
        sel = [z3.Bool(f"c_{x}") for x in range(32)]
        s_k5.add(sel[0])
        s_k5.add(z3.PbLe([(sel[x], 1) for x in range(32)], 6))
        for target in range(32):
            s_k5.add(z3.Or(*[sel[target ^ b] for b in ball5_1]))
        require(s_k5.check() == z3.unsat, "Z3 unexpectedly found 6-codeword cover of F_2^5")

        out["z3_checks"] = {
            "sphere_covering_lower_bound_violation": "UNSAT",
            "davydov_729_512_le_1_4238": "UNSAT",
            "kr_2809_2048_gt_1_4238": "UNSAT",
            "wf2_gf16_zero_divisors": "UNSAT",
            "wf2_gf16_quadratic_root": "UNSAT",
            "f2_5_radius1_size6_cover": "UNSAT (proving K(5,1)=7 < K_lin(5,1)=8)",
        }
    except ImportError:
        pass

    return out


def main() -> int:
    hygiene = verify_self_hygiene()
    edge_hamming = verify_edge_cases_and_hamming()
    kr_wf = verify_kr53_and_wiedemann()
    upstream_lean = verify_upstream_and_lean_files()
    sympy_z3 = verify_sympy_and_z3()

    summary = {
        "status": "ALL_CHECKS_PASSED",
        "python_optimize_flag": sys.flags.optimize,
        "hygiene": hygiene,
        "upstream_and_lean_audit": upstream_lean,
        "edge_cases_and_hamming": edge_hamming,
        "kr53_and_wiedemann": kr_wf,
        "sympy_and_z3": sympy_z3,
    }
    output_text = json.dumps(summary, indent=2, sort_keys=True)
    require(chr(36) not in output_text, "Output JSON unexpectedly contained ASCII 36")
    print(output_text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
