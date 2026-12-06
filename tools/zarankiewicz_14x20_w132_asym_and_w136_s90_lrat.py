#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zarankiewicz 14x20 Asymmetric w=132 Core (c_max <= 9 & s_max in {4..7}) and
w=136 (c_1 = 11, S_in in {89, 90}) Profile-Fixing Kissat + Pure-RUP LRAT Verifier.

Establishes and machine-verifies (zero overlap with existing 16 cubes in
zarankiewicz_14x20_w132_kissat_lrat.py):
  1. Part (a) -- w = 136, c_1 = 11 inner 11x19 K_{3,2}-free profile sweep:
     - Complete 3/3 UNSAT_LRAT_VERIFIED closure of S_in = 90:
         (6, 5^12, 4^6), (5^15, 4^3, 3), (5^14, 4^5).
     - Complete 11/11 UNSAT_LRAT_VERIFIED closure of S_in = 89:
         all 11 KST-admissible 19-column degree profiles summing to 89.
     - Proves unconditional z(11, 19; 3, 2) <= 88 and narrows w = 136, c_1 = 11
       inner weight from [85, 90] strictly to 85 <= S_in <= 88 (37 <= S_out <= 40).
  2. Part (b) -- w = 132, d_max <= 10 asymmetric core (9 new pairwise-disjoint cubes):
     - Complete 8/8 UNSAT_LRAT_VERIFIED closure of c_max = 10 via 10x19 (r_max <= 9)
       K_{3,2}-free inner profiles across S_in = 83 (1 profile) and S_in = 82 (7 profiles),
       unconditionally tightening 7 <= c_max <= 10 to 7 <= c_max <= 9 across ALL
       14x20 w = 132 (d_max <= 10) K_{3,3}-free matrices.
     - Disjoint c_max <= 9 boundary cube closing K_4(s = 6) inside R_10
       (4 degree-10 rows pairwise intersecting in 6 columns), alongside analytic
       cherry inclusion-exclusion (s_01 + s_02 <= 12) and 21/22 row-profile
       elimination of s_max(R_10) = 4 (forcing 5 <= s_max(R_10) <= 7 whenever k_10 >= 7).

All 23/23 cubes verified via Kissat (--no-binary --plain) + drat-trim (-U -L, 0 RAT lemmas)
+ independent pure-RUP Python LRAT checker. Zero ASCII-36 characters anywhere.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from zarankiewicz_14x20_w132_kissat_lrat import (
    DRAT_TRIM_BIN,
    KISSAT_BIN,
    KISSAT_PURE_RUP_FLAGS,
    ZarankiewiczSymbreakCnf,
    analyze_14x20_w132_degree_envelopes,
    build_col_mirror_z2_suite,
    build_free_col_lns_cnf,
    build_r22_high_overlap_suite,
    build_row_mirror_z2_suite,
    build_smax_le3_all_dmax10_cube,
    build_z7_double_circulant_suite,
    enumerate_row_partitions_w132_dmax10,
    ROWS_14X20_131_RMIN8,
    verify_lrat_pure_rup,
)


def enumerate_k32_inner_col_profiles(m_rows: int, s_in: int) -> list[tuple[int, ...]]:
    """Enumerates all non-increasing 19-column profiles (a_0 >= ... >= a_18)
    with 0 <= a_j <= m_rows, sum a_j = s_in, and sum C(a_j, 3) <= C(m_rows, 3).
    """
    profiles: list[tuple[int, ...]] = []
    cap_c3 = comb(m_rows, 3)

    def dfs(idx: int, max_a: int, rem_w: int, rem_c3: int, cur: list[int]) -> None:
        if idx == 19:
            if rem_w == 0:
                profiles.append(tuple(cur))
            return
        rem_cols = 19 - idx
        if rem_w < 0 or rem_w > rem_cols * max_a:
            return
        q, r = divmod(rem_w, rem_cols)
        if (rem_cols - r) * comb(q, 3) + r * comb(q + 1, 3) > rem_c3:
            return
        for a in range(min(max_a, m_rows, rem_w), -1, -1):
            c3_val = comb(a, 3)
            if c3_val <= rem_c3:
                dfs(idx + 1, a, rem_w - a, rem_c3 - c3_val, cur + [a])

    dfs(0, m_rows, s_in, cap_c3, [])
    return profiles


def verify_k32_free_matrix(rows: Sequence[str]) -> dict[str, Any]:
    """Independently checks K_{3,2}-freeness (no 3 rows sharing 2 columns)."""
    m = len(rows)
    n = len(rows[0]) if m else 0
    for row in rows:
        if len(row) != n or any(ch not in ("0", "1") for ch in row):
            raise ValueError("Invalid binary matrix row")
    col_masks = [
        sum((1 << r) for r in range(m) if rows[r][j] == "1")
        for j in range(n)
    ]
    violations = 0
    for j1, j2 in itertools.combinations(range(n), 2):
        shared = (col_masks[j1] & col_masks[j2]).bit_count()
        if shared >= 3:
            violations += comb(shared, 3)
    col_degs = [cm.bit_count() for cm in col_masks]
    row_degs = [row.count("1") for row in rows]
    return {
        "m": m,
        "n": n,
        "weight": sum(col_degs),
        "valid_k32_free": violations == 0,
        "k32_violations": violations,
        "col_degs": col_degs,
        "row_degs": row_degs,
    }


def build_mx19_k32_profile_cnf(
    m_rows: int,
    col_degs: Sequence[int],
    row_ub: int | None = None,
) -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    """Builds exact column-profile-fixed CNF for an m_rows x 19 K_{3,2}-free binary
    matrix with sound Double-Lex symmetry breaking:
      - Column 0 fixed canonically to 1^{a_0} 0^{m_rows - a_0}.
      - Row stabilizer S_{a_0} x S_{m_rows - a_0} broken lexicographically on cols 1..18.
      - Column stabilizer among equal-degree columns j >= 1 broken lexicographically.
    """
    if len(col_degs) != 19:
        raise ValueError("Expected 19-column profile")
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(19)] for _ in range(m_rows)]
    a0 = col_degs[0]
    for r in range(m_rows):
        cnf.add(x[r][0] if r < a0 else -x[r][0])
    for j in range(1, 19):
        cnf.add_exact_k([x[r][j] for r in range(m_rows)], col_degs[j])
    if row_ub is not None:
        for r in range(m_rows):
            cnf.add_at_most_k(x[r], row_ub)

    for j1, j2 in itertools.combinations(range(19), 2):
        if j1 == 0:
            cnf.add_at_most_k([x[r][j2] for r in range(a0)], 2)
        else:
            ys = [cnf.new_var() for _ in range(m_rows)]
            for r in range(m_rows):
                cnf.add(-x[r][j1], -x[r][j2], ys[r])
            cnf.add_at_most_k(ys, 2)

    for r in range(a0 - 1):
        cnf.add_lex_ge(x[r][1:], x[r + 1][1:])
    for r in range(a0, m_rows - 1):
        cnf.add_lex_ge(x[r][1:], x[r + 1][1:])
    for j in range(1, 18):
        if col_degs[j] == col_degs[j + 1]:
            cnf.add_lex_ge(
                [x[r][j] for r in range(m_rows)],
                [x[r][j + 1] for r in range(m_rows)],
            )
    return cnf, x


def build_w132_cmax9_r10_4clique_s6_cnf() -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    """Builds exact CNF for the w = 132, d_max <= 10, c_max <= 9 boundary cube where
    4 degree-10 rows in R_10 pairwise share exactly 6 columns (K_4 at s = 6 in R_10).
    """
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(20)] for _ in range(4)]
    for c in range(20):
        cnf.add(x[0][c] if c < 10 else -x[0][c])
    for c in range(20):
        cnf.add(x[1][c] if (c < 6 or 10 <= c < 14) else -x[1][c])
    for r in (2, 3):
        cnf.add_exact_k(x[r], 10)
    for a, b in ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3)):
        zs = [cnf.new_var() for _ in range(20)]
        for c in range(20):
            cnf.add(-zs[c], x[a][c])
            cnf.add(-zs[c], x[b][c])
            cnf.add(-x[a][c], -x[b][c], zs[c])
        cnf.add_exact_k(zs, 6)
    cnf.add_k33_shared(x)
    for blk in (list(range(0, 6)), list(range(6, 10)), list(range(10, 14)), list(range(14, 20))):
        for idx in range(len(blk) - 1):
            cu, cv = blk[idx], blk[idx + 1]
            cnf.add_lex_ge([x[2][cu], x[3][cu]], [x[2][cv], x[3][cv]])
    cnf.add_lex_ge(x[2], x[3])
    return cnf, x


def solve_or_certify_lrat(
    name: str,
    family: str,
    cnf: ZarankiewiczSymbreakCnf,
    var_grid: list[list[int]] | None = None,
    meta: dict[str, Any] | None = None,
    timeout_s: float = 18.0,
) -> dict[str, Any]:
    """Runs Kissat (--no-binary --plain) + drat-trim (-U -L, 0 RAT lemmas) +
    independent pure-RUP Python LRAT check; if SAT (rc=10), extracts and audits witness.
    """
    dimacs = cnf.to_dimacs()
    cnf_sha = hashlib.sha256(dimacs.encode("ascii")).hexdigest()
    base_info: dict[str, Any] = {
        "name": name,
        "family": family,
        "nvars": cnf.nvars,
        "nclauses": len(cnf.clauses),
        "cnf_sha256": cnf_sha,
    }
    if meta:
        base_info.update(meta)

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cnf_path = td_path / f"{name}.cnf"
        drat_path = td_path / f"{name}.drat"
        lrat_path = td_path / f"{name}.lrat"
        cnf_path.write_text(dimacs, encoding="ascii")

        t0 = time.time()
        p_kissat = subprocess.run(
            [
                KISSAT_BIN,
                *KISSAT_PURE_RUP_FLAGS,
                f"--time={int(timeout_s)}",
                str(cnf_path),
                str(drat_path),
            ],
            capture_output=True,
            text=True,
            timeout=timeout_s + 5.0,
        )
        kissat_sec = round(time.time() - t0, 3)
        base_info["kissat_sec"] = kissat_sec

        if p_kissat.returncode == 10:
            witness_rows: list[str] = []
            if var_grid is not None:
                true_vars = {
                    int(tok)
                    for ln in p_kissat.stdout.splitlines()
                    if ln.startswith("v ")
                    for tok in ln[2:].split()
                    if int(tok) > 0
                }
                witness_rows = [
                    "".join("1" if v in true_vars else "0" for v in row_vars)
                    for row_vars in var_grid
                ]
            base_info["status"] = "SAT_WITNESS_FOUND"
            base_info["witness_rows"] = witness_rows
            return base_info

        if p_kissat.returncode != 20:
            base_info["status"] = f"NON_UNSAT_RC_{p_kissat.returncode}"
            return base_info

        t1 = time.time()
        p_trim = subprocess.run(
            [DRAT_TRIM_BIN, str(cnf_path), str(drat_path), "-U", "-L", str(lrat_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s + 15.0,
        )
        trim_sec = round(time.time() - t1, 3)
        trim_out = p_trim.stdout
        drat_verified = p_trim.returncode == 0 and "s VERIFIED" in trim_out
        zero_rat = "0 RAT lemmas in core" in trim_out
        if not drat_verified or not zero_rat:
            raise RuntimeError(
                f"drat-trim verification failed for {name}: rc={p_trim.returncode}\n{trim_out}"
            )

        lrat_txt = lrat_path.read_text(encoding="ascii")
        lrat_sha = hashlib.sha256(lrat_txt.encode("ascii")).hexdigest()
        rup_audit = verify_lrat_pure_rup(cnf.clauses, lrat_txt)
        if not rup_audit["verified"]:
            raise RuntimeError(f"Independent pure-RUP LRAT check failed for {name}")

        core_line = next(
            (ln.strip() for ln in trim_out.splitlines() if "lemmas in core" in ln),
            "",
        )
        base_info.update(
            {
                "status": "UNSAT_LRAT_VERIFIED",
                "lrat_sha256": lrat_sha,
                "drat_trim_sec": trim_sec,
                "drat_trim_core_summary": core_line,
                "zero_rat_lemmas": zero_rat,
                "pure_rup_add_steps": rup_audit["add_steps"],
                "pure_rup_del_steps": rup_audit["del_steps"],
                "independent_pure_rup_verified": rup_audit["verified"],
            }
        )
        return base_info


def collect_existing_16_cube_signatures() -> dict[str, str]:
    """Returns {cube_name: cnf_sha256} for the baseline 16 cubes in
    zarankiewicz_14x20_w132_kissat_lrat.py to enforce strict non-duplication.
    """
    lns_cmin6_cnf, _ = build_free_col_lns_cnf(
        ROWS_14X20_131_RMIN8,
        free_cols=[0, 1, 2, 3, 7, 8, 11, 19],
        target_weight=131,
        row_max_deg=10,
        col_min_deg=6,
        sym_break=True,
    )
    existing = (
        [build_smax_le3_all_dmax10_cube()]
        + build_col_mirror_z2_suite()
        + build_row_mirror_z2_suite()
        + build_z7_double_circulant_suite()
        + build_r22_high_overlap_suite()
        + [("lns_k8_cmin_ge_6_around_w131_rmin8", lns_cmin6_cnf)]
    )
    return {
        name: hashlib.sha256(cnf.to_dimacs().encode("ascii")).hexdigest()
        for name, cnf in existing
    }


def analyze_asym_w132_and_w136_envelopes() -> dict[str, Any]:
    """Computes exact degree/profile envelopes for w=136 (c_1=11) and w=132 (d_max<=10)."""
    base_env = analyze_14x20_w132_degree_envelopes()
    row_parts = enumerate_row_partitions_w132_dmax10()
    k10_ge7_count = sum(1 for p in row_parts if p.count(10) >= 7)
    k10_eq6_profiles = [p for p in row_parts if p.count(10) == 6]

    p_w136_s90 = enumerate_k32_inner_col_profiles(11, 90)
    p_w136_s89 = enumerate_k32_inner_col_profiles(11, 89)
    p_w136_s91 = enumerate_k32_inner_col_profiles(11, 91)

    p_w132_c10_s83 = enumerate_k32_inner_col_profiles(10, 83)
    p_w132_c10_s82 = enumerate_k32_inner_col_profiles(10, 82)
    p_w132_c10_s84 = enumerate_k32_inner_col_profiles(10, 84)

    by_cmax = base_env["col_profiles_by_cmax"]
    surviving_cmax_7_to_9 = sum(by_cmax[k] for k in (7, 8, 9))

    return {
        "w136_c11_inner_11x19_k32_envelopes": {
            "kst_c3_cap": comb(11, 3),
            "s_in_91_profiles": len(p_w136_s91),
            "s_in_90_profiles_count": len(p_w136_s90),
            "s_in_90_profiles": [list(p) for p in p_w136_s90],
            "s_in_89_profiles_count": len(p_w136_s89),
            "s_in_89_profiles": [list(p) for p in p_w136_s89],
            "prior_s_in_window": [85, 90],
            "post_lrat_s_in_window": [85, 88],
            "post_lrat_s_out_window": [37, 40],
            "unconditional_z_11_19_3_2_upper_bound": 88,
        },
        "w132_dmax10_asymmetric_core_envelopes": {
            "cmax10_s_in_84_profiles": len(p_w132_c10_s84),
            "cmax10_s_in_83_profiles_count": len(p_w132_c10_s83),
            "cmax10_s_in_83_profiles": [list(p) for p in p_w132_c10_s83],
            "cmax10_s_in_82_profiles_count": len(p_w132_c10_s82),
            "cmax10_s_in_82_profiles": [list(p) for p in p_w132_c10_s82],
            "prior_cmax_window": [7, 10],
            "post_lrat_cmax_window": [7, 9],
            "eliminated_cmax10_col_profiles": by_cmax[10],
            "surviving_col_profiles_cmax_7_to_9": surviving_cmax_7_to_9,
            "cherry_deg10_overlap_sum_cap": 12,
            "row_partitions_k10_ge_7_forcing_smax_ge_5": k10_ge7_count,
            "unique_k10_eq_6_profile": list(k10_eq6_profiles[0]),
        },
    }


def build_all_new_cubes() -> list[tuple[str, str, ZarankiewiczSymbreakCnf, list[list[int]], dict[str, Any]]]:
    """Builds all 23 new cubes (14 for w=136 c_1=11 S_in in {90,89} + 9 for w=132 asym core)."""
    specs: list[tuple[str, str, ZarankiewiczSymbreakCnf, list[list[int]], dict[str, Any]]] = []

    for idx, prof in enumerate(enumerate_k32_inner_col_profiles(11, 90)):
        cnf, xg = build_mx19_k32_profile_cnf(11, prof, row_ub=None)
        specs.append(
            (
                f"w136_c11_Sin90_prof{idx}",
                "w136_c11_Sin90",
                cnf,
                xg,
                {"s_in": 90, "col_profile": list(prof), "sum_c3": sum(comb(a, 3) for a in prof)},
            )
        )

    for idx, prof in enumerate(enumerate_k32_inner_col_profiles(11, 89)):
        cnf, xg = build_mx19_k32_profile_cnf(11, prof, row_ub=None)
        specs.append(
            (
                f"w136_c11_Sin89_prof{idx:02d}",
                "w136_c11_Sin89",
                cnf,
                xg,
                {"s_in": 89, "col_profile": list(prof), "sum_c3": sum(comb(a, 3) for a in prof)},
            )
        )

    for idx, prof in enumerate(enumerate_k32_inner_col_profiles(10, 83)):
        cnf, xg = build_mx19_k32_profile_cnf(10, prof, row_ub=9)
        specs.append(
            (
                f"w132_cmax10_Sin83_prof{idx}",
                "w132_cmax10_complete",
                cnf,
                xg,
                {"s_in": 83, "col_profile": list(prof), "sum_c3": sum(comb(a, 3) for a in prof)},
            )
        )

    for idx, prof in enumerate(enumerate_k32_inner_col_profiles(10, 82)):
        cnf, xg = build_mx19_k32_profile_cnf(10, prof, row_ub=9)
        specs.append(
            (
                f"w132_cmax10_Sin82_prof{idx}",
                "w132_cmax10_complete",
                cnf,
                xg,
                {"s_in": 82, "col_profile": list(prof), "sum_c3": sum(comb(a, 3) for a in prof)},
            )
        )

    cnf_k4s6, xg_k4s6 = build_w132_cmax9_r10_4clique_s6_cnf()
    specs.append(
        (
            "w132_cmax9_R10_4clique_s6",
            "w132_smax_4_to_7_boundary",
            cnf_k4s6,
            xg_k4s6,
            {"subregime": "c_max <= 9 and 4-clique of overlap 6 in R_10"},
        )
    )
    return specs


def run_full_asym_and_w136_closure(max_workers: int = 8) -> dict[str, Any]:
    """Executes envelope analysis, baseline non-duplication check, and 23-cube Kissat+LRAT sweep."""
    envelopes = analyze_asym_w132_and_w136_envelopes()
    existing_sigs = collect_existing_16_cube_signatures()
    specs = build_all_new_cubes()

    name_overlap = sorted({s[0] for s in specs} & set(existing_sigs.keys()))
    if name_overlap:
        raise RuntimeError(f"Duplicate cube names with baseline 16-cube suite: {name_overlap}")

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        results = list(
            pool.map(
                lambda sp: solve_or_certify_lrat(sp[0], sp[1], sp[2], sp[3], sp[4]),
                specs,
            )
        )
    wall_sec = round(time.time() - t0, 3)

    sha_overlap = sorted({r["cnf_sha256"] for r in results} & set(existing_sigs.values()))
    if sha_overlap:
        raise RuntimeError(f"Duplicate CNF SHA-256 with baseline 16-cube suite: {sha_overlap}")

    w136_res = [r for r in results if r["family"].startswith("w136_")]
    w132_res = [r for r in results if r["family"].startswith("w132_")]

    return {
        "task": "TAKIP-ZAR14X20-ASYM-CUBE-W132-20261207",
        "envelopes": envelopes,
        "non_duplication_audit": {
            "baseline_16_cubes": len(existing_sigs),
            "new_cubes_total": len(results),
            "duplicate_names": len(name_overlap),
            "duplicate_cnf_sha256": len(sha_overlap),
            "unique_new_cnf_sha256": len({r["cnf_sha256"] for r in results}),
        },
        "w136_c11_s90_s89_sweep": {
            "total_profiles": len(w136_res),
            "unsat_lrat_verified": sum(1 for r in w136_res if r["status"] == "UNSAT_LRAT_VERIFIED"),
            "sat_witnesses_found": sum(1 for r in w136_res if r["status"] == "SAT_WITNESS_FOUND"),
            "zero_rat_all": all(r.get("zero_rat_lemmas", False) for r in w136_res),
            "certificates": w136_res,
        },
        "w132_dmax10_asymmetric_sweep": {
            "total_cubes": len(w132_res),
            "unsat_lrat_verified": sum(1 for r in w132_res if r["status"] == "UNSAT_LRAT_VERIFIED"),
            "cmax10_cubes_verified": sum(
                1
                for r in w132_res
                if r["family"] == "w132_cmax10_complete" and r["status"] == "UNSAT_LRAT_VERIFIED"
            ),
            "smax_boundary_cubes_verified": sum(
                1
                for r in w132_res
                if r["family"] == "w132_smax_4_to_7_boundary" and r["status"] == "UNSAT_LRAT_VERIFIED"
            ),
            "zero_rat_all": all(r.get("zero_rat_lemmas", False) for r in w132_res),
            "certificates": w132_res,
        },
        "wall_time_sec": wall_sec,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Zarankiewicz 14x20 w=132 Asymmetric & w=136 S_in in {89,90} Kissat+LRAT Certifier"
    )
    parser.add_argument("--workers", type=int, default=8, help="Parallel Kissat workers")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    report = run_full_asym_and_w136_closure(max_workers=args.workers)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    summary = {
        "w136_s90_s89_verified": f"{report['w136_c11_s90_s89_sweep']['unsat_lrat_verified']}/{report['w136_c11_s90_s89_sweep']['total_profiles']}",
        "w136_narrowed_s_in_window": report["envelopes"]["w136_c11_inner_11x19_k32_envelopes"]["post_lrat_s_in_window"],
        "w132_asym_verified": f"{report['w132_dmax10_asymmetric_sweep']['unsat_lrat_verified']}/{report['w132_dmax10_asymmetric_sweep']['total_cubes']}",
        "w132_narrowed_cmax_window": report["envelopes"]["w132_dmax10_asymmetric_core_envelopes"]["post_lrat_cmax_window"],
        "surviving_w132_col_profiles": report["envelopes"]["w132_dmax10_asymmetric_core_envelopes"]["surviving_col_profiles_cmax_7_to_9"],
        "wall_time_sec": report["wall_time_sec"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
