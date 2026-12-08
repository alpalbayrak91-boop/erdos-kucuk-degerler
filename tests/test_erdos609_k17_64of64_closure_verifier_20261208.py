#!/usr/bin/env python3
"""Unit tests for tools/erdos609_k17_64of64_closure_verifier_20261208.py (chr(36) == 0, 0.0000 USD)."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
PROJECTS_ROOT = TESTS_DIR.parent
TOOLS_DIR = PROJECTS_ROOT / "tools"
ARASTIRMA_DIR = PROJECTS_ROOT / "arastirma"

for _d in (TOOLS_DIR, ARASTIRMA_DIR):
    if str(_d) not in sys.path:
        sys.path.insert(0, str(_d))

from erdos609_k17_64of64_closure_verifier_20261208 import (  # noqa: E402
    DEFAULT_MANIFEST_PATH,
    DELTA5_FRONTIER_3,
    LEAN_64OF64_PATH,
    LEAN_SAAT19_PATH,
    SAAT21_DIR,
    SCRIPT_PATH,
    audit_zero_chr36,
    collect_leaves,
    count_lean_decide_usages,
    graft_subtrees,
    resolve_receipt_lrat_path,
    sha256_file,
    verify_64_profile_census,
    verify_lean_module,
    verify_pure_rup_lrat,
    verify_tautology,
)
from k4_erdos609_k17_saat19_delta5_closer_20261208 import (  # noqa: E402
    _CubeClauseView,
    build_saat17_d5_boosted_cnf,
    remap_subset_lrat_to_full_cnf,
)


class TestErdos609K17Closure64of64Verifier20261208(unittest.TestCase):
    def test_exact_64_profile_partition_and_prior_61(self) -> None:
        census = verify_64_profile_census()
        self.assertEqual(census["total_canonical_profiles"], 64)
        self.assertEqual(census["d0_ge_7_closed_profiles"], 51)
        self.assertEqual(census["delta456_prior_closed_profiles"], 8)
        self.assertEqual(census["saat17_d6_monolithic_closed_profiles"], 2)
        self.assertEqual(census["prior_fully_closed_profiles"], 61)
        self.assertEqual(
            tuple(tuple(x) for x in census["delta5_target_profiles"]),
            DELTA5_FRONTIER_3,
        )

    def test_multi_stage_cnc_graft_and_tautology(self) -> None:
        root_tree = ["SPLIT", [], 10, ["LEAF", [10]], ["LEAF", [-10]]]
        s19_sub = {(10,): ["SPLIT", [10], 20, ["LEAF", [10, 20]], ["LEAF", [10, -20]]]}
        t19 = graft_subtrees(root_tree, s19_sub)
        self.assertEqual(verify_tautology(t19), 3)
        s21_sub = {(10, -20): ["SPLIT", [10, -20], 30, ["LEAF", [10, -20, 30]], ["LEAF", [10, -20, -30]]]}
        t21 = graft_subtrees(t19, s21_sub)
        self.assertEqual(verify_tautology(t21), 4)
        self.assertEqual(
            collect_leaves(t21),
            [[10, 20], [10, -20, 30], [10, -20, -30], [-10]],
        )
        bad_tree = ["SPLIT", [], 10, ["LEAF", [10]], ["LEAF", [10]]]
        with self.assertRaises(AssertionError):
            verify_tautology(bad_tree)

    def test_pure_rup_lrat_and_subset_remapper_reject_rat(self) -> None:
        cls = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        good_lrat = ["5 2 0 1 2 0", "6 0 5 3 4 0"]
        res = verify_pure_rup_lrat(2, cls, good_lrat)
        self.assertEqual(res["verified"], 1)
        self.assertEqual(res["rat_steps"], 0)
        self.assertEqual(res["rup_steps"], 2)

        remapped = remap_subset_lrat_to_full_cnf(["5 0 1 2 3 4 0"], [10, 20, 30, 40], 100, 0)
        self.assertEqual(remapped.strip(), "101 0 10 20 30 40 0")
        with self.assertRaises(AssertionError):
            remap_subset_lrat_to_full_cnf(["5 1 0 -2 1 0"], [10, 20], 100, 0)

    def test_lean_decide_census_and_trust0_compilation(self) -> None:
        d64 = count_lean_decide_usages(LEAN_64OF64_PATH)
        self.assertEqual(d64["total_decide_tokens"], 2)
        self.assertEqual(d64["tactic_decide_count"], 2)
        self.assertEqual(d64["term_decide_count"], 0)

        ds19 = count_lean_decide_usages(LEAN_SAAT19_PATH)
        self.assertEqual(ds19["total_decide_tokens"], 3)
        self.assertEqual(ds19["tactic_decide_count"], 2)
        self.assertEqual(ds19["term_decide_count"], 1)

        rep64 = verify_lean_module(LEAN_64OF64_PATH)
        self.assertEqual(rep64["exit_code"], 0)
        self.assertEqual(rep64["sorryAx_count"], 0)
        self.assertEqual(rep64["theorems_count"], 12)
        self.assertGreaterEqual(rep64["zero_axiom_theorems_count"], 5)

    def test_closure_manifest_and_live_sample_rup_recheck(self) -> None:
        self.assertTrue(DEFAULT_MANIFEST_PATH.exists(), f"Missing manifest: {DEFAULT_MANIFEST_PATH}")
        man = json.loads(DEFAULT_MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(man["chr36_count"], 0)
        self.assertEqual(man["pure_rup_lrat_accounting"]["total_rat_steps"], 0)
        self.assertTrue(man["pure_rup_lrat_accounting"]["all_rat_zero_verified"])

        st = man["k17_64_profile_closure_status"]
        self.assertEqual(st["total_canonical_profiles"], 64)
        self.assertEqual(st["saat19_target_narrowed_subleaves_total"], 314)
        self.assertEqual(st["saat19_target_breakdown_5443_5533_5542"], [44, 152, 118])
        closed_n = int(st["saat21_newly_closed_target_subleaves"])
        open_n = int(st["saat21_remaining_open_target_subleaves"])
        self.assertEqual(closed_n + open_n, 314)
        self.assertGreater(closed_n, 0)

        # Live re-verify at least one newly closed Saat-21 subleaf receipt in pure Python
        checked = 0
        for tag, p_ent in man["delta5_profiles"].items():
            recs = p_ent["saat21_closed_target_receipts"]
            if not recs:
                continue
            best_r = min(recs, key=lambda r: int(r["total_lrat_bytes"]))
            if int(best_r["total_lrat_bytes"]) > 4_000_000:
                continue
            rec_p = Path(best_r["receipt_path"])
            self.assertEqual(sha256_file(rec_p), best_r["receipt_sha256"])
            rec_obj = json.loads(rec_p.read_text(encoding="utf-8"))
            lf0 = rec_obj["leaves"][0]
            lp0 = resolve_receipt_lrat_path(tag, str(lf0["lrat_path"]), SAAT21_DIR)
            nv, cls, _, _, _, _ = build_saat17_d5_boosted_cnf(tuple(p_ent["profile"]), p_ent["mode"])
            py_st = verify_pure_rup_lrat(
                nv,
                _CubeClauseView(cls, [int(x) for x in lf0["cube"]]),
                lp0.read_text(encoding="ascii").splitlines(),
            )
            self.assertEqual(py_st["verified"], 1)
            self.assertEqual(py_st["rat_steps"], 0)
            checked += 1
            break
        self.assertGreaterEqual(checked, 1)

    def test_zero_chr36_kural3_compliance(self) -> None:
        paths = [
            SCRIPT_PATH,
            Path(__file__).resolve(),
            LEAN_64OF64_PATH,
            LEAN_SAAT19_PATH,
            DEFAULT_MANIFEST_PATH,
        ]
        res = audit_zero_chr36(paths)
        self.assertTrue(all(v == 0 for v in res.values()))


if __name__ == "__main__":
    unittest.main()
