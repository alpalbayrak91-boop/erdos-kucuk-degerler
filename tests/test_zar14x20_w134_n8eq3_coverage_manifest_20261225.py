#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittests for n_8=3 machine-readable coverage manifest and --require-complete gate."""
from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import tempfile
import unittest

from tools import verify_zar14x20_w134_n8eq3_coverage_manifest_20261225 as mod


class TestN8Eq3CoverageManifest(unittest.TestCase):
    def setUp(self) -> None:
        self.mpath = Path(mod.__file__).resolve().parent.parent / "data" / "zar14x20_w134_n8eq3_coverage_manifest_20261225.json"
        self.base_doc = json.loads(self.mpath.read_text(encoding="utf-8"))

    def _write_temp(self, doc: dict) -> Path:
        fd = tempfile.NamedTemporaryFile("w", suffix=".json", dir=self.mpath.parent, delete=False, encoding="utf-8")
        try:
            json.dump(doc, fd)
            fd.flush()
        finally:
            fd.close()
        p = Path(fd.name)
        self.addCleanup(lambda: p.unlink(missing_ok=True))
        return p

    @staticmethod
    def _make_leaf_open(doc: dict) -> dict:
        out = copy.deepcopy(doc)
        for ent in out["p4_orb3_3277_orbits"]:
            if ent["id"] == "ORB3_3277_r5_13069":
                ent["status"] = "OPEN"
                ent["depends_on"] = ["N8EQ3_P4_TIGHT77_OV77_EQ5"]
                ent["open_reason"] = "search_in_progress"
                ent["open_detail"] = "synthetic open leaf for unit test"
                ent["certificate"] = None
                ent["independent_verify"] = None
                ent["commit"] = None
                ent["pr"] = None
                ent["carbon_receipt"] = {
                    "audit_model": None,
                    "coi": None,
                    "receipt_ref": None,
                    "status": "NOT_SUBMITTED",
                    "verified_commit": None,
                }
                break
        out["summary"]["orb3_3277_repo_closed"] = 12
        out["summary"]["orb3_3277_open"] = 1
        out["summary"]["n8eq3_complete"] = False
        return out

    @staticmethod
    def _make_leaf_pending_audit(doc: dict) -> dict:
        out = copy.deepcopy(doc)
        for ent in out["p4_orb3_3277_orbits"]:
            if ent["id"] == "ORB3_3277_r5_13069":
                ent["carbon_receipt"] = {
                    "audit_model": None,
                    "coi": None,
                    "receipt_ref": None,
                    "status": "PENDING",
                    "verified_commit": None,
                }
                break
        out["summary"]["n8eq3_complete"] = False
        return out

    def test_no_assert_statements_in_verifier(self) -> None:
        tree = ast.parse(Path(mod.__file__).read_text(encoding="utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [])

    def test_manifest_passes_standard_ci_and_matches_counts(self) -> None:
        res = mod.verify_manifest(self.mpath, require_complete=False)
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_COVERAGE_MANIFEST_OK")
        self.assertTrue(res["n8eq3_complete"])
        self.assertEqual(res["t5461"]["repo_closed"], 77)
        self.assertEqual(res["t5461"]["open"], 0)
        self.assertEqual(res["t5461"]["carbon_pass"], 77)
        self.assertEqual(res["orb3_3277"]["repo_closed"], 13)
        self.assertEqual(res["orb3_3277"]["open"], 0)
        self.assertEqual(res["frontiers"]["repo_closed"], 4)
        self.assertEqual(res["frontiers"]["carbon_pass"], 4)
        self.assertEqual(res["orb3_3277"]["carbon_pass"], 13)
        self.assertTrue(res["proof_dag"]["acyclic"])
        self.assertEqual(res["proof_dag"]["nodes"], 94)

    def test_require_complete_passes_live_manifest_94_of_94(self) -> None:
        res = mod.verify_manifest(self.mpath, require_complete=True)
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_COVERAGE_MANIFEST_OK")
        self.assertTrue(res["require_complete"])
        self.assertTrue(res["n8eq3_complete"])
        self.assertEqual(res["frontiers"]["repo_closed"], 4)
        self.assertEqual(res["frontiers"]["carbon_pass"], 4)
        self.assertEqual(res["t5461"]["repo_closed"], 77)
        self.assertEqual(res["t5461"]["carbon_pass"], 77)
        self.assertEqual(res["orb3_3277"]["repo_closed"], 13)
        self.assertEqual(res["orb3_3277"]["carbon_pass"], 13)
        self.assertEqual(res["proof_dag"]["nodes"], 94)
        self.assertTrue(res["proof_dag"]["acyclic"])

    def test_require_complete_fails_while_open_or_pending_audit(self) -> None:
        pending_doc = self._make_leaf_pending_audit(self.base_doc)
        res_std = mod.verify_manifest(self._write_temp(pending_doc), require_complete=False)
        self.assertFalse(res_std["n8eq3_complete"])
        self.assertEqual(res_std["orb3_3277"]["carbon_pass"], 12)
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(pending_doc), require_complete=True)

        open_doc = self._make_leaf_open(self.base_doc)
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(open_doc), require_complete=True)

    def test_closed_entry_missing_proof_fields_fails_ci(self) -> None:
        bad = copy.deepcopy(self.base_doc)
        bad["p4_orb3_3277_orbits"][-1]["certificate"] = None
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad), require_complete=False)

    def test_closed_entry_bad_sha256_fails_ci(self) -> None:
        bad = copy.deepcopy(self.base_doc)
        bad["p4_orb3_3277_orbits"][0]["certificate"]["sha256"] = "0" * 64
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad), require_complete=False)

    def test_carbon_pass_without_coi0_or_model_fails_ci(self) -> None:
        bad = copy.deepcopy(self.base_doc)
        bad["profiles_and_frontiers"][1]["carbon_receipt"]["status"] = "PASS"
        bad["profiles_and_frontiers"][1]["carbon_receipt"]["coi"] = None
        bad["profiles_and_frontiers"][1]["carbon_receipt"]["audit_model"] = None
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad), require_complete=False)

    def test_open_entry_without_reason_fails_ci(self) -> None:
        valid_open = self._make_leaf_open(self.base_doc)
        res = mod.verify_manifest(self._write_temp(valid_open), require_complete=False)
        self.assertEqual(res["orb3_3277"]["open"], 1)
        bad = copy.deepcopy(valid_open)
        for ent in bad["p4_orb3_3277_orbits"]:
            if ent["status"] == "OPEN":
                ent["open_reason"] = ""
                break
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad), require_complete=False)

    def test_invalid_profile_weight_or_column_count_fails_ci(self) -> None:
        bad_w = copy.deepcopy(self.base_doc)
        bad_w["profiles_and_frontiers"][0]["profile"] = "8:3,7:7,6:10"
        bad_w["profiles_and_frontiers"][0]["scope"] = "P3 = (8:3,7:7,6:10) invalid weight 133"
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad_w), require_complete=False)

        bad_cols = copy.deepcopy(self.base_doc)
        bad_cols["profiles_and_frontiers"][1]["profile"] = "8:3,7:8,6:8"
        bad_cols["profiles_and_frontiers"][1]["scope"] = "P4 = (8:3,7:8,6:8) invalid cols 19"
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad_cols), require_complete=False)

    def test_profile_mismatch_with_certificate_bundle_fails_ci(self) -> None:
        bad = copy.deepcopy(self.base_doc)
        bad["profiles_and_frontiers"][0]["profile"] = "8:3,7:8,6:9"
        bad["profiles_and_frontiers"][0]["scope"] = "P3 = (8:3,7:8,6:9) mismatched bundle profile"
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad), require_complete=False)

    def test_proof_dag_cycle_fails_ci(self) -> None:
        bad = copy.deepcopy(self.base_doc)
        for ent in bad["profiles_and_frontiers"]:
            if ent["id"] == "N8EQ3_P4_TIGHT77_OV77_EQ5":
                ent["depends_on"] = ["N8EQ3_P4_ORB16_4445"]
        with self.assertRaises(mod.VerificationError) as ctx:
            mod.verify_manifest(self._write_temp(bad), require_complete=False)
        self.assertIn("cycle", str(ctx.exception).lower())

    def test_proof_dag_self_loop_and_unknown_dep_fails_ci(self) -> None:
        bad_self = copy.deepcopy(self.base_doc)
        bad_self["profiles_and_frontiers"][0]["depends_on"] = [bad_self["profiles_and_frontiers"][0]["id"]]
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad_self), require_complete=False)

        bad_unk = copy.deepcopy(self.base_doc)
        bad_unk["profiles_and_frontiers"][0]["depends_on"] = ["NONEXISTENT_UPSTREAM_NODE"]
        with self.assertRaises(mod.VerificationError):
            mod.verify_manifest(self._write_temp(bad_unk), require_complete=False)

    def test_closed_entry_depending_on_open_entry_fails_ci(self) -> None:
        bad = self._make_leaf_open(self.base_doc)
        for ent in bad["p4_orb3_3277_orbits"]:
            if ent["id"] == "ORB3_3277_r5_13077":
                ent["depends_on"] = ent["depends_on"] + ["ORB3_3277_r5_13069"]
                break
        with self.assertRaises(mod.VerificationError) as ctx:
            mod.verify_manifest(self._write_temp(bad), require_complete=False)
        self.assertIn("open", str(ctx.exception).lower())


if __name__ == "__main__":
    unittest.main()
