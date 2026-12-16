# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-6F146B5D98 (EYLEM-173022 & EYLEM-173021):
Modal 30 USD/month serverless parallel unittest & external drat-trim verifier.
"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
RUNNER_PATH = REPO_ROOT / "tools" / "modal_strat_6f146b5d98_unittest_drat_runner.py"
TESLIM_JSON_PATH = REPO_ROOT / "results" / "strat_6f146b5d98_modal_unittest_drat_teslim.json"
TESLIM_SHA_PATH = REPO_ROOT / "results" / "strat_6f146b5d98_modal_unittest_drat_teslim.json.sha256"
AUDIT_MD_PATH = REPO_ROOT / "denetim" / "STRAT_6F146B5D98_MODAL_UNITTEST_DRAT_RAPORU.md"


def _load_module(mod_name: str, path: pathlib.Path) -> Any:
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load module {mod_name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


class TestModalStrat6f146b5d98UnittestDrat(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.runner = _load_module("modal_strat_6f146b5d98_unittest_drat_runner", RUNNER_PATH)

    def test_kural3_zero_currency_symbol_and_zero_ast_assert(self) -> None:
        py_targets = [RUNNER_PATH, pathlib.Path(__file__).resolve()]
        for pt in py_targets:
            src = pt.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"KURAL-3 chr(36) found in {pt.name}")
            tree = ast.parse(src, filename=str(pt))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {pt.name}")

        for opt_doc in (TESLIM_JSON_PATH, TESLIM_SHA_PATH, AUDIT_MD_PATH):
            if opt_doc.is_file():
                txt = opt_doc.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), txt, f"KURAL-3 chr(36) found in {opt_doc.name}")

    def test_deterministic_shard_partition_conservation(self) -> None:
        mods = [f"test_mod_{i:03d}.py" for i in range(252)]
        shards = self.runner.partition_modules_into_shards(mods, num_shards=16)
        self.assertEqual(len(shards), 16)
        flattened = [m for bucket in shards for m in bucket]
        self.assertEqual(len(flattened), 252)
        self.assertEqual(sorted(flattened), sorted(mods))
        self.assertEqual(len(set(flattened)), 252)
        sizes = [len(b) for b in shards]
        self.assertLessEqual(max(sizes) - min(sizes), 1)
        with self.assertRaises(ValueError):
            self.runner.partition_modules_into_shards(mods, num_shards=0)

    def test_free_tier_budget_guard_30_usd_pool(self) -> None:
        guard_cls = self.runner.FreeTierBudgetGuard
        self.assertIsNotNone(guard_cls)
        guard = guard_cls(
            monthly_pool_usd=30.0,
            safe_cap_usd=28.5,
            daily_alarm_usd=0.50,
            spent_nano_usd=3_543_197_900,
            daily_spent_nano_usd=0,
        )
        est = guard.estimate_shard_nano_usd(2.0, 2.0, 60.0) * 16
        dec_ok = guard.reserve("STRAT-6F146B5D98", est)
        self.assertTrue(dec_ok.admitted)
        self.assertEqual(dec_ok.reason, "ADMITTED_FREE_TIER")
        guard.commit("STRAT-6F146B5D98", est, est // 2)

        dec_daily = guard.check_with_daily(600_000_000)
        self.assertFalse(dec_daily.admitted)
        self.assertEqual(dec_daily.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")

        dec_cap = guard.check_with_daily(26_000_000_000)
        self.assertFalse(dec_cap.admitted)
        self.assertEqual(dec_cap.reason, "BLOCKED_SAFE_CAP_EXCEEDED")

    def test_validate_teslim_report_schema_and_live_artifact(self) -> None:
        synthetic = {
            "paket_kodu": "STRAT-6F146B5D98",
            "hesap": "mahmutmaho3169",
            "model": "Carbon",
            "konu_id": "KONU-4-ONCU-ARGE-VITRIN",
            "modal_app_id": "ap-test12345",
            "modal_image_spec": self.runner.MODAL_IMAGE_SPEC,
            "unittest_summary": {
                "tests_run": 10,
                "passed_count": 9,
                "failed_count": 0,
                "error_count": 0,
                "skipped_count": 1,
                "expected_failure_count": 0,
            },
            "drat_trim_summary": {
                "total_pairs": 7,
                "verified_pairs": 7,
                "eylem173021_cylinder_b2_pairs_total": 7,
                "eylem173021_cylinder_b2_pairs_verified": 7,
            },
            "failed_tests": [],
            "errored_tests": [],
            "skipped_tests": [{"module_file": "test_x.py", "test_id": "t", "reason": "opt"}],
            "cost_protection_audit": {"net_billed_usd": 0.0},
            "alp_bulut_client_metrics": {"alp_bulut_compute_used": False},
        }
        ver = self.runner.validate_teslim_report_schema(synthetic)
        self.assertTrue(ver["valid"])

        bad_currency = dict(synthetic)
        bad_currency["note"] = "cost " + chr(36) + "0"
        with self.assertRaises(ValueError):
            self.runner.validate_teslim_report_schema(bad_currency)

        if TESLIM_JSON_PATH.is_file():
            raw_bytes = TESLIM_JSON_PATH.read_bytes()
            doc = json.loads(raw_bytes.decode("utf-8"))
            live_ver = self.runner.validate_teslim_report_schema(doc)
            self.assertTrue(live_ver["valid"])
            self.assertEqual(doc["paket_kodu"], "STRAT-6F146B5D98")
            self.assertEqual(doc["model"], "Carbon")
            self.assertGreaterEqual(int(doc["unittest_summary"]["discovered_test_files"]), 250)
            self.assertGreaterEqual(int(doc["unittest_summary"]["tests_run"]), 270)
            self.assertEqual(int(doc["unittest_summary"]["cpp_gpp_failures_or_errors"]), 0)
            self.assertEqual(
                int(doc["drat_trim_summary"]["eylem173021_cylinder_b2_pairs_verified"]),
                int(doc["drat_trim_summary"]["eylem173021_cylinder_b2_pairs_total"]),
            )
            self.assertFalse(bool(doc["alp_bulut_client_metrics"]["alp_bulut_compute_used"]))
            self.assertEqual(float(doc["cost_protection_audit"]["net_billed_usd"]), 0.0)
            if TESLIM_SHA_PATH.is_file():
                actual_sha = hashlib.sha256(raw_bytes).hexdigest()
                recorded_sha = TESLIM_SHA_PATH.read_text(encoding="utf-8").strip().split()[0]
                self.assertEqual(actual_sha, recorded_sha)

    def test_external_gpp_and_drat_trim_smoke(self) -> None:
        gpp_bin = shutil.which("g++")
        if gpp_bin is not None:
            with tempfile.TemporaryDirectory(prefix="strat_6f146b5d98_cpp_") as td:
                td_path = pathlib.Path(td)
                cpp_src = td_path / "lrat_rup_audit.cpp"
                bin_out = td_path / "lrat_rup_audit"
                cpp_src.write_text(self.runner.LRAT_CPP_CHECKER_SOURCE, encoding="utf-8")
                cproc = subprocess.run(
                    [gpp_bin, "-O2", "-std=c++17", str(cpp_src), "-o", str(bin_out)],
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                self.assertEqual(cproc.returncode, 0, cproc.stderr)

                cnf_file = td_path / "unsat2.cnf"
                lrat_file = td_path / "unsat2.lrat"
                cnf_file.write_text(
                    "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n",
                    encoding="utf-8",
                )
                lrat_file.write_text(
                    "5 1 0 1 2 0\n6 0 5 3 4 0\n",
                    encoding="utf-8",
                )
                aproc = subprocess.run(
                    [str(bin_out), str(cnf_file), str(lrat_file)],
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                self.assertEqual(aproc.returncode, 0, aproc.stderr)
                ares = json.loads(aproc.stdout.strip())
                self.assertTrue(ares["empty_clause_derived"])
                self.assertTrue(ares["rup_all_steps_valid"])

                drat_bin = shutil.which("drat-trim") or (
                    "/usr/local/bin/drat-trim"
                    if pathlib.Path("/usr/local/bin/drat-trim").is_file()
                    else None
                )
                if drat_bin is not None:
                    drat_file = td_path / "unsat2.drat"
                    emitted_lrat = td_path / "emitted.lrat"
                    drat_file.write_text("1 0\n0\n", encoding="utf-8")
                    dproc = subprocess.run(
                        [drat_bin, str(cnf_file), str(drat_file), "-L", str(emitted_lrat)],
                        capture_output=True,
                        text=True,
                        timeout=30,
                        check=False,
                    )
                    out_all = (dproc.stdout or "") + "\n" + (dproc.stderr or "")
                    self.assertEqual(dproc.returncode, 0, out_all)
                    self.assertIn("s VERIFIED", out_all)
                    self.assertTrue(emitted_lrat.is_file())


if __name__ == "__main__":
    unittest.main()
