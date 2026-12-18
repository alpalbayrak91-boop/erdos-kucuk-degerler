#!/usr/bin/env python3
"""Independent verification tests for STRAT-12CA305203 Modal v11 witnesses in erdos-kucuk-degerler."""
from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

ERDOS_ROOT = pathlib.Path(__file__).resolve().parent.parent


class TestStrat12ca305203ErdosWitnesses(unittest.TestCase):
    def test_01_verified_witness_json_and_sha256(self) -> None:
        wit_json = ERDOS_ROOT / "data" / "verified_witnesses" / "strat_12ca305203_gugilokan7_modal_shannon_ramsey_v11.json"
        wit_sha = ERDOS_ROOT / "data" / "verified_witnesses" / "strat_12ca305203_gugilokan7_modal_shannon_ramsey_v11.json.sha256"
        self.assertTrue(wit_json.is_file())
        self.assertTrue(wit_sha.is_file())
        raw = wit_json.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        self.assertEqual(wit_sha.read_text(encoding="utf-8").split()[0], sha)
        self.assertNotIn(chr(36), raw.decode("utf-8"))

        data = json.loads(raw.decode("utf-8"))
        self.assertEqual(data["package_code"], "STRAT-12CA305203")
        self.assertEqual(data["status"], "OK_MODAL_LIVE")
        self.assertEqual(data["net_billed_usd"], 0.0)
        self.assertTrue(data["cost_protection_audit"]["budget_guard_report"]["hard_limit_enforced"])
        self.assertLessEqual(data["cost_protection_audit"]["budget_guard_report"]["spent_usd"], 28.5)

        for r in data["workload_1a_shannon_quotient_clique_c5_cpsat"]["results"]:
            self.assertTrue(r["verified_valid"])
            self.assertEqual(r["verified_conflicts"], 0)

        for grp in data["workload_1b_shannon_3res_oblique_lns"]["results"]:
            for sl in grp["slices"]:
                if sl["pysat_crosscheck"]:
                    self.assertEqual(sl["pysat_crosscheck"]["cadical195"]["status"], sl["pysat_crosscheck"]["glucose42"]["status"])

    def test_02_unverified_targets_separated(self) -> None:
        unver_json = ERDOS_ROOT / "unverified" / "STRAT-12CA305203" / "strat_12ca305203_gugilokan7_unverified_targets.json"
        unver_sha = ERDOS_ROOT / "unverified" / "STRAT-12CA305203" / "strat_12ca305203_gugilokan7_unverified_targets.json.sha256"
        self.assertTrue(unver_json.is_file())
        self.assertTrue(unver_sha.is_file())
        raw = unver_json.read_bytes()
        self.assertEqual(unver_sha.read_text(encoding="utf-8").split()[0], hashlib.sha256(raw).hexdigest())
        self.assertNotIn(chr(36), raw.decode("utf-8"))
        data = json.loads(raw.decode("utf-8"))
        self.assertEqual(data["package_code"], "STRAT-12CA305203")
        self.assertIn("Shannon_C7_5_ge_368", data["open_global_targets"])
        self.assertIn("Ramsey_R3_10_40_I10_eq_0", data["open_global_targets"])


if __name__ == "__main__":
    unittest.main()
