# SPDX-License-Identifier: MIT
"""Integrity tests for STRAT-F04365F0EB Modal v6 (veira8897) verified witness logs."""
from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
MAIN_JSON = REPO_ROOT / "data" / "verified_witnesses" / "strat_f04365f0eb_modal_shannon_ramsey_v6_veira.json"
CLOSURE_JSON = REPO_ROOT / "data" / "verified_witnesses" / "strat_f04365f0eb_modal_v6_gap3_axis4_6_2_closure.json"


class TestStratF04365F0EBModalV6VeiraWitnesses(unittest.TestCase):
    def test_01_main_json_sha256_and_kural3(self) -> None:
        self.assertTrue(MAIN_JSON.is_file())
        raw = MAIN_JSON.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)
        sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        sha_file = pathlib.Path(str(MAIN_JSON) + ".sha256")
        self.assertTrue(sha_file.is_file())
        self.assertTrue(sha_file.read_text(encoding="utf-8").startswith(sha))
        doc = json.loads(raw)
        self.assertEqual(doc["package_code"], "STRAT-F04365F0EB")
        self.assertEqual(doc["account"], "veira8897")
        self.assertEqual(doc["currency"], "USD")
        self.assertEqual(doc["net_billed_usd"], 0.0)
        self.assertEqual(doc["shannon_368_status"], "DOGRULANMADI")
        self.assertEqual(doc["ramsey_r3_10_40_status"], "DOGRULANMADI")
        self.assertEqual(doc["workload_0_modal_v6_unittest"]["tests_run"], 6)
        self.assertTrue(doc["workload_0_modal_v6_unittest"]["was_successful"])
        self.assertEqual(doc["workload_1a_shannon_v26_gap3_35_summary"]["infeasible_count"], 34)
        self.assertEqual(doc["workload_1a_shannon_v26_gap3_35_summary"]["pysat_unsat_confirmed"], 5)
        self.assertEqual(doc["workload_1b_shannon_v26_diagonal_14_summary"]["infeasible_count"], 14)
        self.assertEqual(doc["workload_2a_ramsey_unres17_to_deg9_cpsat_summary"]["triples_tested"], 24)
        self.assertEqual(doc["workload_2a_ramsey_unres17_to_deg9_cpsat_summary"]["min_exact_I10_deg_le_9"], 20)

    def test_02_gap3_axis4_6_2_closure_completes_35_of_35(self) -> None:
        self.assertTrue(CLOSURE_JSON.is_file())
        raw = CLOSURE_JSON.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)
        sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        sha_file = pathlib.Path(str(CLOSURE_JSON) + ".sha256")
        self.assertTrue(sha_file.is_file())
        self.assertTrue(sha_file.read_text(encoding="utf-8").startswith(sha))
        doc = json.loads(raw)
        detail = doc["result"]["details"][0]
        self.assertEqual(detail["axis"], 4)
        self.assertEqual(detail["free_layers"], [6, 2])
        self.assertEqual(detail["cpsat_status"], "INFEASIBLE")
        self.assertEqual(detail["pysat_crosscheck"]["engine"], "pysat_cadical195")
        self.assertEqual(detail["pysat_crosscheck"]["status"], "UNSAT")


if __name__ == "__main__":
    unittest.main()
