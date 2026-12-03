# SPDX-License-Identifier: MIT
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import wang3x3_bc7_independent_checker as mod


class TestWang3x3BC7IndependentChecker(unittest.TestCase):
    def test_subspace_duality_and_orbm_count(self) -> None:
        self.assertTrue(mod.verify_duality(mod.E_240, mod.DUAL_240))
        self.assertTrue(mod.verify_duality(mod.E_241, mod.DUAL_241))
        self.assertTrue(mod.verify_duality(mod.E_399, mod.DUAL_399))
        v = mod.BC7IndependentVerifier()
        self.assertEqual(v.ORBM.bit_count(), 15)

    def test_class399_monotonicity_embedding(self) -> None:
        mono = mod.verify_class399_monotonicity()
        self.assertTrue(mono["valid"])
        self.assertEqual(mono["P_mul_P_inv"], 273)
        self.assertEqual(mono["Q_mul_Q_inv"], 273)

    def test_real_bc7_certificates_and_adversarial_mutation(self) -> None:
        manifest = ROOT / "data" / "wang3x3_classes_240_241_399_bc7_verified_dual_run.json"
        res = mod.verify_dual_run_manifest(manifest)
        self.assertTrue(res["all_verified"])
        for cid in ("240", "241"):
            self.assertEqual(len(res["sample_results"][cid]), 3)
            for item in res["sample_results"][cid]:
                self.assertTrue(item["ok"])
                self.assertTrue(item["bits_match"])
                self.assertTrue(item["nodes_match"])
                self.assertTrue(item["bitflip_rejected"])

    def test_dual_run_cross_parity_and_count_audit(self) -> None:
        manifest = ROOT / "data" / "wang3x3_classes_240_241_399_bc7_verified_dual_run.json"
        data = json.loads(manifest.read_text())
        self.assertEqual(data["count_audit"]["strict_rr_plus_tomar_exact_baseline"], 466)
        self.assertEqual(data["count_audit"]["strict_after_240_241_399"], 469)
        self.assertEqual(
            data["classes"]["240"]["run1_cpsat_bc7"]["independent_bc7_checker"]["verified_certificates"],
            391,
        )
        self.assertEqual(
            data["classes"]["241"]["run1_cpsat_bc7"]["independent_bc7_checker"]["verified_certificates"],
            761,
        )
        self.assertEqual(
            data["classes"]["240"]["run2_pure_python_tsolve4"]["tsolve4"]["unsat_count"],
            391,
        )
        self.assertEqual(
            data["classes"]["241"]["run2_pure_python_tsolve4"]["tsolve4"]["unsat_count"],
            761,
        )
        self.assertTrue(data["classes"]["240"]["cross_run_parity"]["raw_sets_identical"])
        self.assertTrue(data["classes"]["241"]["cross_run_parity"]["raw_sets_identical"])


if __name__ == "__main__":
    unittest.main()
