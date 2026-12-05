import importlib.util
import os
import unittest

MOD_PATH = "/home/alp/agent-hub/projects/tools/k3_blg14dea20f_erdos873_coi0_referee.py"
spec = importlib.util.spec_from_file_location("k3_e873_referee", MOD_PATH)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


class TestBLG14DEA20FErdos873COI0Referee(unittest.TestCase):
    def test_lean_source_hygiene_and_sha256(self):
        audit = mod.audit_lean_source(mod.LEAN_PATH)
        self.assertEqual(
            audit["sha256"],
            "dfee0f3b302a1634d4936fe6cff337bdb1638d744d51b82b2f840f73b0701a2f",
        )
        self.assertEqual(audit["forbidden_hits"], {})
        self.assertTrue(audit["has_print_axioms"])
        self.assertTrue(audit["has_target_thm"])
        self.assertTrue(audit["has_abbrev_F"])
        self.assertFalse(audit["uses_decide"])
        self.assertEqual(audit["chr36_count"], 0)

    def test_exhaustive_triples_small(self):
        res = mod.test_exhaustive_triples(40)
        self.assertEqual(res["triples_checked"], 9880)
        self.assertAlmostEqual(res["min_ratio_main"], 1.0, places=6)
        self.assertEqual(res["tight_main_witness"], (1, 2, 3))

    def test_adversarial_sequences(self):
        adv = mod.test_adversarial_sequences()
        self.assertEqual(adv["total_sequence_X_checks"], 48)
        self.assertLess(adv["max_empirical_C"], 5.0)


if __name__ == "__main__":
    unittest.main()
