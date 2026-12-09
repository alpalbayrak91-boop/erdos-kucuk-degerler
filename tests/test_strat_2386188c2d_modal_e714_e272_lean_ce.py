# SPDX-License-Identifier: MIT
"""Standalone unit tests for STRAT-2386188C2D (EYLEM-148145) in erdos-kucuk-degerler."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import strat_2386188c2d_modal_e714_e272_lean_ce_runner as verifier

WITNESS_PATH = REPO_ROOT / "data" / "verified_witnesses" / "strat_2386188c2d_modal_e714_e272_lean_ce_witnesses.json"
LEAN_PATH = REPO_ROOT / "formal" / "Strat2386188c2dModalParallelSoundness.lean"


class TestStrat2386188c2dWitnessesAndLean(unittest.TestCase):
    def test_zero_currency_symbols_and_zero_modal_spend(self) -> None:
        for p in (WITNESS_PATH, LEAN_PATH, TOOLS_DIR / "strat_2386188c2d_modal_e714_e272_lean_ce_runner.py"):
            raw = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw)
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["package_code"], "STRAT-2386188C2D")
        self.assertEqual(data["cost_and_budget_proof"]["currency"], "USD")
        self.assertEqual(data["cost_and_budget_proof"]["modal_actual_spent_usd"], 0.0)
        self.assertEqual(data["cost_and_budget_proof"]["net_billed_usd"], 0.0)
        self.assertEqual(data["alp_bulut_host_search_cpu_sec"], 0.0)

    def test_independent_reverification_of_erdos714_witnesses(self) -> None:
        res = verifier.verify_witness_bundle(WITNESS_PATH)
        self.assertTrue(res["verified"])
        self.assertEqual(res["double9_edges_35_38"], [198, 206, 214, 223])
        self.assertEqual(res["z41_multi_apex_edges_83_85"], [672, 688, 704])

    def test_erdos272_bosluk2_nonvacuous_and_l3_counterexamples(self) -> None:
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        b2 = data["summary"]["erdos272_bosluk2_nonvacuous_by_N"]
        self.assertEqual(b2["13"]["exact_max_G"], 77)
        self.assertEqual(b2["14"]["exact_max_G"], 90)
        self.assertEqual(b2["15"]["exact_max_G"], 104)
        self.assertTrue(all(b2[k]["tight_match"] and b2[k]["violations_found"] == 0 for k in ("13", "14", "15")))

        l3_ces = data["erdos272_witnesses"]["hedefler_l3_hypothesis_drop_counterexamples"]
        self.assertEqual(len(l3_ces), 3)
        self.assertEqual(l3_ces[0]["G_card"], 4)
        self.assertGreater(l3_ces[0]["G_card"], l3_ces[0]["choose_3_2"])

    def test_lean436_soundness_file_passes_inv08_to_inv13_audit(self) -> None:
        lean_text = LEAN_PATH.read_text(encoding="utf-8")
        aud = verifier.audit_lean436_snippet(lean_text)
        self.assertFalse(aud["flagged"])
        self.assertEqual(aud["invariants_triggered"], [])


if __name__ == "__main__":
    unittest.main()
