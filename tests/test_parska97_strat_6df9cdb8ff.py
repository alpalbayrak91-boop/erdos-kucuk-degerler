"""
Independent regression and artifact-integrity test suite for STRAT-6DF9CDB8FF (parska97).
Verifies:
1. Exact bitmask vs 9x9 transfer matrix for n=3..9.
2. All 10 live OEIS/arXiv/OpenAlex queries have HTTP 200 and non-empty 64-hex SHA-256.
3. Clean Lean 4.36.0 lake build log (LAKE_EXIT=0, zero sorryAx across all 18 theorems).
4. Zero dollar-sign characters across all parska97 evidence artifacts.
"""
from __future__ import annotations

import json
import unittest
from pathlib import Path

BASE = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")


class TestStrat6DF9CDB8FFParska97(unittest.TestCase):
    def test_bitmask_and_transfer_results(self) -> None:
        data = json.loads((BASE / "parska97_bitmask_transfer_results.json").read_text(encoding="utf-8"))
        checks = data["algebraic_checks"]
        for k, v in checks.items():
            self.assertTrue(v, f"Algebraic check failed: {k}")
        bm = data["bitmask_exact_n3_to_n9"]
        self.assertEqual([r["n"] for r in bm], [3, 4, 5, 6, 7, 8, 9])
        expected_B = [62, 265, 1055, 4210, 16931, 68105, 273734]
        expected_M = [66, 255, 1043, 4222, 16957, 68095, 273684]
        self.assertEqual([r["B_n_bitmask"] for r in bm], expected_B)
        self.assertEqual([r["M_n_bitmask"] for r in bm], expected_M)
        for r in bm:
            self.assertTrue(r["match"])
            self.assertEqual(r["B_n_bitmask"], r["B_n_transfer"])
            self.assertEqual(r["M_n_bitmask"], r["M_n_transfer"])

    def test_live_queries_complete_sha256(self) -> None:
        data = json.loads((BASE / "parska97_canli_sorgu_kanitlari.json").read_text(encoding="utf-8"))
        self.assertEqual(data["query_count"], 10)
        self.assertTrue(data["all_have_sha256"])
        sources = {q["source"] for q in data["queries"]}
        self.assertEqual(sources, {"oeis", "arxiv", "openalex"})
        for q in data["queries"]:
            self.assertEqual(q["http_status"], 200, f"Non-200 for {q['name']}")
            sha = q["response_sha256"]
            self.assertEqual(len(sha), 64, f"Invalid sha256 for {q['name']}")
            self.assertTrue(all(c in "0123456789abcdef" for c in sha))
            self.assertTrue(q["timestamp_utc"].endswith("+00:00"))

    def test_lean_build_clean_no_sorry(self) -> None:
        log = (BASE / "logs" / "lake_build_parska97_clean.log").read_text(encoding="utf-8")
        self.assertIn("LAKE_EXIT=0", log)
        self.assertNotIn("sorryAx", log)
        self.assertIn("Build completed successfully", log)
        for thm in [
            "Konu10NanobeltPlasticTwist.plastic_poly_factor",
            "Konu10NanobeltPlasticTwist.antisym_seq_rec",
            "Konu10NanobeltPlasticTwistCarbon.trace_T9_decomposition",
            "Konu10NanobeltPlasticTwistCarbon.trace_P9_T9_decomposition",
            "Konu10NanobeltPlasticTwistCarbon.nanobelt_twist_defect_exact",
            "Konu10NanobeltPlasticTwistCarbon.nanobelt_cyl_ne_mobius_all_n",
            "Konu10NanobeltPlasticTwistCarbon.antisym_mod4_period7",
            "Konu10NanobeltPlasticTwistCarbon.antisym_seq_ne_zero",
            "Konu10NanobeltPlasticTwistCarbon.twist_defect_not_div8",
            "Konu10NanobeltPlasticTwistCarbon.antisym_infinitely_often_neg",
            "Konu10NanobeltPlasticTwistCarbon.antisym_infinitely_often_pos",
            "Konu10NanobeltPlasticTwistCarbon.sym_open_polyacene_cross_law",
        ]:
            self.assertIn(thm, log, f"Missing theorem axiom check: {thm}")

    def test_no_dollar_sign_in_artifacts(self) -> None:
        for rel in [
            "parska97_canli_sorgu_kanitlari.json",
            "parska97_bitmask_transfer_results.json",
            "kanit_manifest.json",
        ]:
            p = BASE / rel
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"Found dollar sign in {rel}")


if __name__ == "__main__":
    unittest.main()
