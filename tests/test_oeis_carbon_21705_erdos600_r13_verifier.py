#!/usr/bin/env python3
"""Unit tests for clean-room Carbon referee verifier of OEIS-21705-EB66F1-1 and e(n, 13) n=3..24."""
from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import oeis_carbon_21705_erdos600_r13_verifier as mod  # noqa: E402


class TestOeisCarbon21705Erdos600R13Verifier(unittest.TestCase):
    def test_exact_19_terms_and_sha256_match_candidate(self) -> None:
        audit = mod.run_full_audit()
        self.assertEqual(
            audit["verified_n3_21"],
            [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 99, 113, 121, 136, 145, 161, 171],
        )
        self.assertEqual(
            audit["verified_n3_21_sha256"],
            "86d070fc89b27523daa0d79a2d4606b7d9eb14a296b9d362a9535550c6e89371",
        )
        self.assertEqual(audit["offset"], 3)

    def test_extended_22_terms_n3_to_24_including_e22_13_eq_183(self) -> None:
        rows = mod.compute_exact_e_n_13_table(max_n=24)
        by_n = {r["n"]: r for r in rows}
        self.assertEqual(by_n[21]["e_n_13"], 171)
        self.assertEqual(by_n[21]["m_star"], 40)
        self.assertEqual(by_n[22]["e_n_13"], 183)
        self.assertEqual(by_n[22]["m_star"], 49)
        self.assertEqual(by_n[23]["e_n_13"], 199)
        self.assertEqual(by_n[23]["m_star"], 55)
        self.assertEqual(by_n[24]["e_n_13"], 217)
        self.assertEqual(by_n[24]["m_star"], 60)

    def test_both_nonisomorphic_n22_witnesses_refute_stale_182(self) -> None:
        w1 = mod.verify_witness_graph_g(22, 13, mod.build_extremal_complement_r13(22))
        w2 = mod.verify_witness_graph_g(22, 13, mod.build_alt_n22_v4_3333_complement())
        self.assertEqual(w1["g_edges"], 182)
        self.assertEqual(w2["g_edges"], 182)
        self.assertEqual(w1["implied_e_lower_bound"], 183)
        self.assertEqual(w2["implied_e_lower_bound"], 183)

    def test_fail_closed_live_oeis_json_handler(self) -> None:
        r_clean = mod.full_sequence_live_oeis_json_check(
            mod.CLAIMED_TERMS_N3_21,
            fetcher=lambda _u, _t: (200, "application/json; charset=utf-8", "null"),
        )
        self.assertTrue(r_clean["dogrulandi"])
        self.assertTrue(r_clean["temiz"])
        self.assertEqual(r_clean["eslesme_sayisi"], 0)

        r_html = mod.full_sequence_live_oeis_json_check(
            mod.CLAIMED_TERMS_N3_21,
            fetcher=lambda _u, _t: (200, "text/html", "<html>challenge</html>"),
        )
        self.assertFalse(r_html["dogrulandi"])
        self.assertIsNone(r_html["eslesme_sayisi"])

        r_403 = mod.full_sequence_live_oeis_json_check(
            mod.CLAIMED_TERMS_N3_21,
            fetcher=lambda _u, _t: (403, "text/html", "Forbidden"),
        )
        self.assertFalse(r_403["dogrulandi"])
        self.assertEqual(r_403["http_status"], 403)

    def test_no_bare_assert_in_verifier_module(self) -> None:
        src = pathlib.Path(mod.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

    def test_oeis_taslaklari_aday20_and_aday21_repaired(self) -> None:
        draft_path = ROOT / "OEIS_TASLAKLARI.md"
        if draft_path.exists():
            txt = draft_path.read_text(encoding="utf-8")
            self.assertIn(
                "%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,99,113,121,136,145,161,171,183,199,217",
                txt,
            )
            self.assertIn(
                "%S A000000 37,46,61,76,86,98,113,129,151,166,183,202",
                txt,
            )


if __name__ == "__main__":
    unittest.main()
