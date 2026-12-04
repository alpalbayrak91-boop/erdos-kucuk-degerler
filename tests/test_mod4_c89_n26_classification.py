"""Stdlib-only unit tests for STRAT-234E94B0E9 mod-4 c in {8,9} n>=26 classification & witnesses."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.mod4_c89_n26_classifier_verifier import (
    DEFAULT_WITNESS_JSON,
    KNOWN_9_LOBES,
    decode_graph6,
    exact_girth,
    has_0_mod_4_cycle,
    is_2_connected,
    verify_witness_json,
)


class TestMod4C89N26Classification(unittest.TestCase):
    def test_witness_json_sha256_and_all_138_n26_graphs(self) -> None:
        res = verify_witness_json(DEFAULT_WITNESS_JSON)
        self.assertTrue(res["verified"])
        self.assertTrue(res["payload_sha256_ok"])
        self.assertTrue(res["known_9_lobes_ok"])
        self.assertTrue(res["n26_138_witnesses_ok"])
        self.assertEqual(res["n26_count"], 138)
        self.assertEqual(res["n31_total"], 1794)
        self.assertEqual(res["n33_total"], 1044)

    def test_known_9_lobes_girth_2conn_and_algebra(self) -> None:
        self.assertEqual(len(KNOWN_9_LOBES), 9)
        for name, g6 in KNOWN_9_LOBES:
            n, adj = decode_graph6(g6)
            e = sum(len(a) for a in adj) // 2
            c_val = 10 * n - 7 * e
            mu_val = 7 * n - 5 * e
            self.assertIn(c_val, (7, 8, 9), msg=name)
            self.assertGreaterEqual(mu_val, 4, msg=name)
            self.assertEqual(5 * c_val - 7 * mu_val, n, msg=name)
            self.assertEqual(exact_girth(n, adj), 3, msg=name)
            self.assertTrue(is_2_connected(n, adj), msg=name)
            self.assertFalse(has_0_mod_4_cycle(n, adj), msg=name)

    def test_n_ge_26_c89_mu_impossibility_arithmetic(self) -> None:
        for c_val in (8, 9):
            for n in range(26, 200):
                if (10 * n - c_val) % 7 == 0:
                    e = (10 * n - c_val) // 7
                    mu_val = 7 * n - 5 * e
                    self.assertLessEqual(mu_val, 2)


if __name__ == "__main__":
    unittest.main()
