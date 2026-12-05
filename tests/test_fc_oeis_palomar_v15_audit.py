"""Unit tests for tools/fc_oeis_palomar_v15_audit.py."""

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from tools import fc_oeis_palomar_v15_audit as mod


class TestFcOeisPalomarV15Audit(unittest.TestCase):
    def test_total_theorem_inventory_matches_22_targets(self) -> None:
        manifest = mod.build_palomar_manifest()
        self.assertEqual(manifest["package_count"], 4)
        self.assertEqual(manifest["total_theorem_count"], 22)
        self.assertEqual(len(mod.PACKAGE_THEOREMS["A189286"]), 1)
        self.assertEqual(len(mod.PACKAGE_THEOREMS["A211420"]), 6)
        self.assertEqual(len(mod.PACKAGE_THEOREMS["A237271"]), 7)
        self.assertEqual(len(mod.PACKAGE_THEOREMS["A211417"]), 8)

    def test_palomar_registration_identity_sha256_spec(self) -> None:
        digest = mod.palomar_registration_identity_sha256(
            "Alpalbayrak91-Boop/FC-OEIS-Palomar",
            "OeisPalomar/A211417/comparator.json",
            project_path="",
        )
        self.assertEqual(len(digest), 64)
        self.assertEqual(
            digest,
            mod.palomar_registration_identity_sha256(
                "alpalbayrak91-boop/fc-oeis-palomar",
                "OeisPalomar/A211417/comparator.json",
                project_path="",
            ),
        )

    def test_a189286_squeeze_bounds_and_initial_values(self) -> None:
        res12 = mod.verify_a189286_squeeze_bounds(max_n=12)
        res25 = mod.verify_a189286_squeeze_bounds(max_n=25)
        self.assertEqual(res12["initial_0_4"], [-1, 40, 696, 23408, 969496])
        self.assertLess(res12["root_at_max_n"], res25["root_at_max_n"])
        self.assertGreater(res25["root_at_max_n"], 51.0)
        self.assertLess(res25["root_at_max_n"], 64.0)

    def test_a211420_divisibility_and_minimal_constants(self) -> None:
        res = mod.verify_a211420_divisibilities(max_n=14)
        self.assertEqual(res["empirical_minimal_K"][0], 1)
        self.assertTrue(35 % res["empirical_minimal_C"]["k=1,r=1"] == 0)

    def test_a237271_symmetric_sigma_and_carmichael_bound(self) -> None:
        res = mod.verify_a237271_suite(max_n=120)
        self.assertGreaterEqual(res["carmichael_values"][561], 3)
        self.assertGreaterEqual(res["carmichael_values"][1729], 3)

    def test_a211417_bala_general_and_padic_boost_supercongruence(self) -> None:
        res = mod.verify_a211417_and_bala_supercongruence(max_n=12)
        self.assertGreaterEqual(res["supercongruence_triples_verified"], 15)
        diff = mod.a211417_a(25) - mod.a211417_a(5)
        self.assertEqual(diff % (5 ** 6), 0)

    def test_zero_currency_symbol_guard(self) -> None:
        src_path = os.path.abspath(mod.__file__)
        with open(src_path, "r", encoding="utf-8") as fh:
            self.assertNotIn(chr(36), fh.read())


if __name__ == "__main__":
    unittest.main()
