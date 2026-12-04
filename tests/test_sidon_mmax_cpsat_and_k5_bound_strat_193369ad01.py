"""Unit tests for STRAT-193369AD01 / EYLEM-73811:
- Sharpened Disjoint Wasted-Pair analytical bound: D_max(5) <= 32 (closing D >= 36)
- Exhaustive k=5 scan on D=23..32 (empty) confirming D_max(5) = 22
- Exact CP-SAT verified witnesses for m_max(D) = 2D + 1 across D = 17..64 (48 diameters)
- Exact k_min(D) for D = 1..36 including D_max(4) = 12 ([0, 1, 9, 12]) and non-monotonicity k_min(21) = 6 > 5 = k_min(22)
"""
from __future__ import annotations

import json
import unittest
from pathlib import Path

from tools.sidon_mmax_cpsat_and_k5_bound_verifier import (
    disjoint_waste_analytical_bound,
    exhaustive_k5_scan,
    is_sidon_mod,
    verify_forcing_witness,
    verify_json_file,
)


class TestStrat193369Ad01SidonK5AndMmax(unittest.TestCase):
    def test_sharpened_disjoint_waste_bounds(self) -> None:
        self.assertEqual(disjoint_waste_analytical_bound(3), 4)
        self.assertEqual(disjoint_waste_analytical_bound(4), 13)
        self.assertEqual(disjoint_waste_analytical_bound(5), 32)
        self.assertEqual(disjoint_waste_analytical_bound(6), 67)
        self.assertLess(disjoint_waste_analytical_bound(5), 36)

    def test_dmax4_12_and_dmax5_22_and_empty_23_to_32(self) -> None:
        self.assertTrue(verify_forcing_witness(12, [0, 1, 9, 12]))
        self.assertTrue(verify_forcing_witness(22, [0, 1, 14, 19, 22]))
        self.assertTrue(verify_forcing_witness(22, [0, 3, 8, 21, 22]))
        self.assertEqual(exhaustive_k5_scan(23, 32), {})

    def test_cpsat_json_d17_to_64_and_kmin_nonmonotonicity(self) -> None:
        jp = (
            Path(__file__).resolve().parent.parent
            / "data"
            / "sidon_mmax_d17_to_64_cpsat_verified_STRAT-193369AD01.json"
        )
        summary = verify_json_file(jp)
        self.assertTrue(summary["all_verified"])
        self.assertEqual(summary["witnesses_checked"], 48)
        self.assertEqual(summary["kmin_checked"], 34)
        data = json.loads(jp.read_text(encoding="utf-8"))
        kmin_map = {r["D"]: r.get("k") for r in data["exact_k_min_D1_to_36"]}
        self.assertEqual(kmin_map[12], 4)
        self.assertEqual(kmin_map[21], 6)
        self.assertEqual(kmin_map[22], 5)
        self.assertEqual(kmin_map[35], 6)
        self.assertEqual(kmin_map[36], 7)
        self.assertTrue(is_sidon_mod([0, 1, 13, 20, 53, 59, 61, 64], 129))


if __name__ == "__main__":
    unittest.main()
