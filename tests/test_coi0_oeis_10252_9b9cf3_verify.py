"""Unit tests for COI=0 independent referee verification of OEIS-10252-9B9CF3-1 and -2."""
from __future__ import annotations

import sys
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.coi0_OEIS_10252_9B9CF3_verify import (
    A000055_COUNTS,
    CLAIMED_CROWN_4_15,
    CLAIMED_OVERTAKE_4_15,
    JordanTreeCatalog,
    canonical_ahu_tree_signature,
    certify_t15_endpoint_inversion,
    count_crown_and_overtake,
    jacobi_symmetric_eigen_sc,
    half_power_walk_sc,
    prufer_unlabeled_signatures,
)


class TestScCrownUsurpationVerify(unittest.TestCase):
    def test_jordan_vs_prufer_ahu_n4_to_n7(self) -> None:
        cat = JordanTreeCatalog(7)
        for n in range(4, 8):
            j_sigs = {canonical_ahu_tree_signature(n, e) for e in cat.unrooted_trees(n)}
            p_sigs = prufer_unlabeled_signatures(n)
            self.assertEqual(j_sigs, p_sigs)
            self.assertEqual(len(j_sigs), A000055_COUNTS[n])

    def test_jacobi_vs_half_power_walks_agreement(self) -> None:
        cat = JordanTreeCatalog(8)
        for n in range(4, 9):
            for edges in cat.unrooted_trees(n):
                sc_j = jacobi_symmetric_eigen_sc(n, edges)
                _eq, sc_w = half_power_walk_sc(n, edges)
                for x, y in zip(sc_j, sc_w):
                    self.assertAlmostEqual(x, y, places=11)

    def test_sequences_n4_to_n11(self) -> None:
        res = count_crown_and_overtake(max_n=10, jacobi_crosscheck_max_n=7)
        self.assertEqual(res["a_crown"], CLAIMED_CROWN_4_15[:7])
        self.assertEqual(res["a_overtake"], CLAIMED_OVERTAKE_4_15[:7])

    def test_t15_endpoint_inversion_and_n14_sharpness(self) -> None:
        cert = certify_t15_endpoint_inversion()
        self.assertLess(int(cert["t15_tr8"]), 4 ** 8)
        self.assertLess(int(cert["g15_tr8"]), 4 ** 8)
        self.assertGreater(float(cert["lb_sc_T_2_minus_13"]), 0.0033)
        self.assertGreater(float(cert["lb_sc_G_13_minus_2"]), 0.0336)
        self.assertEqual(int(cert["delta_w4_13"]) - int(cert["delta_w4_2"]), 1)
        self.assertGreater(float(cert["lb_t14_sc_12_minus_2"]), 0.03)


if __name__ == "__main__":
    unittest.main()
