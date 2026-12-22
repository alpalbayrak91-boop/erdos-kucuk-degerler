#!/usr/bin/env python3
"""Unit test suite for Erdos Problem 827 integer parabola OEIS solver.

Compatible with stdlib unittest discovery:
    python3 -W error::DeprecationWarning -m unittest discover -s tests -v
"""

from __future__ import annotations

import os
import sys
import unittest

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
PARENT_DIR = os.path.dirname(THIS_DIR)
for candidate_dir in (THIS_DIR, PARENT_DIR):
    if candidate_dir not in sys.path:
        sys.path.insert(0, candidate_dir)

import erdos827_parabola_circumradius_oeis05 as e827


EXPECTED_C_PAR_1_TO_30 = [
    2, 4, 8, 16, 32, 64, 128, 248, 496, 992,
    1984, 3872, 7744, 15488, 30976, 59040, 118080, 232576, 454720, 909440,
    1818880, 3637760, 7275520, 14551040, 29102080, 58204160, 114778112,
    216528896, 433057792, 843331584,
]

EXPECTED_M_PAR_1_TO_50 = [
    1, 2, 3, 4, 5, 6, 7, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 25, 26, 27, 28,
    29, 30, 31, 32, 33, 34, 35, 36, 37, 38,
    39, 40, 41, 42, 43, 43, 44, 45, 46, 47,
]

EXPECTED_R_PAR_3_TO_22 = [
    1, 4, 10, 20, 35, 55, 83, 119, 164, 218,
    284, 362, 453, 556, 676, 811, 963, 1134,
    1324, 1534,
]


class TestErdos827ParabolaCircumradius(unittest.TestCase):
    """Fast deterministic unit tests for Erdos Problem 827 on P_m."""

    def test_planar_general_position_vandermonde_and_schur(self) -> None:
        triples, quads = e827.verify_planar_general_position(16)
        self.assertEqual(triples, 16 * 15 * 14 // 6)
        self.assertEqual(quads, 16 * 15 * 14 * 13 // 24)

    def test_circumradius_cancellation_identity(self) -> None:
        for c in range(2, 18):
            for b in range(1, c):
                for a in range(b):
                    num_r2, den_r2 = e827.circumradius_sq_bisector_rational(a, b, c)
                    parc = e827.par_c_invariant(a, b, c)
                    self.assertEqual(4 * num_r2, parc * den_r2)

    def test_four_point_strict_chain(self) -> None:
        for d in range(3, 15):
            for c in range(2, d):
                for b in range(1, c):
                    for a in range(b):
                        r1 = e827.par_c_invariant(a, b, c)
                        r2 = e827.par_c_invariant(a, b, d)
                        r3 = e827.par_c_invariant(a, c, d)
                        r4 = e827.par_c_invariant(b, c, d)
                        self.assertLess(r1, r2)
                        self.assertLess(r2, r3)
                        self.assertLess(r3, r4)

    def test_concrete_threshold_witnesses_and_infinite_family(self) -> None:
        self.assertEqual(e827.par_c_invariant(0, 2, 5), 6500)
        self.assertEqual(e827.par_c_invariant(0, 1, 7), 6500)
        self.assertEqual(e827.par_c_invariant(8, 15, 23), 736747700)
        self.assertEqual(e827.par_c_invariant(4, 17, 26), 736747700)
        self.assertEqual(e827.par_c_invariant(3, 9, 18), 46785700)
        self.assertEqual(e827.par_c_invariant(1, 2, 45), 46785700)
        for t in range(1, 30):
            lhs = e827.par_c_invariant(0, t + 3, t * t + 3 * t + 3)
            rhs = e827.par_c_invariant(0, t + 1, t * t + 4 * t + 6)
            self.assertEqual(lhs, rhs)

    def test_dual_sequences_and_cube_law_refutation(self) -> None:
        r_bis, coll_bis = e827.build_bisector_hypergraph(50)
        r_parc, coll_parc = e827.build_parc_hypergraph(65)
        for m in range(3, 51):
            self.assertEqual(r_bis[m], r_parc[m])
        self.assertEqual(
            [r_parc[m] for m in range(3, 23)],
            EXPECTED_R_PAR_3_TO_22,
        )

        edges_bis = e827.extract_minimal_forbidden_edges(list(coll_bis.values()))
        edges_parc = e827.extract_minimal_forbidden_edges(list(coll_parc.values()))
        self.assertEqual(edges_bis, [e for e in edges_parc if max(e) < 50])

        c_par_30 = e827.compute_c_par_dual(edges_parc, 30)
        self.assertEqual(c_par_30, EXPECTED_C_PAR_1_TO_30)

        m_par_65 = e827.compute_m_par_dual(edges_parc, 65)
        self.assertEqual(m_par_65[:50], EXPECTED_M_PAR_1_TO_50)

        j_par = e827.compute_deficit_jumps(m_par_65)
        self.assertEqual(j_par[:4], [8, 27, 46, 60])

        for m in range(1, 46):
            self.assertEqual(
                m_par_65[m - 1],
                m + 1 - e827.integer_cube_root_floor(m),
            )
        self.assertNotEqual(
            m_par_65[45],
            46 + 1 - e827.integer_cube_root_floor(46),
        )

        pin = e827.audit_origin_pinning_and_family(coll_parc, 65)
        self.assertEqual(pin["shared_sum_pairs"], pin["origin_pinned_pairs"])
        self.assertGreater(pin["shared_sum_pairs"], 0)


if __name__ == "__main__":
    unittest.main()
