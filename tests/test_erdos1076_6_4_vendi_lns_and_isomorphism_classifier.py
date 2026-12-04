#!/usr/bin/env python3
"""Unittest suite for tools/erdos1076_6_4_vendi_lns_and_isomorphism_classifier.py and Lean file."""
from __future__ import annotations

import os
import pathlib
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))
from tools import erdos1076_6_4_vendi_lns_and_isomorphism_classifier as m


class TestErdos1076SixFourVendiAndIsomorphism(unittest.TestCase):
    def test_n12_two_nonisomorphic_extremal_classes(self) -> None:
        ok1, c1 = m.verify_ks_free_dual(12, m.N12_CLASS1_AUT18, 6, 4)
        ok2, c2 = m.verify_ks_free_dual(12, m.N12_CLASS2_AUT3, 6, 4)
        self.assertTrue(ok1)
        self.assertTrue(ok2)
        self.assertEqual(c1, 21)
        self.assertEqual(c2, 21)

        inv1 = m.structural_invariants(12, m.N12_CLASS1_AUT18)
        inv2 = m.structural_invariants(12, m.N12_CLASS2_AUT3)
        self.assertEqual(inv1["degree_sequence"], (5,) * 9 + (6,) * 3)
        self.assertEqual(inv2["degree_sequence"], (5,) * 9 + (6,) * 3)
        self.assertEqual(inv1["codegree_spectrum"], (12, 45, 9))
        self.assertEqual(inv2["codegree_spectrum"], (6, 57, 3))
        self.assertEqual(inv1["intersection_spectrum"], (84, 117, 9))
        self.assertEqual(inv2["intersection_spectrum"], (78, 129, 3))
        self.assertNotEqual(inv1["codegree_spectrum"], inv2["codegree_spectrum"])

    def test_n12_to_n13_one_vertex_extension_caps_prove_m26_and_6regularity(self) -> None:
        ext1, edges1 = m.exact_max_one_vertex_extension(m.N12_CLASS1_AUT18, 12)
        ext2, edges2 = m.exact_max_one_vertex_extension(m.N12_CLASS2_AUT3, 12)
        self.assertEqual(ext1, 3)
        self.assertEqual(ext2, 4)
        ok1, sz1 = m.verify_ks_free_dual(13, m.N12_CLASS1_AUT18 + [[a, b, 12] for a, b in edges1], 6, 4)
        ok2, sz2 = m.verify_ks_free_dual(13, m.N12_CLASS2_AUT3 + [[a, b, 12] for a, b in edges2], 6, 4)
        self.assertTrue(ok1 and sz1 == 24)
        self.assertTrue(ok2 and sz2 == 25)

    def test_n13_cyclic_26_and_n14_twisted_z6_30_witnesses(self) -> None:
        ok13, c13 = m.verify_ks_free_dual(13, m.N13_Z13_CYCLIC_26, 6, 4)
        self.assertTrue(ok13 and c13 == 26)
        inv13 = m.structural_invariants(13, m.N13_Z13_CYCLIC_26)
        self.assertEqual(inv13["degree_sequence"], (6,) * 13)
        self.assertEqual(inv13["codegree_spectrum"], (13, 52, 13))
        z13_shift = [(i + 1) % 13 for i in range(13)]
        self.assertTrue(m.verify_permutation_automorphism(m.N13_Z13_CYCLIC_26, z13_shift))

        ok14_alg, c14_alg = m.verify_ks_free_dual(14, m.N14_TWISTED_Z6_30, 6, 4)
        ok14_pt, c14_pt = m.verify_ks_free_dual(14, m.N14_PT_30, 6, 4)
        self.assertTrue(ok14_alg and c14_alg == 30)
        self.assertTrue(ok14_pt and c14_pt == 30)
        gen = [1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 13, 12]
        self.assertTrue(m.verify_permutation_automorphism(m.N14_TWISTED_Z6_30, gen))
        inv14_alg = m.structural_invariants(14, m.N14_TWISTED_Z6_30)
        inv14_pt = m.structural_invariants(14, m.N14_PT_30)
        self.assertNotEqual(inv14_alg, inv14_pt)

    def test_vendi_score_and_incumbent_as_ingredient_operator(self) -> None:
        s1 = {(min(u), sorted(u)[1], max(u)) for u in m.N12_CLASS1_AUT18}
        s2 = {(min(u), sorted(u)[1], max(u)) for u in m.N12_CLASS2_AUT3}
        self.assertAlmostEqual(m.vendi_score_jaccard([s1, s1]), 1.0, places=9)
        vs_pair = m.vendi_score_jaccard([s1, s2])
        self.assertGreater(vs_pair, 1.5)
        self.assertLessEqual(vs_pair, 2.0)

        disjoint_a = {(0, 1, 2), (3, 4, 5)}
        disjoint_b = {(6, 7, 8), (9, 10, 11)}
        self.assertAlmostEqual(m.vendi_score_jaccard([disjoint_a, disjoint_b]), 2.0, places=9)

        child = m.incumbent_as_ingredient_repair(12, m.N12_CLASS1_AUT18, m.N12_CLASS2_AUT3, rng_seed=7)
        ok_child, sz_child = m.verify_ks_free_dual(12, child, 6, 4)
        self.assertTrue(ok_child)
        self.assertGreaterEqual(sz_child, 18)

    def test_zero_chr36_hygiene(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "tools/erdos1076_6_4_vendi_lns_and_isomorphism_classifier.py",
            "tests/test_erdos1076_6_4_vendi_lns_and_isomorphism_classifier.py",
            "formal/Erdos1076_6_4_LinkForestAndRegularity.lean",
        ):
            p = root / rel
            if p.is_file():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
