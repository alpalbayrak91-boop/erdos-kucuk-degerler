import unittest
from tools.verify_sincreasing_tuples import (
    PR9261_WITNESS_4,
    build_report,
    color4,
    exact_maximal_length,
    is_increasing2,
    seq_prod,
    verify_color4_proper,
)


class TestVerifySIncreasingTuples(unittest.TestCase):
    def test_exact_values_n1_to_4(self):
        expected = {1: 1, 2: 2, 3: 4, 4: 8}
        for n, exp in expected.items():
            val, wit = exact_maximal_length(n)
            self.assertEqual(val, exp)
            self.assertEqual(len(wit), exp)
            self.assertTrue(is_increasing2(wit))

    def test_pr9261_color4_zero_monochromatic_edges(self):
        audit = verify_color4_proper()
        self.assertEqual(audit["triples"], 64)
        self.assertEqual(audit["monochromatic_lt2_edges"], 0)
        self.assertEqual(sum(audit["color_class_sizes"].values()), 64)

    def test_pr9261_witness_and_distinct_colors(self):
        self.assertEqual(len(PR9261_WITNESS_4), 8)
        self.assertTrue(is_increasing2(PR9261_WITNESS_4))
        self.assertEqual(len({color4(u) for u in PR9261_WITNESS_4}), 8)

    def test_lex_product_supermultiplicativity(self):
        w16 = seq_prod(4, PR9261_WITNESS_4, PR9261_WITNESS_4)
        self.assertEqual(len(w16), 64)
        self.assertTrue(is_increasing2(w16))
        self.assertTrue(all(1 <= c <= 16 for u in w16 for c in u))

    def test_build_report(self):
        rep = build_report()
        self.assertEqual(rep["exact_M_1_to_4"]["4"]["M"], 8)
        self.assertEqual(rep["color4_audit"]["monochromatic_lt2_edges"], 0)
        self.assertEqual(rep["product_16_len"], 64)


if __name__ == "__main__":
    unittest.main()
