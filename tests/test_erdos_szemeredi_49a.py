import unittest
import itertools
from tools.erdos_szemeredi_49a_sunflower_exact import (
    F3_WITNESSES,
    F3_ANTI_WITNESSES,
    G_UNIFORM_WITNESSES,
    F4_WITNESSES,
    EXACT_T3,
    EXACT_M3,
    EXACT_T4,
    EXACT_M4,
    pure_is_antichain,
    pure_count_3_sunflowers,
    pure_verify_product_layer,
    audit_pure_ast,
    verify_all,
)


class TestErdosSzemeredi49a(unittest.TestCase):
    def test_verify_all_witnesses_and_ast(self):
        self.assertTrue(verify_all())

    def test_pure_ast_invariants(self):
        for fn in (pure_is_antichain, pure_count_3_sunflowers, pure_verify_product_layer):
            self.assertTrue(audit_pure_ast(fn))
            self.assertEqual(fn.__code__.co_names, ())

    def test_exact_enumeration_n0_to_n3(self):
        expected_f3 = {0: 1, 1: 2, 2: 3, 3: 5}
        for n in range(4):
            univ = list(range(1 << n))
            total = 0
            max_sz = 0
            max_cnt = 0
            for r in range(len(univ) + 1):
                for fam in itertools.combinations(univ, r):
                    if pure_count_3_sunflowers(fam, 0) == 0:
                        total += 1
                        if r > max_sz:
                            max_sz = r
                            max_cnt = 1
                        elif r == max_sz:
                            max_cnt += 1
            self.assertEqual(total, EXACT_T3[n])
            self.assertEqual(max_sz, expected_f3[n])
            self.assertEqual(max_cnt, EXACT_M3[n])

    def test_pr9071_supermultiplicativity_fails_all_9_pairs(self):
        f = {n: len(w) for n, w in F3_WITNESSES.items()}
        for m in (1, 2, 3):
            for n in (1, 2, 3):
                self.assertLess(f[m + n], f[m] * f[n])

    def test_antichain_product_zero_ambiguity(self):
        res = pure_verify_product_layer(tuple(F3_ANTI_WITNESSES[3]), tuple(F3_WITNESSES[3]), 3, 0)
        self.assertEqual(res, (3, 5, 15, 1, 0, 0))


if __name__ == "__main__":
    unittest.main()
