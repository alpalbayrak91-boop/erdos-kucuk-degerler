import unittest
from tools.konu12_dihedral_dicyclic_sidon import (
    build_op_table,
    dicyclic_inv,
    dicyclic_mul,
    dihedral_inv,
    dihedral_mul,
    is_valid_sidon_bruteforce,
    max_sidon_exact,
)


class TestDihedralDicyclicSidon(unittest.TestCase):
    def test_group_axioms_dihedral_and_dicyclic(self):
        for n in range(1, 9):
            elems = [(a, i) for a in (0, 1) for i in range(n)]
            for x in elems:
                inv = dihedral_inv(n, x)
                self.assertEqual(dihedral_mul(n, x, inv), (0, 0))
                self.assertEqual(dihedral_mul(n, inv, x), (0, 0))
        for m in range(1, 6):
            elems = [(a, i) for a in (0, 1) for i in range(2 * m)]
            for x in elems:
                inv = dicyclic_inv(m, x)
                self.assertEqual(dicyclic_mul(m, x, inv), (0, 0))
                self.assertEqual(dicyclic_mul(m, inv, x), (0, 0))

    def test_exact_dihedral_values_n1_to_13(self):
        expected_z = [2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5]
        expected_d1 = [2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 5]
        expected_d2 = [2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6]
        for n in range(1, 14):
            tz = build_op_table(list(range(2 * n)), lambda a, b, M=2 * n: (a + b) % M)
            az, _ = max_sidon_exact(tz, force_zero=True)
            self.assertEqual(az, expected_z[n - 1])

            d_elems = [(a, i) for a in (0, 1) for i in range(n)]
            t1 = build_op_table(d_elems, lambda x, y, N=n: dihedral_mul(N, x, y))
            t2 = build_op_table(d_elems, lambda x, y, N=n: dihedral_mul(N, x, dihedral_inv(N, y)))
            a1, s1 = max_sidon_exact(t1, force_zero=False)
            a2, _ = max_sidon_exact(t2, force_zero=True)
            self.assertEqual(a1, expected_d1[n - 1])
            self.assertEqual(a2, expected_d2[n - 1])
            self.assertTrue(is_valid_sidon_bruteforce(s1, t2))

    def test_non_monotonicity_of_phi1_dihedral(self):
        # Phi1(D_8) = 4 > Phi1(D_10) = 3 and Phi1(D_16) = 5 > Phi1(D_18) = 4
        for n_even, n_odd, v_even, v_odd in [(4, 5, 4, 3), (8, 9, 5, 4)]:
            de = [(a, i) for a in (0, 1) for i in range(n_even)]
            do = [(a, i) for a in (0, 1) for i in range(n_odd)]
            ae, _ = max_sidon_exact(build_op_table(de, lambda x, y, N=n_even: dihedral_mul(N, x, y)))
            ao, _ = max_sidon_exact(build_op_table(do, lambda x, y, N=n_odd: dihedral_mul(N, x, y)))
            self.assertEqual(ae, v_even)
            self.assertEqual(ao, v_odd)
            self.assertGreater(ae, ao)

    def test_dicyclic_reversal_m3(self):
        # In Dic_3 (order 12), Phi1(Dic_3) = 4 > Phi2(Dic_3) = 3
        q3 = [(a, i) for a in (0, 1) for i in range(6)]
        t1 = build_op_table(q3, lambda x, y: dicyclic_mul(3, x, y))
        t2 = build_op_table(q3, lambda x, y: dicyclic_mul(3, x, dicyclic_inv(3, y)))
        a1, s1 = max_sidon_exact(t1, force_zero=False)
        a2, _ = max_sidon_exact(t2, force_zero=True)
        self.assertEqual(a1, 4)
        self.assertEqual(a2, 3)
        self.assertFalse(is_valid_sidon_bruteforce(s1, t2))

    def test_d36_beats_z36_and_phi1(self):
        # D_36 (n=18) explicit size-7 S2 witness
        d18 = [(a, i) for a in (0, 1) for i in range(18)]
        idx = {e: i for i, e in enumerate(d18)}
        w = [idx[e] for e in [(0, 0), (0, 1), (0, 4), (0, 10), (1, 0), (1, 2), (1, 7)]]
        t1 = build_op_table(d18, lambda x, y: dihedral_mul(18, x, y))
        t2 = build_op_table(d18, lambda x, y: dihedral_mul(18, x, dihedral_inv(18, y)))
        self.assertTrue(is_valid_sidon_bruteforce(w, t2))
        self.assertFalse(is_valid_sidon_bruteforce(w, t1))


if __name__ == "__main__":
    unittest.main()
