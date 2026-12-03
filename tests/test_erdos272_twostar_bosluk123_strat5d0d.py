import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_PATH = ROOT / "data" / "erdos272_twostar_bosluk123_n11_and_hgap3_audit.json"


def is_ap(seq):
    if len(seq) <= 2:
        return True
    s = sorted(seq)
    d = s[1] - s[0]
    return all(s[i] - s[i - 1] == d for i in range(2, len(s)))


def is_3ap(a, b, c):
    s = sorted((a, b, c))
    return s[1] - s[0] == s[2] - s[1]


def in_G(a, b, w):
    return w == 2 * a - b or w == 2 * b - a or ((a + b) % 2 == 0 and w == (a + b) // 2)


def is_spanned(A, a, b, w):
    D = b - a
    lo, hi = min(a, b, w), max(a, b, w)
    for d in range(1, D + 1):
        if D % d == 0 and (w - a) % d == 0:
            if all(x in A for x in range(lo, hi + 1, d)):
                return True
    return False


class TestErdos272TwoStarBosluk123Strat5d0d(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(DATA_PATH.read_text(encoding="utf-8"))

    def test_01_bosluk1_witnesses_valid_C_star(self):
        b1 = self.data["bosluk1_exact_max_n4_to_n14"]
        self.assertEqual(b1["max_C_star_ab"], [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4])
        self.assertEqual(b1["max_C_star_ab_prime_D"], [0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2])
        cases = [b1["n13_n14_witness"]] + b1["divisor_pair_witnesses"]
        for case in cases:
            N = case["N"]
            a, b = case["pair"]
            sets = [set(s) for s in case["sets"]]
            self.assertEqual(len(sets), len({frozenset(s) for s in sets}))
            for A in sets:
                self.assertTrue(all(1 <= x <= N for x in A))
                self.assertIn(a, A)
                self.assertIn(b, A)
                self.assertGreaterEqual(len(A), 4)
                self.assertFalse(is_ap(A))
                for w in A:
                    if w != a and w != b and not in_G(a, b, w):
                        self.assertTrue(is_spanned(A, a, b, w))
            for i in range(len(sets)):
                for j in range(i + 1, len(sets)):
                    inter = sets[i] & sets[j]
                    self.assertGreaterEqual(len(inter), 2)
                    self.assertTrue(is_ap(inter))

    def test_02_bosluk3_hgap3_counterexamples(self):
        ces = self.data["bosluk3_hgap3_counterexamples"]
        self.assertEqual(len(ces), 3)
        for ce in ces:
            N = ce["N"]
            x, y = ce["pair"]
            F_xy = [set(s) for s in ce["F_xy"]]
            F_x = [set(s) for s in ce["F_x"]]
            F_y = [set(s) for s in ce["F_y"]]
            F = F_xy + F_x + F_y
            self.assertEqual(len(F), len({frozenset(s) for s in F}))
            self.assertIn({x, y}, F_xy)
            self.assertGreaterEqual(len(F_x), 1)
            self.assertGreaterEqual(len(F_y), 1)
            self.assertIn(set(range(1, N + 1)) - {x}, F_y)
            common = set(range(1, N + 1))
            for A in F:
                common &= A
            self.assertEqual(len(common), 0)
            for i in range(len(F)):
                for j in range(i + 1, len(F)):
                    inter = F[i] & F[j]
                    self.assertGreaterEqual(len(inter), 1)
                    self.assertTrue(is_ap(inter))
            if ce["T_y_empty"]:
                for B in F_y:
                    self.assertNotEqual(len(B), 3)
            U = [u for u in range(1, N + 1) if u != x and u != y]
            inter_y = set(U)
            Q_Fy = set()
            for B in F_y:
                inter_y &= B
                miss = [u for u in U if u not in B]
                for i in range(len(miss)):
                    for j in range(i + 1, len(miss)):
                        u1, u2 = sorted((miss[i], miss[j]))
                        Q_Fy.add((u1, u2))
            m_y = len(U) - len(inter_y)
            Z = [A for A in F_xy + F_x if len(A) >= 4]
            K_x = set()
            for A in Z:
                pts = sorted(A - {x})
                for i in range(len(pts)):
                    for j in range(i + 1, len(pts)):
                        if not is_3ap(x, pts[i], pts[j]):
                            K_x.add((pts[i], pts[j]))
            Q_diff = Q_Fy - K_x
            self.assertEqual(m_y, ce["m_y"])
            self.assertEqual(len(Q_diff), ce["Q_Fy_minus_K_x_size"])
            self.assertEqual(len(F_y), ce["lhs_Fy"])
            self.assertGreater(len(F_y), 1 + m_y + len(Q_diff))

    def test_03_global_twostar_n7_to_n11_metadata(self):
        bb = self.data["global_twostar_exact_bb_n7_to_n11"]
        for k in ["7", "8", "9", "10", "11"]:
            self.assertIn(k, bb)
            self.assertFalse(bb[k]["counterexample"])
        self.assertEqual(bb["11"]["symmetry_pairs"], 30)
        self.assertEqual(bb["11"]["C_N_2_plus_1"], 56)


if __name__ == "__main__":
    unittest.main()
