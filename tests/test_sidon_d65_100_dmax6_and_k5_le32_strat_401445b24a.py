import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def is_sidon_z(A):
    sums = set()
    for i in range(len(A)):
        for j in range(i, len(A)):
            s = A[i] + A[j]
            if s in sums:
                return False
            sums.add(s)
    return True


def is_sidon_mod(A, m):
    if len({x % m for x in A}) < len(A):
        return False
    sums = set()
    for i in range(len(A)):
        for j in range(i, len(A)):
            s = (A[i] + A[j]) % m
            if s in sums:
                return False
            sums.add(s)
    return True


def verify_forcing(D, A):
    return (
        bool(A)
        and A[0] == 0
        and A[-1] == D
        and sorted(set(A)) == list(A)
        and is_sidon_z(A)
        and is_sidon_mod(A, 2 * D + 1)
        and all(not is_sidon_mod(A, m) for m in range(1, 2 * D + 1))
    )


class TestSidonD65To100AndDmax6Strat401445B24A(unittest.TestCase):
    def test_json_witnesses_d65_to_100_and_kmin_37_to_67(self):
        jp = ROOT / "data" / "sidon_d65_100_and_dmax6_cpsat_STRAT-401445B24A.json"
        self.assertTrue(jp.exists(), f"Missing {jp}")
        data = json.loads(jp.read_text(encoding="utf-8"))
        self.assertEqual(data["exact_D_max_6"], 35)
        self.assertEqual(data["dmax6_hits_in_35_to_67"], [35])
        self.assertEqual(data["dmax6_unknown_in_35_to_67"], [])

        w1 = data["witnesses_D65_to_100"]
        self.assertEqual(len(w1), 36)
        for rec in w1:
            self.assertEqual(rec["m_max"], 2 * rec["D"] + 1)
            self.assertTrue(verify_forcing(rec["D"], rec["witness"]), f"Fail D={rec['D']}")

        k6 = data["k6_feasibility_D35_to_67"]
        self.assertEqual(len(k6), 33)
        self.assertTrue(verify_forcing(35, k6[0]["witness"]))
        self.assertEqual(len(k6[0]["witness"]), 6)
        for rec in k6[1:]:
            self.assertEqual(rec["cp_sat_status"], "INFEASIBLE")

        kmin = data["exact_k_min_D37_to_67"]
        self.assertEqual(len(kmin), 31)
        for rec in kmin:
            D = rec["D"]
            expected_k = 7 if D <= 59 else 8
            self.assertEqual(rec["k_min_exact"], expected_k)
            self.assertEqual(len(rec["witness"]), expected_k)
            self.assertTrue(verify_forcing(D, rec["witness"]))

    def test_lean_k5_upper_bound_32_present(self):
        lp = ROOT / "formal" / "SidonModEmbeddingK5UpperBound32.lean"
        self.assertTrue(lp.exists(), f"Missing {lp}")
        txt = lp.read_text(encoding="utf-8")
        self.assertIn("theorem T_main_k5_dmax_le_32", txt)
        self.assertIn("theorem T_cor_k5_no_forcing_ge_33", txt)
        self.assertNotIn("sorry", txt.split("namespace ", 1)[1])


if __name__ == "__main__":
    unittest.main()
