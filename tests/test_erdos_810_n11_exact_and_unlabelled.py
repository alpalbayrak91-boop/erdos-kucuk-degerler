import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

from tools.erdos_810_n11_exact_and_unlabelled_verifier import (
    CERT_10_MOBIUS_COMP,
    CERT_10_PRISM_COMP,
    CERT_11_EXACT_34,
    CERT_12_LB_39,
    CERT_13_LB_45,
    CERT_14_LB_51,
    M_810_EXACT_1_TO_11,
    U_810_UNLABELLED_1_TO_11,
    ba_kl_direction_audit,
    clique_number_simple,
    exact_small_values_upto_6,
    verify_n11_m35_exceptional_pigeonhole,
    verify_rainbow_c4_certificate,
)


class TestErdos810N11ExactAndUnlabelled(unittest.TestCase):
    def test_exhaustive_small_values_1_to_6(self) -> None:
        m16, u16 = exact_small_values_upto_6()
        self.assertEqual(tuple(m16), (0, 1, 3, 5, 7, 11))
        self.assertEqual(tuple(u16), (1, 1, 1, 1, 1, 1))
        self.assertEqual(M_810_EXACT_1_TO_11, (0, 1, 3, 5, 7, 11, 14, 17, 23, 30, 34))
        self.assertEqual(U_810_UNLABELLED_1_TO_11, (1, 1, 1, 1, 1, 1, 5, 45, 3, 2, 131))

    def test_n10_mobius_and_prism_switching_twins(self) -> None:
        res_m = verify_rainbow_c4_certificate(10, CERT_10_MOBIUS_COMP)
        res_p = verify_rainbow_c4_certificate(10, CERT_10_PRISM_COMP)
        self.assertEqual(res_m["edges"], 30)
        self.assertEqual(res_p["edges"], 30)
        self.assertEqual(res_m["rainbow_c4_count"], 95)
        self.assertEqual(res_p["rainbow_c4_count"], 95)
        om_m = clique_number_simple(10, [(u, v) for u, v, _ in CERT_10_MOBIUS_COMP])
        om_p = clique_number_simple(10, [(u, v) for u, v, _ in CERT_10_PRISM_COMP])
        self.assertEqual(om_m, 5)
        self.assertEqual(om_p, 4)

    def test_n11_exact_34_witness(self) -> None:
        res11 = verify_rainbow_c4_certificate(11, CERT_11_EXACT_34)
        self.assertEqual(res11["edges"], 34)
        self.assertEqual(res11["rainbow_c4_count"], 110)

    def test_n11_m35_exceptional_pigeonhole_certificates(self) -> None:
        exc = verify_n11_m35_exceptional_pigeonhole()
        self.assertEqual(len(exc), 2)
        self.assertEqual(exc[0]["c4_count"], 130)
        self.assertEqual(exc[1]["c4_count"], 128)
        for item in exc:
            self.assertEqual(item["omega_Q"], 11)
            self.assertEqual(item["indep4_count"], 0)
            self.assertLess(item["pigeonhole_capacity_11_colors"], item["edges"])

    def test_higher_lower_bounds_12_13_14(self) -> None:
        self.assertEqual(verify_rainbow_c4_certificate(12, CERT_12_LB_39)["edges"], 39)
        self.assertEqual(verify_rainbow_c4_certificate(13, CERT_13_LB_45)["edges"], 45)
        self.assertEqual(verify_rainbow_c4_certificate(14, CERT_14_LB_51)["edges"], 51)

    def test_ba_forward_vs_reverse_kl_reversal(self) -> None:
        res = ba_kl_direction_audit(n=200, trials=20)
        self.assertGreater(res["rev_inv_wins"], 15.0)
        self.assertLess(res["fwd_inv_wins"], 6.0)
        self.assertLess(res["fwd_unif_mean"], res["fwd_inv_mean"])


if __name__ == "__main__":
    unittest.main()
