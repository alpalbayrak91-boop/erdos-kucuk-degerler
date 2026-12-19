# SPDX-License-Identifier: MIT
"""Unit tests for FLEX-202612132147-FA9794 COI=0 Prism, Erdos 1203, and Erdos 805 suite."""

from __future__ import annotations

import ast
import unittest
from pathlib import Path

from konu4.coi0_prism_e1203_e805_audit_20261218 import (
    C2_EVEN_K2_20,
    ERDOS_805_L73_N1_15,
    ERDOS_805_U73_N1_15,
    FALSIFIED_FSPORKULUBU9_L73_7_9,
    OEIS_50309_1_KHI_M1_20,
    OEIS_50309_1_NMIN_M1_10,
    OEIS_50309_1_NMIN_M1_20,
    OEIS_50309_1_RMIN_M1_20,
    OEIS_50309_2_KLOC_N3_34,
    QBOTH_EVEN_K2_20,
    QMIN_EVEN_K2_20,
    compute_erdos1203_kloc,
    compute_erdos1203_nmin_dual,
    compute_erdos805_n7_and_n8_exact,
    enumerate_direct_percolation_even,
    enumerate_fibration_bijection_even,
    run_all_verifications,
    terms_sha256_json,
    verify_icosahedral_n11_n12_and_paley13_w14,
)


class TestCoi0PrismE1203E805Audit(unittest.TestCase):
    def test_hygiene_python_and_lean_files(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        targets = [
            Path(__file__),
            repo_root / "konu4" / "coi0_prism_e1203_e805_audit_20261218.py",
            repo_root / "formal" / "Konu4PrismE1203E805Coi0Soundness20261218.lean",
        ]
        forbidden_prefix = "/" + "home" + "/"
        for p in targets:
            self.assertTrue(p.exists(), f"Missing target file: {p.name}")
            src = p.read_text(encoding="utf-8")
            self.assertEqual(src.count(chr(36)), 0, f"Forbidden currency char in {p.name}")
            self.assertEqual(src.count(forbidden_prefix), 0, f"Forbidden host path in {p.name}")
            if p.suffix == ".py":
                tree = ast.parse(src)
                asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
                self.assertEqual(asserts, 0, f"Bare assert found in {p.name}")
            elif p.suffix == ".lean":
                self.assertNotIn("sorry", src.lower().replace("zero sorry", ""))
                self.assertNotIn("native_decide", src.replace("zero native_decide", ""))

    def test_even_prism_mobius_k1_refutation_and_offset2(self) -> None:
        k1 = enumerate_direct_percolation_even(1)
        self.assertEqual(k1["c2_y"], 2)
        self.assertEqual(k1["c2_m"], 6)
        self.assertEqual(k1["q_both"], 2)
        self.assertNotEqual(k1["c2_y"], 5)
        self.assertNotEqual(k1["q_both"], 4)

        for k in (2, 3):
            direct = enumerate_direct_percolation_even(k)
            self.assertEqual(direct["below_y"], 0)
            self.assertEqual(direct["below_m"], 0)
            self.assertEqual(direct["c2_y"], C2_EVEN_K2_20[k - 2])
            self.assertEqual(direct["c2_m"], C2_EVEN_K2_20[k - 2])
            self.assertEqual(direct["q_both"], QBOTH_EVEN_K2_20[k - 2])

        for k in range(2, 6):
            fib = enumerate_fibration_bijection_even(k)
            self.assertEqual(fib["c2_y"], C2_EVEN_K2_20[k - 2])
            self.assertEqual(fib["q_both"], QBOTH_EVEN_K2_20[k - 2])
            self.assertEqual(fib["q_min"], QMIN_EVEN_K2_20[k - 2])

    def test_erdos1203_sha256_and_m20_kloc120_extensions(self) -> None:
        self.assertEqual(
            terms_sha256_json(OEIS_50309_1_NMIN_M1_10),
            "deee593ea608e61da720df726096643c3089db59b5bbab7e424f8030575b08a3",
        )
        self.assertEqual(
            terms_sha256_json(OEIS_50309_2_KLOC_N3_34),
            "1bb0135258e7182fc271c726237b5bba9645d7d00f22329a571ef26036086e5c",
        )
        res = compute_erdos1203_nmin_dual(20)
        self.assertEqual(res["n_min"], OEIS_50309_1_NMIN_M1_20)
        self.assertEqual(res["r_min"], OEIS_50309_1_RMIN_M1_20)
        self.assertEqual(res["k_hi"], OEIS_50309_1_KHI_M1_20)

        kloc, min_gap = compute_erdos1203_kloc(120)
        self.assertEqual(kloc[:32], OEIS_50309_2_KLOC_N3_34)
        self.assertEqual(kloc[17 - 3], 13)
        self.assertEqual(kloc[104 - 3], 16)
        self.assertEqual(kloc[105 - 3], 105)
        self.assertGreater(min_gap, 5e-5)

    def test_erdos805_n7_n8_refutation_and_exact_strata(self) -> None:
        r78 = compute_erdos805_n7_and_n8_exact()
        self.assertEqual(r78["a000088_7"], 1044)
        self.assertEqual(r78["a006785_7"], 107)
        self.assertEqual(r78["u73_7"], 830)
        self.assertEqual(r78["a006786_7"], 133501)
        self.assertEqual(r78["l73_7"], 1830150)
        self.assertGreater(FALSIFIED_FSPORKULUBU9_L73_7_9[7], 1 << 21)

        self.assertEqual(r78["tot_n0"], 4682270)
        self.assertEqual(r78["tot_n1"], 4236771)
        self.assertEqual(r78["tot_nstar"], 3720990)
        self.assertEqual(r78["tot_nother"], 4448097)
        self.assertEqual(r78["bad_k_8"], 66449062)
        self.assertEqual(r78["l73_8"], 135537332)
        self.assertNotEqual(r78["l73_8"], FALSIFIED_FSPORKULUBU9_L73_7_9[8])
        self.assertEqual(ERDOS_805_L73_N1_15[8], 2102523752)
        self.assertNotEqual(ERDOS_805_L73_N1_15[8], FALSIFIED_FSPORKULUBU9_L73_7_9[9])

    def test_erdos805_icosahedral_n11_n12_and_paley13_w14(self) -> None:
        hi = verify_icosahedral_n11_n12_and_paley13_w14()
        self.assertEqual(len(hi["n12_orbits"]), 8)
        self.assertEqual(sum(hi["n12_orbits"]), 64)
        self.assertEqual(hi["l73_12"], 255467520)
        self.assertEqual(len(hi["n11_orbits"]), 8)
        self.assertEqual(sum(hi["n11_orbits"]), 32)
        self.assertEqual(hi["l73_11"], 127733760)
        self.assertEqual(hi["paley13_bad_7subsets"], 78)
        self.assertEqual(hi["paley13_bad_8subsets"], 0)
        self.assertEqual(hi["w14_bad_7subsets"], 196)
        self.assertEqual(hi["w14_bad_8subsets"], 0)
        self.assertEqual(sum(ERDOS_805_U73_N1_15), 14312)
        self.assertEqual(sum(ERDOS_805_L73_N1_15), 2688773794)

    def test_full_runner(self) -> None:
        rep = run_all_verifications()
        self.assertEqual(rep["status"], "COI0_PRISM_E1203_E805_ALL_PASSED")


if __name__ == "__main__":
    unittest.main()
