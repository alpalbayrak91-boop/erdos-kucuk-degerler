import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

from tools.erdos21_v3_first_dual_residual_pruner import (
    Solver,
    ALL_16_PROFILES_V15_TO_V18,
    compute_vendi_regime_diversity,
    erdos21_v3_first_regime_gate_bps,
    run_cpp_v3_first_profile,
    verify_barat_wanless_b1_and_positive_12edge,
    verify_cadical_v4_completion_on_v3_orbits,
)


class TestErdos21V3FirstDualResidualPruner(unittest.TestCase):
    def test_01_pure_ast_zero_co_names_and_16_profiles(self) -> None:
        self.assertEqual(erdos21_v3_first_regime_gate_bps.__code__.co_names, ())
        self.assertEqual(erdos21_v3_first_regime_gate_bps({"V": 17, "n4": 8})[0], -1)
        regimes = [
            erdos21_v3_first_regime_gate_bps({"V": v, "n4": n4})[0]
            for v, n4 in ALL_16_PROFILES_V15_TO_V18
        ]
        # 8 closed-form (6 in 15..17 + 2 in V=18), 3 V3-first, 5 V4-first:
        self.assertEqual(regimes.count(0), 8)
        self.assertEqual(regimes.count(1), 3)
        self.assertEqual(regimes.count(2), 5)

    def test_02_vendi_diversity_exceeds_target(self) -> None:
        vd = compute_vendi_regime_diversity()
        self.assertEqual(vd["num_profiles"], 16)
        self.assertGreaterEqual(float(vd["vendi_q1"]), 3.0)
        self.assertGreaterEqual(float(vd["vendi_q2"]), 2.5)
        self.assertGreaterEqual(int(vd["effective_rank"]), 6)

    def test_03_non_vacuity_barat_wanless_b1(self) -> None:
        nv = verify_barat_wanless_b1_and_positive_12edge()
        self.assertTrue(nv["b1_tau_eq_5"])
        self.assertEqual(nv["b1_4_transversals"], 0)
        self.assertTrue(nv["sub12_has_4_cover"])

    def test_04_v17_n4_11_cpp_and_cadical_cross_check(self) -> None:
        res = run_cpp_v3_first_profile(17, 11, dump_canon=True)
        orbits = res.pop("orbits")
        self.assertEqual(res["paired_k4_multisets"], 20)
        self.assertEqual(res["surviving_v3_configs"], 43)
        self.assertEqual(res["canonical_v3_orbits"], 36)
        self.assertEqual(res["v4_nodes"], 2626)
        self.assertEqual(res["tau5_solutions"], 0)
        if Solver is not None:
            sat = verify_cadical_v4_completion_on_v3_orbits(2, 4, 11, orbits)
            self.assertEqual(sat["orbits_tested"], 36)
            self.assertTrue(sat["unsat"])
            self.assertEqual(sat["sat_found"], 0)

    def test_05_v17_n4_10_and_n4_9_cpp_v3_first_zero_solutions(self) -> None:
        r10 = run_cpp_v3_first_profile(17, 10, dump_canon=False)
        self.assertEqual(r10["paired_k4_multisets"], 67)
        self.assertEqual(r10["canonical_v3_orbits"], 1833)
        self.assertEqual(r10["v4_nodes"], 120706)
        self.assertEqual(r10["tau5_solutions"], 0)

        r9 = run_cpp_v3_first_profile(17, 9, dump_canon=False)
        self.assertEqual(r9["paired_k4_multisets"], 34)
        self.assertEqual(r9["canonical_v3_orbits"], 9234)
        self.assertEqual(r9["v4_nodes"], 89965)
        self.assertEqual(r9["tau5_solutions"], 0)

    def test_06_symbol_hygiene_zero_ascii36(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "tools/erdos21_v3_first_dual_residual_pruner.py",
            "tests/test_erdos21_v3_first_dual_residual_pruner.py",
            "formal/Erdos21V3FirstRegimeSoundness.lean",
        ):
            txt = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)


if __name__ == "__main__":
    unittest.main()
