"""Unit tests for KONU-4 Coprime-Order Vendi AST Operator & Erdos #770/#828/#945/#311."""
from __future__ import annotations

from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.erdos_770_828_945_21_vendi_ast_operator import (
    CHORD_PAIRS,
    CYCLIC_RING_PAIRS,
    VENDI_HEDEF,
    audit_pure_ast_operator,
    compute_vendi_scores,
    discrete_cross_difference,
    erdos_311_delta_lcm_numerator,
    erdos_770_h,
    erdos_770_odd_records,
    erdos_945_F_sequence,
    euler_totient,
    is_pow2_pos_mul_pow3,
    is_prime_int,
    jacobi_symmetric_eigenvalues,
    k4_coprime_order_vendi_gate_bps,
    run_vendi_portfolio_benchmark,
)


class TestKonu4CoprimeVendiAstOperator(unittest.TestCase):
    def test_01_zero_ascii36_hygiene_across_deliverables(self) -> None:
        paths = [
            REPO_ROOT / "tools" / "erdos_770_828_945_21_vendi_ast_operator.py",
            REPO_ROOT / "tests" / "test_erdos_770_828_945_21_vendi_ast_operator.py",
            REPO_ROOT / "formal" / "Erdos770PrimeHEqAddOneProof.lean",
            REPO_ROOT / "formal" / "Erdos828PhiDvdSelfProof.lean",
            REPO_ROOT / "formal" / "Erdos945EquivalenceProof.lean",
        ]
        for p in paths:
            self.assertTrue(p.is_file(), f"Missing file: {p}")
            self.assertEqual(p.read_bytes().count(36), 0, f"ASCII 36 found in {p}")

    def test_02_pure_ast_gate_co_names_and_bytecode(self) -> None:
        rep = audit_pure_ast_operator(k4_coprime_order_vendi_gate_bps)
        self.assertEqual(rep.co_names, ())
        self.assertEqual(rep.forbidden_ast_nodes, ())
        self.assertEqual(rep.forbidden_opcodes, ())
        self.assertTrue(rep.has_is_op_bool_guard)
        self.assertTrue(rep.is_compliant)

    def test_03_pure_ast_gate_fail_closed_codes(self) -> None:
        self.assertEqual(k4_coprime_order_vendi_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(k4_coprime_order_vendi_gate_bps(80, False, 80, 80, 80), -35000)
        self.assertEqual(k4_coprime_order_vendi_gate_bps(-1, 80, 80, 80, 80), -31000)
        self.assertEqual(k4_coprime_order_vendi_gate_bps(80, 101, 80, 80, 80), -31000)
        self.assertEqual(k4_coprime_order_vendi_gate_bps(59, 80, 80, 80, 80), -28000)
        self.assertEqual(k4_coprime_order_vendi_gate_bps(60, 60, 60, 60, 60), 180)
        self.assertEqual(k4_coprime_order_vendi_gate_bps(80, 80, 80, 80, 80), 13840)

    def test_04_pure_ast_gate_5000_pbt_monotonicity_and_supermodularity(self) -> None:
        rng = random.Random(20261201)
        for _ in range(5000):
            pt = tuple(rng.randint(60, 98) for _ in range(5))
            base = k4_coprime_order_vendi_gate_bps(*pt)
            self.assertGreater(base, 0)
            idx = rng.randrange(5)
            bumped = list(pt)
            bumped[idx] += 1
            self.assertGreater(k4_coprime_order_vendi_gate_bps(*bumped), base)
            ri, rj = CYCLIC_RING_PAIRS[idx]
            self.assertEqual(discrete_cross_difference(k4_coprime_order_vendi_gate_bps, pt, ri, rj), 4)
            ci, cj = CHORD_PAIRS[idx]
            self.assertEqual(discrete_cross_difference(k4_coprime_order_vendi_gate_bps, pt, ci, cj), 2)

    def test_05_jacobi_vendi_identities(self) -> None:
        ident = [[1.0 if i == j else 0.0 for j in range(5)] for i in range(5)]
        vs1, vs2 = compute_vendi_scores(ident)
        self.assertAlmostEqual(vs1, 5.0, places=9)
        self.assertAlmostEqual(vs2, 5.0, places=9)
        ones = [[1.0 for _ in range(5)] for _ in range(5)]
        vs1_o, vs2_o = compute_vendi_scores(ones)
        self.assertAlmostEqual(vs1_o, 1.0, places=9)
        self.assertAlmostEqual(vs2_o, 1.0, places=9)
        eigs = jacobi_symmetric_eigenvalues([[2.0, 1.0], [1.0, 2.0]])
        self.assertAlmostEqual(eigs[0], 3.0, places=9)
        self.assertAlmostEqual(eigs[1], 1.0, places=9)

    def test_06_vendi_portfolio_benchmark_beats_baselines(self) -> None:
        res = run_vendi_portfolio_benchmark(k_select=6)
        cop = res["centered_coprime_vendi"]
        cost = res["cost_only"]
        wl = res["uncentered_wl"]
        self.assertEqual(cop["archetypes_covered"], 6)
        self.assertGreaterEqual(float(cop["eval_vs1"]), 4.20)
        self.assertGreaterEqual(float(cop["eval_vs2"]), 3.60)
        self.assertGreater(float(cop["eval_vs1"]), VENDI_HEDEF)
        self.assertGreater(float(cop["eval_vs1"]), float(cost["eval_vs1"]))
        self.assertGreater(float(cop["eval_vs1"]), float(wl["eval_vs1"]))
        self.assertLess(float(wl["native_vs1"]), 1.50)

    def test_07_erdos_770_exact_1_to_60_and_prime_iff(self) -> None:
        vals = [erdos_770_h(n) for n in range(1, 61)]
        expected_20 = [3, 3, 3, 5, 3, 7, 3, 5, 3, 11, 5, 13, 3, 3, 3, 17, 3, 19, 3, 11]
        self.assertEqual(vals[:20], expected_20)
        for n in range(3, 120):
            h_val = erdos_770_h(n)
            self.assertTrue(is_prime_int(h_val))
            self.assertEqual(h_val == n + 1, is_prime_int(n + 1))

    def test_08_erdos_770_odd_records_and_a002223_bridge(self) -> None:
        recs = erdos_770_odd_records(max_odd_n=3000)
        self.assertEqual(
            recs,
            [(1, 3), (11, 5), (35, 7), (155, 11), (239, 13), (779, 17), (2855, 19)],
        )
        # Verify witness primes 2*n + 1 match OEIS A002223 initial terms for n >= 11
        a002223_witnesses = [2 * n + 1 for n, _ in recs[1:]]
        self.assertEqual(a002223_witnesses, [23, 71, 311, 479, 1559, 5711])

    def test_09_erdos_828_totient_divisibility_1_to_5000(self) -> None:
        hits = []
        for n in range(1, 5001):
            lhs = (n % euler_totient(n) == 0)
            rhs = is_pow2_pos_mul_pow3(n)
            self.assertEqual(lhs, rhs, f"Mismatch at n={n}")
            if lhs:
                hits.append(n)
        self.assertEqual(hits[:10], [1, 2, 4, 6, 8, 12, 16, 18, 24, 32])
        self.assertEqual(len(hits), 51)

    def test_10_erdos_945_distinct_divisor_windows_1_to_300(self) -> None:
        f_seq = erdos_945_F_sequence(300)
        jumps = []
        prev = 0
        for idx, v in enumerate(f_seq, start=1):
            if v > prev:
                jumps.append((idx, v))
                prev = v
        self.assertEqual(jumps, [(1, 1), (2, 2), (6, 3), (12, 4), (49, 5), (81, 6), (276, 7)])
        self.assertEqual(f_seq[-1], 7)

    def test_11_erdos_311_unit_fraction_delta_numerators_1_to_18(self) -> None:
        nums = [erdos_311_delta_lcm_numerator(n)[0] for n in range(1, 19)]
        self.assertEqual(
            nums,
            [1, 1, 1, 1, 2, 2, 4, 7, 10, 7, 12, 12, 156, 130, 130, 117, 396, 396],
        )
        for n in range(1, 19):
            num, lcm_v = erdos_311_delta_lcm_numerator(n)
            self.assertGreaterEqual(num, 1)
            self.assertLessEqual(lcm_v, 4 ** n)


if __name__ == "__main__":
    unittest.main()
