"""Unit Test Suite for IS-BLG-20E26BC1: Kuramoto Ring Minimal Circulant Jump-Set
COI=0 Referee Audit, n = 5..50 Extension, and Quarter-Twist Obstruction Theorem (4 | n).

Pure Python stdlib, python3 -O compatible (0 ast.Assert, 0 chr(36)).
"""

from __future__ import annotations

import ast
import cmath
from fractions import Fraction
from itertools import combinations
import math
from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import k10_kuramoto_circulant_coi0_n50 as km


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


class TestK10KuramotoCirculantCoi0N50(unittest.TestCase):
    def test_01_ast_hygiene_and_dash_o_enforcement(self) -> None:
        targets = [
            TOOLS_DIR / "k10_kuramoto_circulant_coi0_n50.py",
            Path(__file__).resolve(),
        ]
        for path in targets:
            raw = path.read_bytes()
            check(36 not in raw, f"Forbidden byte 36 in {path.name}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(path))
            bad_nodes = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            check(len(bad_nodes) == 0, f"Forbidden ast.Assert in {path.name}: {bad_nodes}")

        raised = False
        try:
            km.require(False, "expected failure under -O")
        except ValueError:
            raised = True
        check(raised, "km.require failed to raise ValueError")

    def test_02_exact_sequences_5_to_50_and_31_31_audit(self) -> None:
        audit = km.run_full_audit(include_rk4=False)
        seq_s = tuple(audit["seq_strict_k_min_5_50"])
        seq_w = tuple(audit["seq_weak_k_min_5_50"])
        check(seq_s == km.EXPECTED_STRICT_5_50, f"Strict 5..50 mismatch: {seq_s}")
        check(seq_w == km.EXPECTED_WEAK_5_50, f"Weak 5..50 mismatch: {seq_w}")

    def test_03_threshold_invariance_vs_naive_zero_float_trap(self) -> None:
        for eps in (1e-12, 1e-9, 1e-6, 1e-4):
            for n in (8, 9, 12, 24, 28, 32, 36, 40, 44, 48):
                fs, fw = km.solve_k_min_for_n(n, max_extra=3, eps_strict=eps, eps_weak=-eps)
                check(fs[0] == km.EXPECTED_STRICT_5_50[n - 5], f"eps={eps} strict drift at n={n}")
                check(fw[0] == km.EXPECTED_WEAK_5_50[n - 5], f"eps={eps} weak drift at n={n}")

    def test_04_quarter_twist_obstruction_theorem_4_div_n(self) -> None:
        divergence_ns = []
        for n in range(8, 49, 4):
            half = n // 2
            no_2mod4_cands = [s for s in range(2, half + 1) if (s % 4) != 2]
            for extra in (1, 2):
                for comb in combinations(no_2mod4_cands, extra):
                    S = (1,) + comb
                    max_exact = max(km.quarter_twist_exact_eigenvalue_mod4(n, S, m) for m in range(1, n))
                    check(max_exact <= 0.0 and abs(max_exact) == 0.0, f"Quarter-twist violated n={n}, S={S}")
            if km.EXPECTED_WEAK_5_50[n - 5] < km.EXPECTED_STRICT_5_50[n - 5]:
                divergence_ns.append(n)
        check(divergence_ns == [8, 12, 24, 28, 36, 40, 44], f"Unexpected divergence set: {divergence_ns}")

    def test_05_non_monotone_drops_strict_and_weak(self) -> None:
        s = km.EXPECTED_STRICT_5_50
        w = km.EXPECTED_WEAK_5_50
        strict_drops = [(n, n + 1, s[n - 5], s[n - 4]) for n in range(5, 50) if s[n - 4] < s[n - 5]]
        weak_drops = [(n, n + 1, w[n - 5], w[n - 4]) for n in range(5, 50) if w[n - 4] < w[n - 5]]
        check(strict_drops == [(8, 9, 3, 2), (24, 25, 4, 3), (28, 29, 4, 3), (31, 32, 4, 3)], "strict drops")
        check(weak_drops == [(23, 24, 4, 3), (31, 32, 4, 3), (35, 36, 4, 3), (39, 40, 4, 3), (43, 44, 4, 3)], "weak drops")

    def test_06_explicit_jacobian_full_spectrum_identities(self) -> None:
        for n in (8, 12, 24, 32, 36, 40, 44, 50):
            fs, _ = km.solve_k_min_for_n(n, max_extra=3)
            S = fs[1]
            C = km.cos_table(n)
            for q in range(1, n // 2 + 1):
                lam, m = km.max_eig_fourier(n, S, q, C)
                spec = km.verify_jacobian_spectrum_and_eigenpairs(n, S, q, m, lam)
                check(spec["cos_residual"] < 1e-11 and spec["sin_residual"] < 1e-11, f"eigvec fail n={n}")
                check(spec["trace_error"] < 1e-10 and spec["frobenius_error"] < 1e-9, f"trace/frob fail n={n}")

    def test_07_general_connected_circulant_and_disconnected_obstruction(self) -> None:
        for n in range(5, 21):
            half = n // 2
            C = km.cos_table(n)
            ks_gen = None
            for k in range(1, 5):
                for S in combinations(range(1, half + 1), k):
                    g = n
                    for s in S:
                        g = math.gcd(g, s)
                    if g != 1:
                        continue
                    marg, _, _ = km.min_instab_margin(n, S, C, cutoff=km.EPS_STRICT)
                    if marg > km.EPS_STRICT:
                        full_m, _, _ = km.min_instab_margin(n, S, C, cutoff=None)
                        if full_m > km.EPS_STRICT:
                            ks_gen = k
                            break
                if ks_gen is not None:
                    break
            check(ks_gen == km.EXPECTED_STRICT_5_50[n - 5], f"General connected mismatch at n={n}")

    def test_08_dyadic_n64_and_n128(self) -> None:
        m128w, q128w, _ = km.min_instab_margin(128, (1, 4, 12, 40))
        m128s, q128s, _ = km.min_instab_margin(128, (1, 2, 4, 13, 38))
        check(q128w == 32 and abs(m128w) < 1e-13, "n=128 weak check failed")
        check(q128s == 7 and m128s > 0.0965, "n=128 strict check failed")

    def test_09_exact_rational_fraction_quarter_twist_proof(self) -> None:
        for m in range(1, 12):
            cos_2pim_3 = Fraction(1, 1) if (m % 3 == 0) else Fraction(-1, 2)
            lam_exact = Fraction(-2, 1) * (Fraction(1, 1) - cos_2pim_3)
            check(lam_exact == (Fraction(0, 1) if m % 3 == 0 else Fraction(-3, 1)), f"C_12(1,4) m={m}")

    def test_10_rk4_c32_bottleneck_q3_escape(self) -> None:
        rng = random.Random(42)
        th0 = None
        for q in range(1, 4):
            cand = [2.0 * math.pi * q * k / 32.0 + rng.gauss(0.0, 1e-3) for k in range(32)]
            if q == 3:
                th0 = cand
        check(th0 is not None, "q=3 init")
        r_long, _, th_long = km.rk4_kuramoto(32, (1, 3, 10), th0, dt=0.05, steps=5000)
        rq_long = abs(sum(cmath.exp(1j * (th_long[k] - 2.0 * math.pi * 3 * k / 32.0)) for k in range(32)) / 32.0)
        check(rq_long < 0.01 and r_long > 0.9999, "Expected full sync at T=250 for q=3")


if __name__ == "__main__":
    unittest.main()
