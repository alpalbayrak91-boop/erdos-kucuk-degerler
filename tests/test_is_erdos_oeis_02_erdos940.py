"""Pytest suite for IS-ERDOS-OEIS-02 Erdos Problem #940 verifier and Lean 4.36.0 zero-axiom proof."""
from pathlib import Path
from tools.is_erdos_oeis_02_erdos940_powerful_sums_verifier import (
    is_r_powerful_trial_div,
    generate_r_powerful_algebraic,
    is_perfect_power,
    k_fold_sumset_dp,
    k_fold_sumset_enum,
    run_verification,
)


def test_dual_algorithm_r_powerful_parity():
    for r in (2, 3, 4, 5):
        a = [n for n in range(0, 601) if is_r_powerful_trial_div(n, r)]
        b = generate_r_powerful_algebraic(600, r)
        assert a == b


def test_oeis_A056828_and_separations():
    rep = run_verification(1000)
    assert rep["oeis_A056828_not_sum3_2powerful_exact"] == [7, 15, 23, 87, 111, 119]
    assert rep["baker_brudern_first_divergence_from_A327609"][:3] == [88, 99, 112]
    assert rep["r3_first_divergence_from_A004825_three_cubes"][:3] == [18, 25, 32]
    assert rep["new_seq_S940_3_pos_sum3_3powerful_prefix"][:15] == [
        1, 2, 3, 8, 9, 10, 16, 17, 18, 24, 25, 27, 28, 29, 32
    ]
    assert rep["new_seq_S940_3_neg_not_sum3_3powerful_prefix"][:15] == [
        4, 5, 6, 7, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 26
    ]


def test_kural3_zero_chr36_on_artifacts():
    root = Path(__file__).resolve().parent.parent
    for rel in (
        "tools/is_erdos_oeis_02_erdos940_powerful_sums_verifier.py",
        "formal/Erdos940PowerfulSumsAndA056828ZeroChoice.lean",
        "tests/test_is_erdos_oeis_02_erdos940.py",
    ):
        content = (root / rel).read_text(encoding="utf-8")
        assert chr(36) not in content, f"chr(36) found in {rel}"

import unittest

class TestErdos940PowerfulSums(unittest.TestCase):
    def test_dual_algorithm_case(self) -> None:
        test_dual_algorithm_r_powerful_parity()
    def test_oeis_separations_case(self) -> None:
        test_oeis_A056828_and_separations()
    def test_kural3_case(self) -> None:
        test_kural3_zero_chr36_on_artifacts()
