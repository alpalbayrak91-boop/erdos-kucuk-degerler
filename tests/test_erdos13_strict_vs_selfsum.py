"""Tests for Erdos Problem #13 classical strict (a < b < c) vs self-sum separation."""
from tools.erdos13_strict_vs_selfsum import (
    A17_WITNESS,
    C_13_STRICT_0_45,
    F_13_STRICT_0_45,
    S29_WITNESS,
    S32_WITNESS,
    build_family_3m1,
    build_family_3m2,
    enumerate_strict_e13,
    f_13_STRICT_0_45,
    is_selfsum_forbidden_triple_free,
    is_strict_forbidden_triple_free,
)


def test_dual_algorithm_prefix_n0_to_22() -> None:
    f_py, F_py, C_py = enumerate_strict_e13(22)
    assert tuple(f_py) == f_13_STRICT_0_45[:23]
    assert tuple(F_py) == F_13_STRICT_0_45[:23]
    assert tuple(C_py) == C_13_STRICT_0_45[:23]


def test_top_interval_separation_all_m_1_to_25() -> None:
    for m in range(1, 26):
        top = list(range(2 * m, 3 * m + 1))
        assert len(top) == m + 1
        assert is_strict_forbidden_triple_free(top)
        assert not is_selfsum_forbidden_triple_free(top)


def test_universal_3_family_and_6_family() -> None:
    for m in range(2, 16):
        fam3 = build_family_3m1(m)
        assert len(set(fam3)) == 3
        for s in fam3:
            assert len(s) == m + 1
            assert is_strict_forbidden_triple_free(s)
    for m in range(3, 16):
        fam6 = build_family_3m2(m)
        assert len(set(fam6)) == 6
        for s in fam6:
            assert len(s) == m + 1
            assert is_strict_forbidden_triple_free(s)


def test_sporadic_witnesses_and_35_obstruction() -> None:
    assert len(A17_WITNESS) == 7
    assert is_strict_forbidden_triple_free(A17_WITNESS)
    assert not is_selfsum_forbidden_triple_free(A17_WITNESS)

    assert len(S29_WITNESS) == 10
    assert is_strict_forbidden_triple_free(S29_WITNESS)
    assert S29_WITNESS not in build_family_3m2(9)

    assert len(S32_WITNESS) == 11
    assert is_strict_forbidden_triple_free(S32_WITNESS)
    assert S32_WITNESS not in build_family_3m2(10)

    assert not is_strict_forbidden_triple_free(S32_WITNESS + (35,))


def test_period3_cycle_1_3_6_from_n33_to_45() -> None:
    for n in range(33, 46):
        assert f_13_STRICT_0_45[n] == n // 3 + 1
        expected_c = {0: 1, 1: 3, 2: 6}[n % 3]
        assert C_13_STRICT_0_45[n] == expected_c
