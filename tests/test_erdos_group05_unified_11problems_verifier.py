"""Pytest regression suite for tools/erdos_group05_unified_11problems_verifier.py."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools import erdos_group05_unified_11problems_verifier as mod


def test_all_11_group05_problems_verified() -> None:
    rep = mod.build_group05_report(run_lean=False)
    assert rep["problems_count"] == 11
    assert rep["problems_verified"] == 11
    assert tuple(int(k) for k in rep["problems"].keys()) == mod.GROUP05_PROBLEMS
    assert rep["all_verified"] is True


def test_erdos_576_q3_separator_and_turan_prefix() -> None:
    r576 = mod.verify_erdos_576()
    assert r576["q3_3vertex_separator_blocks_2_3_split"] is True
    assert r576["ex_q3_0_to_11"] == [0, 0, 1, 3, 6, 10, 15, 21, 23, 27, 31, 35]


def test_erdos_1082_harborth_zsqrt3_exact() -> None:
    r1082 = mod.verify_erdos_1082()
    assert r1082["harborth8_collinear_triples"] == 0
    assert r1082["harborth8_pinned_distance_counts"] == [3] * 8


def test_erdos_963_s13_breakout_over_a276661() -> None:
    r963 = mod.verify_erdos_963()
    assert r963["s13_dissociated_5_subsets"] == 0
    assert r963["m_plus_0_to_4"][4] == 13 > 12 == r963["a276661_prefix_6"][4] - 1


def test_live_lean_zero_axiom_13_declarations() -> None:
    res = mod.verify_live_lean_zero_axiom()
    assert res["returncode"] == 0
    assert res["zero_axiom_theorems"] == 13
    assert res["axiom_dependent_theorems"] == 0


def test_kural3_zero_byte36() -> None:
    this_file = Path(__file__).resolve()
    verifier_file = ROOT_DIR / "tools/erdos_group05_unified_11problems_verifier.py"
    for p in (this_file, verifier_file, mod.UNIFIED_LEAN_PATH):
        assert mod.count_kural3_byte36(p) == 0
