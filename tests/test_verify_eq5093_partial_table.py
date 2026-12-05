"""Test suite for tools/verify_eq5093_partial_table.py (E5093 & E41179)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.verify_eq5093_partial_table import (
    PartialE5093Model,
    build_report,
    exhaustive_finite_check,
    satisfies_e41179_total,
    satisfies_e5093_total,
)


def test_trivial_order_one_model() -> None:
    res = exhaustive_finite_check(1)
    assert res["e5093_models"] == 1
    assert res["e41179_models"] == 1
    assert satisfies_e5093_total([[0]], 1)
    assert satisfies_e41179_total([[0]], 1)


def test_no_nontrivial_finite_models_n2_n3_n4() -> None:
    for n, expected_checked in ((2, 16), (3, 19683), (4, 331776)):
        res = exhaustive_finite_check(n)
        assert res["tables_checked"] == expected_checked
        assert res["e5093_models"] == 0
        assert res["e41179_models"] == 0


def test_greedy_partial_table_60_plus_steps_and_dom_ge_100() -> None:
    model = PartialE5093Model()
    model.run_steps(80)
    assert len(model.steps) == 80
    assert model.dom_size >= 100
    checked_5093 = model.verify_e5093_all_defined()
    checked_41179 = model.verify_dual_e41179_all_defined()
    assert checked_5093 >= 50
    assert checked_5093 == checked_41179


def test_left_multiplication_noninjectivity_witness() -> None:
    model = PartialE5093Model()
    model.run_steps(80)
    witnesses = model.find_left_noninjective_witnesses()
    assert len(witnesses) >= 1
    y, a, b, val = witnesses[0]
    assert a != b
    assert model.table[(y, a)] == val
    assert model.table[(y, b)] == val


def test_build_report_end_to_end() -> None:
    report = build_report(steps=65)
    pt = report["partial_table"]
    assert pt["steps"] == 65
    assert pt["dom_size"] >= 100
    assert pt["checked_e5093_triples"] == pt["checked_dual_e41179_triples"]
    assert pt["first_left_noninjective_witness"] is not None


def _run_all() -> None:
    tests = [
        test_trivial_order_one_model,
        test_no_nontrivial_finite_models_n2_n3_n4,
        test_greedy_partial_table_60_plus_steps_and_dom_ge_100,
        test_left_multiplication_noninjectivity_witness,
        test_build_report_end_to_end,
    ]
    for fn in tests:
        fn()
        print(f"PASS: {fn.__name__}")
    print(f"ALL {len(tests)}/{len(tests)} TESTS PASSED")


if __name__ == "__main__":
    _run_all()
