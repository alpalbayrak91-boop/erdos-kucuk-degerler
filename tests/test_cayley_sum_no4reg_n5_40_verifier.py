import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "tools"))
from cayley_sum_no4reg_n5_40_verifier import (
    EXPECTED_C_PLUS_5_TO_40,
    EXTREMAL_WITNESSES_5_TO_40,
    closed_form_c_plus_for_n_ge_14,
    verify_all_witnesses_5_to_40,
)


def test_g1_zero_dollar_and_term_count():
    src = (pathlib.Path(__file__).resolve().parents[1] / "tools" / "cayley_sum_no4reg_n5_40_verifier.py").read_text(encoding="utf-8")
    lean_src = (pathlib.Path(__file__).resolve().parents[1] / "formal" / "CayleySumMod4Witnesses_n33_40.lean").read_text(encoding="utf-8")
    assert chr(36) not in src
    assert chr(36) not in lean_src
    assert len(EXPECTED_C_PLUS_5_TO_40) == 36
    assert len(EXTREMAL_WITNESSES_5_TO_40) == 36


def test_mod4_phase_split_formula_n14_to_40():
    for idx, n in enumerate(range(5, 41)):
        if n >= 14:
            assert EXPECTED_C_PLUS_5_TO_40[idx] == closed_form_c_plus_for_n_ge_14(n)


def test_dual_motor_witnesses_n5_to_40():
    res = verify_all_witnesses_5_to_40()
    assert res["status"] == "PASS"
    assert res["sequence_n5_to_40"] == EXPECTED_C_PLUS_5_TO_40
    assert res["sequence_n5_to_40"][-4:] == [72, 91, 76, 79]
