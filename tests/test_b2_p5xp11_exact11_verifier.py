import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "tools"))
from b2_p5xp11_exact11_verifier import (
    WITNESS_P5xP11,
    simulate_grid_b2,
    verify_p5xp11_exact11,
)


def test_g1_zero_dollar_and_witness_len():
    py_src = (pathlib.Path(__file__).resolve().parents[1] / "tools" / "b2_p5xp11_exact11_verifier.py").read_text(encoding="utf-8")
    lean_src = (pathlib.Path(__file__).resolve().parents[1] / "formal" / "GridB2P5xP11Exact11Proof.lean").read_text(encoding="utf-8")
    assert chr(36) not in py_src
    assert chr(36) not in lean_src
    assert len(WITNESS_P5xP11) == 11


def test_p5xp11_burns_55_of_55_in_11_rounds():
    res = verify_p5xp11_exact11()
    assert res["status"] == "PASS"
    assert res["burned_final"] == 55
    assert res["total_vertices"] == 55
    assert res["exact_b2"] == 11
    assert res["round_counts"][-1] == 55
    assert res["round_counts"][-2] < 55


def test_prefix_10_rounds_incomplete():
    counts = simulate_grid_b2(5, 11, WITNESS_P5xP11[:10])
    assert counts[-1] < 55
