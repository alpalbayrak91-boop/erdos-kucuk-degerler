#!/usr/bin/env python3
"""Unit tests for tools/erdos503_r2_482_vendi_ast_operator.py."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path("/home/alp/agent-hub/projects")
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos503_r2_482_vendi_ast_operator import (
    TARGET_LEAN_FILES,
    extract_theorem_blocks,
    run_full_audit,
    verify_erdos482_stoll_digits,
    verify_erdos503_r2_pentagon_witness,
)


def test_erdos482_stoll_digits_and_sharp_boundary() -> None:
    res = verify_erdos482_stoll_digits(bases=(2, 3, 4, 5), horizon=5)
    assert res["all_verified"] is True
    assert res["case_count"] == 16


def test_erdos503_r2_pentagon_center_all_20_triangles_isosceles() -> None:
    res = verify_erdos503_r2_pentagon_witness()
    assert res["point_count"] == 6
    assert res["triangle_count"] == 20
    assert res["all_20_triangles_isosceles"] is True
    cats = res["category_counts"]
    assert cats == {
        "center_side_isosceles": 5,
        "center_diag_isosceles": 5,
        "pentagon_side_side_diag": 5,
        "pentagon_diag_diag_side": 5,
    }


def test_centered_residual_vendi_above_three_and_zero_ascii36() -> None:
    audit = run_full_audit(ROOT)
    assert audit["ascii36_total"] == 0
    vendi = audit["vendi_audit"]
    assert vendi["n_theorems"] >= 60
    assert vendi["vs1_shannon"] >= 3.0
    assert vendi["vs2_collision"] >= 3.0
    for rel in TARGET_LEAN_FILES:
        assert audit["file_digests"][rel]["ascii36_count"] == 0
        assert (ROOT / rel).is_file()


if __name__ == "__main__":
    test_erdos482_stoll_digits_and_sharp_boundary()
    test_erdos503_r2_pentagon_center_all_20_triangles_isosceles()
    test_centered_residual_vendi_above_three_and_zero_ascii36()
    print("ALL_TESTS_PASSED")
