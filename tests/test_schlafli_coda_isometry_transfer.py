#!/usr/bin/env python3
"""Unit tests for tools/schlafli_coda_isometry_transfer.py."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path("/home/alp/agent-hub/projects")
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.schlafli_coda_isometry_transfer import (
    run_method_transfer_experiment,
    schlafli_forward_isometry,
    schlafli_inverse_isometry,
    schlafli_shift_parameter,
)


def test_schlafli_rational_dimensions_n3_and_n8() -> None:
    assert abs(schlafli_shift_parameter(3) - 1.0) < 1e-15
    assert abs(schlafli_shift_parameter(8) - 0.5) < 1e-15


def test_schlafli_exact_isometry_and_vendi_invariance() -> None:
    res = run_method_transfer_experiment()
    macro = res["macro_8country_4part_audit"]
    assert macro["max_inner_product_error"] < 1e-14
    assert macro["max_aitchison_distance_error"] < 1e-14
    assert macro["max_inverse_reconstruction_error"] < 1e-14
    assert abs(macro["cov_clr_4x4_singular"]["vs2_collision"] - macro["cov_schlafli_3x3_full_rank"]["vs2_collision"]) < 1e-12
    assert abs(macro["cov_helmert_3x3_full_rank"]["vs2_collision"] - macro["cov_schlafli_3x3_full_rank"]["vs2_collision"]) < 1e-12


def test_zero_ascii36_across_transfer_files() -> None:
    for rel in (
        "formal/SchlafliCodaIsometryTransfer.lean",
        "tools/schlafli_coda_isometry_transfer.py",
        "tests/test_schlafli_coda_isometry_transfer.py",
    ):
        raw = (ROOT / rel).read_bytes()
        assert raw.count(b"\x24") == 0


if __name__ == "__main__":
    test_schlafli_rational_dimensions_n3_and_n8()
    test_schlafli_exact_isometry_and_vendi_invariance()
    test_zero_ascii36_across_transfer_files()
    print("ALL_TRANSFER_TESTS_PASSED")
