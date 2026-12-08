"""Unit and cross-solver COI=0 verification tests for IS-BLG-0A982E3B (c_3(K_n^3))."""

from __future__ import annotations

import math
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import is_blg_0a982e3b_c3_kn3_coi0_verifier_20261208 as V  # noqa: E402


def test_zero_chr36_policy_on_all_deliverables() -> None:
    targets = [
        REPO_ROOT / "tools" / "is_blg_0a982e3b_c3_kn3_coi0_verifier_20261208.py",
        REPO_ROOT / "tests" / "test_is_blg_0a982e3b_c3_kn3_coi0_verifier_20261208.py",
        REPO_ROOT / "formal" / "IsBlg0a982e3bC3Kn3Bounds20261208.lean",
    ]
    for path in targets:
        assert path.exists(), f"Missing deliverable file: {path}"
        raw = path.read_bytes()
        assert raw.count(bytes([36])) == 0, f"chr(36) found in {path}"


def test_algebraic_sqs8_and_sqs10_witnesses() -> None:
    sqs8 = V.construct_ag32_sqs8()
    assert len(sqs8) == 14
    audit8 = V.audit_partition_certificate(8, (), sqs8)
    assert audit8["total_pieces"] == 14

    sqs7 = tuple(q for q in sqs8 if 7 not in q)
    assert len(sqs7) == 7
    audit7 = V.audit_partition_certificate(7, V._complement_triples(7, sqs7), sqs7)
    assert audit7["total_pieces"] == 14

    sqs10 = V.construct_pgl29_sqs10()
    assert len(sqs10) == 30
    audit10 = V.audit_partition_certificate(10, (), sqs10)
    assert audit10["total_pieces"] == 30

    sqs9 = tuple(q for q in sqs10 if 9 not in q)
    assert len(sqs9) == 18
    rem9 = V._complement_triples(9, sqs9)
    assert len(rem9) == 12
    audit9 = V.audit_partition_certificate(9, rem9, sqs9)
    assert audit9["total_pieces"] == 30


def test_audit_partition_rejects_overlapping_blocks() -> None:
    # Two K_4^3 blocks sharing 3 vertices {0, 1, 2} have Hamming distance 2 < 4.
    with pytest.raises(AssertionError):
        V.audit_partition_certificate(5, (), [(0, 1, 2, 3), (0, 1, 2, 4)])


def test_multi_solver_exact_agreement_n1_to_10_and_a001843() -> None:
    report = V.run_verification_suite(max_n=10)
    assert report["overall_verdict"] == "TUTUYOR"
    assert report["first_8_terms_verdict"] == "TUTUYOR"
    assert report["n9_n10_eq_30_verdict"] == "TUTUYOR"
    assert report["a001843_structural_identity_verdict"] == "TUTUYOR"
    assert report["computed_c3_terms"] == [0, 0, 1, 1, 7, 11, 14, 14, 30, 30]
    assert report["extended_a001843_c3_n1_to_16"] == [
        0,
        0,
        1,
        1,
        7,
        11,
        14,
        14,
        30,
        30,
        60,
        67,
        91,
        91,
        140,
        140,
    ]


def test_n11_exact_60_and_structural_bounds() -> None:
    sat11 = V.solve_exact_cnf_sat(11)
    assert sat11.c3_value == 60
    assert sat11.k4_count == 35
    assert sat11.k3_count == 25
    assert sat11.c3_value == math.comb(11, 3) - 3 * V.a001843_term(11)
    assert sat11.c3_value == V.structural_lower_bound_c3(11)

    # Verify tight structural lower bounds across all n = 1..11 (including n = 6 mod 6 = 0).
    expected_n1_11 = [0, 0, 1, 1, 7, 11, 14, 14, 30, 30, 60]
    for n, expected in enumerate(expected_n1_11, start=1):
        assert V.structural_lower_bound_c3(n) == expected
