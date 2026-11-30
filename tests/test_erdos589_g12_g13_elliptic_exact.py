"""
Pytest verification for Erdos Problem #589 exact g(12)=6 and g(13)=6 via Elliptic Curve Torsion.
KURAL-3 uyumlu: sifir chr(36).
"""
from __future__ import annotations
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.is_erdos_oeis_07_erdos589_g12_g13_elliptic_exact import (
    alpha_cyclic_zn,
    build_ec12_integer_witness,
    verify_int_config_dual,
)


def test_01_ec12_torsion_witness_exact() -> None:
    fin_pts, pts12 = build_ec12_integer_witness()
    assert len(fin_pts) == 11
    assert len(pts12) == 12
    res12 = verify_int_config_dual(pts12)
    assert res12["distinct"] == 12
    assert res12["triples"] == 19
    assert res12["quads"] == 0
    assert res12["alpha"] == 6
    assert len(res12["witness"]) == 6


def test_02_cyclic_z12_and_z13_exact_alpha() -> None:
    a12, t12, w12 = alpha_cyclic_zn(12)
    assert a12 == 6
    assert t12 == 19
    assert len(w12) == 6

    a13, t13, w13 = alpha_cyclic_zn(13)
    assert a13 == 6
    assert t13 == 22
    assert len(w13) == 6


def test_03_elliptic_monotone_envelope_1_to_20() -> None:
    raw_alpha = [alpha_cyclic_zn(n)[0] for n in range(1, 21)]
    mono_upper = [min(raw_alpha[i:]) for i in range(20)]
    assert mono_upper[:13] == [1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6]
    assert raw_alpha[17] == 9 and raw_alpha[18] == 8
    assert mono_upper[17] == 8 and mono_upper[18] == 8


def test_04_kural3_zero_chr36() -> None:
    base = Path(__file__).resolve().parents[1]
    for rel in [
        "tools/is_erdos_oeis_07_erdos589_g12_g13_elliptic_exact.py",
        "formal/Erdos589ExactG12G13EllipticTorsionSoundness.lean",
        "tests/test_erdos589_g12_g13_elliptic_exact.py",
    ]:
        p = base / rel
        if p.exists():
            assert 36 not in p.read_bytes(), f"chr(36) found in {rel}"

import unittest

class TestErdos589G12G13EllipticExact(unittest.TestCase):
    def test_01_case(self) -> None:
        test_01_ec12_torsion_witness_exact()
    def test_02_case(self) -> None:
        test_02_cyclic_z12_and_z13_exact_alpha()
    def test_03_case(self) -> None:
        test_03_elliptic_monotone_envelope_1_to_20()
    def test_04_case(self) -> None:
        test_04_kural3_zero_chr36()
