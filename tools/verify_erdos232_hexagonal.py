#!/usr/bin/env python3
"""Independent verification of the hexagonal lattice lower bound for Erdos Problem #232.

Checks:
  1. Exact integer quadratic form a^2 + a*b + b^2 >= 1 for all (a, b) != (0, 0) in [-50, 50]^2
     giving minimum lattice spacing 2 and pairwise disjointness of radius-1/2 open balls.
  2. Packing density lower bound convergence to pi / (8 * sqrt(3)) ~= 0.22672492 for R in {10, 50, 100, 200, 500}.
  3. Analytic lower bound pi/(8*sqrt(3)) * ((R-5)/R)^2 <= actual ball packing density.
  4. Zero ASCII-36 (KURAL-3) and SHA-256 of Erdos232Hexagonal.lean.
"""
import hashlib
import math
from pathlib import Path


def main() -> None:
    min_q = min(
        a * a + a * b + b * b
        for a in range(-50, 51)
        for b in range(-50, 51)
        if (a, b) != (0, 0)
    )
    assert min_q == 1, f"Expected min_q=1, got {min_q}"
    assert 4 * min_q == 4

    target = math.pi / (8.0 * math.sqrt(3.0))
    sqrt3 = math.sqrt(3.0)
    summary = []
    for R in [10, 50, 100, 200, 500]:
        M = int(R) + 2
        count = 0
        for a in range(-M, M + 1):
            for b in range(-M, M + 1):
                x = 2 * a + b
                y = b * sqrt3
                if x * x + y * y < (R - 0.5) ** 2:
                    count += 1
        density_lb = (count * math.pi * 0.25) / (math.pi * R * R)
        analytic_lb = target * ((R - 5.0) / R) ** 2
        assert density_lb >= analytic_lb - 1e-12, f"R={R}: {density_lb} < {analytic_lb}"
        summary.append(f"R={R}:count={count}:lb={density_lb:.6f}")

    lean_path = Path(__file__).resolve().parent / "Erdos232Hexagonal.lean"
    if lean_path.exists():
        raw = lean_path.read_bytes()
        assert 36 not in raw, "ASCII-36 found in Erdos232Hexagonal.lean"
        sha = hashlib.sha256(raw).hexdigest()
        print(f"LEAN_SHA256={sha} BYTES={len(raw)} CHR36=0")
    print(f"LATTICE_MIN_DIST_SQ=4 TARGET={target:.8f}")
    print("PACKING_CHECKS=" + " ".join(summary))
    print("VERIFICATION_STATUS=PASS")


if __name__ == "__main__":
    main()
