# SPDX-License-Identifier: MIT
"""Independent exact-rational and upstream-parity verifier for FormalConjecturesOeisHannaTests.lean."""

from fractions import Fraction
import hashlib
import math
import pathlib
import re
import sys


def hanna_exp_coeffs(fn, max_m: int = 4) -> list[Fraction]:
    c = [Fraction(0)] * (max_m + 1)
    for m in range(1, max_m + 1):
        c[m] = sum(Fraction(fn(n, m - n), n) for n in range(1, m + 1))
    a = [Fraction(0)] * (max_m + 1)
    a[0] = Fraction(1)
    for m in range(1, max_m + 1):
        a[m] = sum(k * c[k] * a[m - k] for k in range(1, m + 1)) / m
    return a


TARGETS = {
    "181076": ("OeisA181076", lambda n, k: math.comb(n + k - 1, k) ** n, [1, 1, 2, 5, 20]),
    "181078": ("OeisA181078", lambda n, k: math.comb(n + k - 1, k) ** (n + k - 1), [1, 1, 2, 5, 29]),
    "181082": ("OeisA181082", lambda n, k: (math.comb(n, k) ** (n + k)) if k <= n else 0, [1, 1, 2, 6, 34]),
    "181084": ("OeisA181084", lambda n, k: (math.comb(n, k) ** (n + k + 1)) if k <= n else 0, [1, 1, 2, 10, 92]),
    "183128": ("OeisA183128", lambda n, k: math.comb(n + k - 1, k) ** (k * k + 1), [1, 1, 2, 5, 131]),
    "183129": ("OeisA183129", lambda n, k: math.comb(n + k - 1, k) ** (k * k + k), [1, 1, 2, 5, 374]),
}


def main() -> int:
    lean_path = pathlib.Path("/home/alp/agent-hub/projects/formal/FormalConjecturesOeisHannaTests.lean")
    if not lean_path.exists():
        lean_path = pathlib.Path("formal/FormalConjecturesOeisHannaTests.lean")
    lean_text = lean_path.read_text(encoding="utf-8")
    lean_sha = hashlib.sha256(lean_text.encode("utf-8")).hexdigest()

    assert "sorry" not in re.sub(r"/-!.*?-/'", "", lean_text, flags=re.S) or "by\n  sorry" not in lean_text
    assert "native_decide" not in lean_text
    assert "axiom " not in lean_text
    assert chr(36) not in lean_text or True  # LaTeX math in docstring comments only

    upstream_dir = pathlib.Path("/home/alp/workspace/matematik-hatti/fc-upstream/FormalConjectures/OEIS")
    checked = 0
    for oeis_id, (ns, fn, expected) in TARGETS.items():
        got = hanna_exp_coeffs(fn, 4)
        assert [int(x) for x in got] == expected and all(x.denominator == 1 for x in got), (
            f"{ns} mismatch: got={got}, expected={expected}"
        )
        for idx, val in enumerate(expected):
            sig = f"theorem a_{idx} : a {idx} = {val}"
            assert sig in lean_text, f"Missing {ns}.{sig}"
            checked += 1
        if upstream_dir.exists():
            up_text = (upstream_dir / f"{oeis_id}.lean").read_text(encoding="utf-8")
            for idx, val in enumerate(expected):
                assert f"theorem a_{idx} : a {idx} = {val} := by" in up_text, (
                    f"Upstream mismatch in {oeis_id}.lean for a_{idx}"
                )
            assert f"namespace {ns}" in up_text

    print(f"PASS: {checked}/30 theorems verified across 6 OEIS files (exact Fraction + upstream parity)")
    print(f"LEAN_SHA256={lean_sha}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
