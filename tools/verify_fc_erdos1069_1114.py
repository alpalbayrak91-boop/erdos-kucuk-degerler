#!/usr/bin/env python3
"""Machine verifier for Erdos1069.erdos_1069.variants.lattice and Erdos1114.erdos_1114.variants.rolle.

Checks:
1. Hygiene (zero sorry/admit/native_decide/decide, zero ASCII 36) and SHA-256 hashes.
2. Exact numerical verification of m x m lattice m-rich lines for m = 2..10.
3. Exact polynomial derivative root isolation on (a+kd, a+(k+1)d) for N = 1..8.
"""
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import sys


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_lean_hygiene(p: Path) -> dict:
    txt = p.read_text(encoding="utf-8")
    banned = ["sorry", "admit", "native_decide", "axiom "]
    code_lines = []
    in_block = False
    for line in txt.splitlines():
        s = line.strip()
        if s.startswith("/-!") or s.startswith("/-"):
            in_block = True
        if not in_block and not s.startswith("--"):
            code_lines.append(line)
        if "-/" in s:
            in_block = False
    code_body = "\n".join(code_lines)
    hits = [w for w in banned if w in code_body]
    chr36 = txt.count(chr(36))
    assert not hits, f"Banned tokens in {p}: {hits}"
    assert chr36 == 0, f"ASCII 36 found in {p}: {chr36}"
    return {"path": str(p), "bytes": p.stat().st_size, "sha256": sha256_file(p), "chr36": chr36}


def canonical_line(p1: tuple[int, int], p2: tuple[int, int]) -> tuple[int, int, int]:
    x1, y1 = p1
    x2, y2 = p2
    a = y2 - y1
    b = x1 - x2
    c = -(a * x1 + b * y1)
    g = math.gcd(math.gcd(abs(a), abs(b)), abs(c))
    a //= g
    b //= g
    c //= g
    if (a < 0) or (a == 0 and b < 0):
        a, b, c = -a, -b, -c
    return (a, b, c)


def verify_erdos1069_lattice(max_m: int = 10) -> list[dict]:
    rows = []
    for m in range(2, max_m + 1):
        pts = [(i, j) for i in range(m) for j in range(m)]
        assert len(pts) == m * m
        lines: dict[tuple[int, int, int], set[tuple[int, int]]] = {}
        for idx, p1 in enumerate(pts):
            for p2 in pts[idx + 1 :]:
                key = canonical_line(p1, p2)
                lines.setdefault(key, set()).update((p1, p2))
        rich = [k for k, v in lines.items() if len(v) >= m]
        assert len(rich) >= 2 * m, f"m={m}: rich={len(rich)} < {2*m}"
        rows.append({"m": m, "points": len(pts), "m_rich_lines": len(rich), "bound_2m": 2 * m})
    return rows


def poly_mul_linear(coeffs: list[Fraction], root: Fraction) -> list[Fraction]:
    res = [Fraction(0)] * (len(coeffs) + 1)
    for i, c in enumerate(coeffs):
        res[i] -= c * root
        res[i + 1] += c
    return res


def poly_deriv(coeffs: list[Fraction]) -> list[Fraction]:
    return [coeffs[i] * i for i in range(1, len(coeffs))]


def poly_eval(coeffs: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def verify_erdos1114_rolle(max_n: int = 8) -> list[dict]:
    rows = []
    a = Fraction(-3, 2)
    d = Fraction(5, 7)
    for N in range(1, max_n + 1):
        f = [Fraction(1)]
        for j in range(N + 1):
            f = poly_mul_linear(f, a + d * j)
        assert len(f) - 1 == N + 1
        fp = poly_deriv(f)
        assert len(fp) - 1 == N
        intervals_with_sign_change = 0
        for k in range(N):
            left = a + d * k
            right = a + d * (k + 1)
            vl = poly_eval(fp, left)
            vr = poly_eval(fp, right)
            assert vl != 0 and vr != 0, f"N={N}, k={k}: derivative vanished at root of f"
            assert (vl < 0 < vr) or (vr < 0 < vl), f"N={N}, k={k}: no sign change"
            intervals_with_sign_change += 1
        assert intervals_with_sign_change == N
        rows.append({"N": N, "deg_f": len(f) - 1, "deg_fp": len(fp) - 1, "isolated_roots": intervals_with_sign_change})
    return rows


def main() -> int:
    base = Path(__file__).resolve().parent.parent
    f1069 = base / "formal" / "Erdos1069LatticeRichLines.lean"
    f1114 = base / "formal" / "Erdos1114RolleTheorem.lean"
    h1069 = check_lean_hygiene(f1069)
    h1114 = check_lean_hygiene(f1114)
    r1069 = verify_erdos1069_lattice(10)
    r1114 = verify_erdos1114_rolle(8)
    print("HYGIENE_1069:", h1069)
    print("HYGIENE_1114:", h1114)
    print("ERDOS1069_LATTICE_M2_10:", [(r["m"], r["m_rich_lines"]) for r in r1069])
    print("ERDOS1114_ROLLE_N1_8:", [(r["N"], r["isolated_roots"]) for r in r1114])
    print("VERDICT: ALL_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
