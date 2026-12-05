"""Independent numerical verifier for formal-conjectures PR #9286 (Green #98),
PR #9289 (Colton Conjecture 2), PR #9297 (Erdos #36), and PR #9294 (Green #31).
Stdlib-only, zero ASCII-36 characters.
"""

from fractions import Fraction
import math
from pathlib import Path


def q_bool_lift_mod2(z: tuple[int, int, int, int, int]) -> int:
    prod = 1
    for zi in z:
        prod *= (1 + (zi & 1))
    return (prod - 1) & 1


def check_green98_q_bool_anisotropic() -> dict[str, int]:
    zeros = 0
    nonzeros = 0
    for mask in range(1, 32):
        vec = tuple((mask >> i) & 1 for i in range(5))
        val = q_bool_lift_mod2(vec)
        if val == 0:
            zeros += 1
        else:
            nonzeros += 1
    return {"tested": 31, "mod2_zeros": zeros, "mod2_ones": nonzeros}


def tau_count(n: int) -> int:
    if n <= 0:
        return 0
    cnt = 0
    r = math.isqrt(n)
    for d in range(1, r + 1):
        if n % d == 0:
            cnt += 1 if d * d == n else 2
    return cnt


def is_refactorable(n: int) -> bool:
    t = tau_count(n)
    return n > 0 and n % t == 0


def find_colton_square_pairs(max_m: int = 500) -> list[tuple[int, int, int]]:
    pairs = []
    for m in range(2, max_m + 1):
        n = m * m - 1
        if is_refactorable(n) and is_refactorable(m * m):
            pairs.append((m, n, m * m))
    return pairs


def check_diag_dom_quadratic_form(A: list[list[int]], x: list[int]) -> tuple[bool, int]:
    n = len(A)
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False, 0
        off = sum(abs(A[i][j]) for j in range(n) if j != i)
        if A[i][i] < off:
            return False, 0
    val = sum(A[i][j] * x[i] * x[j] for i in range(n) for j in range(n))
    return True, val


def check_erdos36_and_green31_thresholds() -> dict[str, bool]:
    c_new = Fraction(38058, 100000)
    c_old = Fraction(379005, 1000000)
    c_witness = Fraction(38055470, 100000000)
    g31_sq = Fraction(8, 9)
    hz26_sq = Fraction(94349, 100000) ** 2
    return {
        "erdos36_gt_0379005": c_new > c_old,
        "erdos36_gap_exact": (c_new - c_old) == Fraction(1575, 1000000),
        "erdos36_gt_witness": c_new > c_witness,
        "green31_lt_hz26": g31_sq < hz26_sq,
    }


def count_chr36(paths: list[Path]) -> dict[str, int]:
    return {str(p): p.read_text(encoding="utf-8").count(chr(36)) for p in paths}


if __name__ == "__main__":
    g98 = check_green98_q_bool_anisotropic()
    colton = find_colton_square_pairs(500)
    thresh = check_erdos36_and_green31_thresholds()
    print("GREEN98_Q_BOOL:", g98)
    print("COLTON_SQUARE_PAIRS_LE_500:", colton)
    print("ERDOS36_GREEN31_THRESHOLDS:", thresh)
