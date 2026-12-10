"""Fast exact MB_Immune(n) enumerator up to n=36 using the proven diam<=5 barrier and D5(n) uniqueness."""

from typing import Dict, List
from tools.k10_mostar_immune_diam5_barrier import integer_partitions, is_diam4_immune


def count_mb_immune_fast(n: int) -> Dict[str, int]:
    """Exact count of Mostar-Braess-immune unlabeled trees of order n.

    Proven complete over all A000055(n) trees via:
    - diam <= 2: 1 (star K_{1, n-1}, n >= 3)
    - diam = 3: exact double-star law b <= a + 4
    - diam = 4: exact partition scan over n - 1
    - diam = 5: D5(n) = 1 iff even n >= 14 (uniquely B_{p, q}), else 0 (Konu10MostarDiam5Uniqueness.lean)
    - diam >= 6: 0 for all n (Konu10MostarImmuneDiam5Barrier.lean)
    """
    if n < 3:
        return {"n": n, "le2": 1 if n >= 1 else 0, "d3": 0, "d4": 0, "d5": 0, "total": 1 if n >= 1 else 0}
    c_le2 = 1
    c_d3 = sum(1 for a in range(1, (n - 2) // 2 + 1) if (n - 2 - a) <= a + 4) if n >= 4 else 0
    c_d4 = 0
    if n >= 5:
        for p in integer_partitions(n - 1):
            if len(p) >= 2 and p[1] >= 2 and is_diam4_immune(p, n):
                c_d4 += 1
    c_d5 = 1 if (n >= 14 and n % 2 == 0) else 0
    return {"n": n, "le2": c_le2, "d3": c_d3, "d4": c_d4, "d5": c_d5, "total": c_le2 + c_d3 + c_d4 + c_d5}


def main() -> None:
    rows: List[Dict[str, int]] = [count_mb_immune_fast(n) for n in range(3, 37)]
    print("MB_Immune(3..36):", ",".join(str(r["total"]) for r in rows))
    print("D4(5..36):", ",".join(str(r["d4"]) for r in rows[2:]))


if __name__ == "__main__":
    main()
