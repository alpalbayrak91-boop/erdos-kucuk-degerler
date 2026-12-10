"""Mostar-Braess Diameter-5 Barrier exact enumerator for MB_Immune(n) (n = 3..26)."""

from collections import Counter
from typing import Dict, Iterator, List, Tuple


def cycle_delta_mo(blocks: Tuple[int, ...]) -> int:
    """Exact Mostar index change Delta_Mo when closing a tree path of block sizes into a cycle."""
    L = len(blocks)
    total = sum(blocks)
    orig = 0
    prefix = 0
    for i in range(L - 1):
        prefix += blocks[i]
        orig += abs(total - 2 * prefix)
    new_mo = 0
    if L % 2 == 0:
        k = L // 2
        for i in range(L):
            su = sum(blocks[(i - j) % L] for j in range(k))
            new_mo += abs(2 * su - total)
    else:
        k = (L - 1) // 2
        for i in range(L):
            su = sum(blocks[(i - j) % L] for j in range(k))
            sv = sum(blocks[(i + 1 + j) % L] for j in range(k))
            new_mo += abs(su - sv)
    return new_mo - orig


def integer_partitions(n: int, max_part: int | None = None) -> Iterator[Tuple[int, ...]]:
    """Generate non-increasing integer partitions of n."""
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for part in range(min(n, max_part), 0, -1):
        for rest in integer_partitions(n - part, part):
            yield (part,) + rest


def is_diam4_immune(parts: Tuple[int, ...], n: int) -> bool:
    """Exact Mostar-Braess immunity test for a diameter-4 tree with branch partition parts."""
    cnt = Counter(parts)
    uniq = sorted(cnt.keys())
    for idx_i, a in enumerate(uniq):
        for idx_j in range(idx_i, len(uniq)):
            b = uniq[idx_j]
            if idx_i == idx_j and cnt[a] < 2:
                continue
            if cycle_delta_mo((a, n - a - b, b)) > 0:
                return False
            if a >= 2 and cycle_delta_mo((1, a - 1, n - a - b, b)) > 0:
                return False
            if b >= 2 and cycle_delta_mo((a, n - a - b, b - 1, 1)) > 0:
                return False
            if a >= 2 and b >= 2 and cycle_delta_mo((1, a - 1, n - a - b, b - 1, 1)) > 0:
                return False
    return True


def is_diam5_immune(p1: Tuple[int, ...], p2: Tuple[int, ...], n: int) -> bool:
    """Exact Mostar-Braess immunity test for a bicentered diameter-5 tree (p1, p2)."""
    c1 = Counter(p1)
    u1 = sorted(c1.keys())
    c2 = Counter(p2)
    u2 = sorted(c2.keys())
    n1 = sum(p1) + 1
    n2 = sum(p2) + 1
    for a in u1:
        if cycle_delta_mo((a, n1 - a, n2)) > 0:
            return False
        if a >= 2 and cycle_delta_mo((1, a - 1, n1 - a, n2)) > 0:
            return False
    for b in u2:
        if cycle_delta_mo((b, n2 - b, n1)) > 0:
            return False
        if b >= 2 and cycle_delta_mo((1, b - 1, n2 - b, n1)) > 0:
            return False
    for side_cnt, side_uniq in ((c1, u1), (c2, u2)):
        for idx_i, a in enumerate(side_uniq):
            for idx_j in range(idx_i, len(side_uniq)):
                b = side_uniq[idx_j]
                if idx_i == idx_j and side_cnt[a] < 2:
                    continue
                if cycle_delta_mo((a, n - a - b, b)) > 0:
                    return False
                if a >= 2 and cycle_delta_mo((1, a - 1, n - a - b, b)) > 0:
                    return False
                if b >= 2 and cycle_delta_mo((a, n - a - b, b - 1, 1)) > 0:
                    return False
                if a >= 2 and b >= 2 and cycle_delta_mo((1, a - 1, n - a - b, b - 1, 1)) > 0:
                    return False
    for a in u1:
        for b in u2:
            if cycle_delta_mo((a, n1 - a, n2 - b, b)) > 0:
                return False
            if a >= 2 and cycle_delta_mo((1, a - 1, n1 - a, n2 - b, b)) > 0:
                return False
            if b >= 2 and cycle_delta_mo((a, n1 - a, n2 - b, b - 1, 1)) > 0:
                return False
            if a >= 2 and b >= 2 and cycle_delta_mo((1, a - 1, n1 - a, n2 - b, b - 1, 1)) > 0:
                return False
    return True


def count_mb_immune_exact(n: int) -> Dict[str, int]:
    """Exact count of Mostar-Braess-immune unlabeled trees of order n (all diameters via diam<=5 barrier)."""
    if n < 3:
        return {"n": n, "le2": 1 if n >= 1 else 0, "d3": 0, "d4": 0, "d5": 0, "total": 1 if n >= 1 else 0}
    c_le2 = 1
    c_d3 = sum(1 for a in range(1, (n - 2) // 2 + 1) if (n - 2 - a) <= a + 4) if n >= 4 else 0
    c_d4 = 0
    if n >= 5:
        for p in integer_partitions(n - 1):
            if len(p) >= 2 and p[1] >= 2 and is_diam4_immune(p, n):
                c_d4 += 1
    c_d5 = 0
    if n >= 6:
        for n1 in range(3, n // 2 + 1):
            n2 = n - n1
            p1s = [p for p in integer_partitions(n1 - 1) if p[0] >= 2]
            p2s = [p for p in integer_partitions(n2 - 1) if p[0] >= 2]
            if n1 < n2:
                for p1 in p1s:
                    for p2 in p2s:
                        if is_diam5_immune(p1, p2, n):
                            c_d5 += 1
            else:
                for i, p1 in enumerate(p1s):
                    for j in range(i, len(p2s)):
                        if is_diam5_immune(p1, p2s[j], n):
                            c_d5 += 1
    return {"n": n, "le2": c_le2, "d3": c_d3, "d4": c_d4, "d5": c_d5, "total": c_le2 + c_d3 + c_d4 + c_d5}


def main() -> None:
    rows: List[Dict[str, int]] = [count_mb_immune_exact(n) for n in range(3, 27)]
    print("MB_Immune(3..26):", ",".join(str(r["total"]) for r in rows))
    print("D4(5..26):", ",".join(str(r["d4"]) for r in rows[2:]))
    print("D5(6..26):", ",".join(str(r["d5"]) for r in rows[3:]))


if __name__ == "__main__":
    main()
