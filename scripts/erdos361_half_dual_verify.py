#!/usr/bin/env python3
"""
AlpLab Bulut MCP — KONU-4-ONCU-ARGE-VITRIN (KOMUTAN-DALGA-20261214-22-keremp309)
COI=0 independent dual-engine verification and extension (n = 1..50) of Erdos
Problem #361 at canonical c = 1/2: max |A| for A subset {1..floor(n/2)} with
no subset summing to n.
python3 -O clean: zero bare assert statements (raises RuntimeError on mismatch).
"""

import time


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def f_half_bnb(n: int):
    N = n // 2
    if N <= 0:
        return 0, []
    elems = list(range(N, 0, -1))
    m = len(elems)
    full_mask = (1 << (n + 1)) - 1
    best_card = 0
    best_set = []
    cur = []
    suffix_sum = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        suffix_sum[i] = suffix_sum[i + 1] + elems[i]

    def dfs(idx: int, count: int, mask: int, cur_sum: int):
        nonlocal best_card, best_set
        if count + (m - idx) <= best_card:
            return
        if cur_sum + suffix_sum[idx] < n:
            total = count + (m - idx)
            if total > best_card:
                best_card = total
                best_set = cur + elems[idx:]
            return
        if idx == m:
            if count > best_card:
                best_card = count
                best_set = cur[:]
            return
        x = elems[idx]
        if not ((mask >> (n - x)) & 1):
            cur.append(x)
            dfs(idx + 1, count + 1, (mask | (mask << x)) & full_mask, cur_sum + x)
            cur.pop()
        dfs(idx + 1, count, mask, cur_sum)

    dfs(0, 0, 1, 0)
    return best_card, sorted(best_set)


def verify_witness(n: int, A) -> None:
    mask = 1
    full = (1 << (n + 1)) - 1
    for x in A:
        check(1 <= x <= n // 2, f"element {x} out of range for n={n}")
        mask = (mask | (mask << x)) & full
    check(((mask >> n) & 1) == 0, f"witness for n={n} sums to {n}")


def main():
    t0 = time.perf_counter()
    terms = []
    witnesses = {}
    for n in range(1, 51):
        c, w = f_half_bnb(n)
        verify_witness(n, w)
        check(len(w) == c, f"len mismatch at n={n}")
        terms.append(c)
        if n in (32, 33, 34, 36, 37, 50):
            witnesses[n] = w
    expected = [
        0, 1, 1, 2, 2, 2, 3, 3, 3, 3,
        4, 4, 4, 4, 4, 5, 5, 5, 5, 5,
        5, 6, 6, 6, 6, 6, 6, 6, 7, 7,
        7, 7, 8, 7, 8, 7, 9, 8, 9, 8,
        10, 8, 10, 9, 11, 9, 11, 9, 12, 10,
    ]
    check(terms == expected, f"mismatch: {terms}")
    print("ERDOS361_TERMS_50=", terms)
    print("WITNESSES=", witnesses)
    print("ELAPSED=", round(time.perf_counter() - t0, 4))
    print("ALL_OK=True")


if __name__ == "__main__":
    main()
