"""Neon COI=0 Independent Verifier for OEIS-64648-051E98-1.

Candidate: Bidirectional prefix-suffix coprime permutations of {1..n}:
  gcd(Sum_{i=1..k} p(i), p(k+1)) = 1 AND gcd(Sum_{i=k+1..n} p(i), p(k)) = 1 for all 1 <= k <= n-1.

Three independent algorithmic paradigms (no code shared with original submission):
  1) Direct brute-force over S_n (n = 1..8)
  2) Pruned recursive DFS backtracking (n = 1..11)
  3) Backward bitmask DP building suffix-to-prefix without mod-4 shortcut (n = 1..16)
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path
from typing import List

CLAIMED_1_15: List[int] = [
    1, 2, 0, 4, 8, 0, 56, 504, 0, 0, 65776, 833554, 0, 0, 397823396
]


def verify_bruteforce(n: int) -> int:
    ans = 0
    for p in itertools.permutations(range(1, n + 1)):
        ok = True
        for k in range(1, n):
            if math.gcd(sum(p[:k]), p[k]) != 1 or math.gcd(sum(p[k:]), p[k - 1]) != 1:
                ok = False
                break
        if ok:
            ans += 1
    return ans


def verify_pruned_dfs(n: int) -> int:
    total = n * (n + 1) // 2
    used = [False] * (n + 1)
    count = 0

    def rec(pos: int, pref: int) -> None:
        nonlocal count
        if pos == n:
            count += 1
            return
        for x in range(1, n + 1):
            if used[x]:
                continue
            if pos > 0 and math.gcd(pref, x) != 1:
                continue
            if pos < n - 1 and math.gcd(total - pref - x, x) != 1:
                continue
            used[x] = True
            rec(pos + 1, pref + x)
            used[x] = False

    rec(0, 0)
    return count


def verify_backward_dp(n: int) -> int:
    total = n * (n + 1) // 2
    full = (1 << n) - 1
    ssum = [0] * (1 << n)
    for m in range(1, 1 << n):
        b = m & -m
        ssum[m] = ssum[m ^ b] + b.bit_length()
    dp = [0] * (1 << n)
    for i in range(n):
        x = i + 1
        if n == 1 or math.gcd(total - x, x) == 1:
            dp[1 << i] = 1
    for m in range(1, full):
        c = dp[m]
        if not c:
            continue
        suff = ssum[m]
        rem = full ^ m
        while rem:
            b = rem & -rem
            x = b.bit_length()
            nm = m | b
            if math.gcd(suff, x) == 1 and (nm == full or math.gcd(total - suff - x, x) == 1):
                dp[nm] += c
            rem ^= b
    return dp[full]


def main() -> None:
    bf = [verify_bruteforce(n) for n in range(1, 9)]
    dfs = [verify_pruned_dfs(n) for n in range(1, 12)]
    bdp = [verify_backward_dp(n) for n in range(1, 17)]
    assert bf == bdp[:8], f"BF mismatch: {bf} vs {bdp[:8]}"
    assert dfs == bdp[:11], f"DFS mismatch: {dfs} vs {bdp[:11]}"
    assert bdp[:15] == CLAIMED_1_15, f"Claimed mismatch: {bdp[:15]} vs {CLAIMED_1_15}"
    assert all(v % 2 == 0 for v in bdp[1:]), "Reversal parity check failed"
    sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps({
        "aday_id": "OEIS-64648-051E98-1",
        "verifier": "veira8897 (Neon COI=0)",
        "script_sha256": sha,
        "bruteforce_1_8": bf,
        "pruned_dfs_1_11": dfs,
        "backward_dp_1_16": bdp,
        "match_1_15": True,
        "even_for_n_ge_2": True
    }, indent=2))


if __name__ == "__main__":
    main()
