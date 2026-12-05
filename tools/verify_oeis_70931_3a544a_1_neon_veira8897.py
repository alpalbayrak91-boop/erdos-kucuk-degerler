#!/usr/bin/env python3
"""COI=0 Independent Neon Referee Verification for OEIS-70931-3A544A-1.

Sequence definition:
  Sum of ground-state minimum frustration cuts (frustration index) over all 2^n
  switching-equivalence (Toulouse syndrome) classes of signed wheel graphs W_n (n >= 3).

Written completely from scratch without reading producer or Carbon referee code.
Referee account: veira8897 (Neon family, COI=0).
"""

from collections import defaultdict
import hashlib
import json
from itertools import product
from pathlib import Path


def brute_force_sum(n: int) -> int:
    """O(n * 4^n) exact brute-force over all 2^n syndromes and 2^n spin configs."""
    total = 0
    for s in product((0, 1), repeat=n):
        best = 2 * n
        for u in product((0, 1), repeat=n):
            cost = sum(u) + sum(s[i] ^ u[i] ^ u[(i + 1) % n] for i in range(n))
            if cost < best:
                best = cost
        total += best
    return total


def cyclic_dp_single(s: tuple[int, ...]) -> int:
    """O(n) exact cyclic DP for one syndrome s in {0,1}^n."""
    n = len(s)
    best = 2 * n
    for u0 in (0, 1):
        dp0, dp1 = (0, 10**9) if u0 == 0 else (10**9, 1)
        for i in range(1, n):
            si = s[i - 1]
            ndp0 = min(dp0 + si, dp1 + (1 - si))
            ndp1 = min(dp0 + 1 + (1 - si), dp1 + 1 + si)
            dp0, dp1 = ndp0, ndp1
        slast = s[n - 1]
        c0 = dp0 + (slast ^ u0)
        c1 = dp1 + (slast ^ 1 ^ u0)
        best = min(best, c0, c1)
    return best


def cyclic_dp_sum(n: int) -> int:
    """O(n * 2^n) exact sum over all 2^n syndromes."""
    return sum(cyclic_dp_single(s) for s in product((0, 1), repeat=n))


def transfer_automaton_sum(n: int) -> tuple[int, int]:
    """O(n) exact sum via finite-state DP-profile transfer automaton (13 states for n >= 6)."""
    states: dict[tuple[int, int, int], list[int]] = defaultdict(lambda: [0, 0])
    for s0 in (0, 1):
        dp0_0, dp0_1 = s0, 2 - s0
        dp1_0, dp1_1 = 2 - s0, 2 + s0
        base = dp0_0
        st = (dp0_1 - base, dp1_0 - base, dp1_1 - base)
        states[st][0] += 1
        states[st][1] += base

    for _ in range(2, n):
        nstates: dict[tuple[int, int, int], list[int]] = defaultdict(lambda: [0, 0])
        for (a01, a10, a11), (cnt, sbase) in states.items():
            for s in (0, 1):
                ndp0_0 = min(s, a01 + (1 - s))
                ndp0_1 = min(1 + (1 - s), a01 + 1 + s)
                ndp1_0 = min(a10 + s, a11 + (1 - s))
                ndp1_1 = min(a10 + 1 + (1 - s), a11 + 1 + s)
                shift = ndp0_0
                nst = (ndp0_1 - shift, ndp1_0 - shift, ndp1_1 - shift)
                nstates[nst][0] += cnt
                nstates[nst][1] += sbase + cnt * shift
        states = nstates

    total = 0
    total_cnt = 0
    for (a01, a10, a11), (cnt, sbase) in states.items():
        for slast in (0, 1):
            c0 = min(slast, a01 + (1 - slast))
            c1 = min(a10 + (1 - slast), a11 + slast)
            best = min(c0, c1)
            total += sbase + cnt * best
            total_cnt += cnt
    assert total_cnt == (1 << n)
    return total, len(states)


def closed_form(n: int) -> int:
    if n % 2 == 0:
        num = n * (2 ** (n + 1) + 1)
    else:
        num = n * (2 ** (n + 1) - 1) + 3
    assert num % 6 == 0, f"Divisibility by 6 failed at n={n}"
    return num // 6


def main() -> None:
    expected_3_15 = [
        8, 22, 53, 129, 298, 684, 1535, 3415, 7508, 16386, 35497, 76461, 163838
    ]
    expected_3_20 = expected_3_15 + [349528, 742739, 1572867, 3320488, 6990510]

    # 1) Brute force n=3..9
    for idx, n in enumerate(range(3, 10)):
        bf = brute_force_sum(n)
        cf = closed_form(n)
        assert bf == cf == expected_3_15[idx], f"BF mismatch at n={n}: {bf} vs {cf}"

    # 2) Cyclic DP over all 2^n syndromes n=3..15
    dp_terms = []
    for idx, n in enumerate(range(3, 16)):
        val = cyclic_dp_sum(n)
        cf = closed_form(n)
        assert val == cf == expected_3_15[idx], f"DP mismatch at n={n}: {val} vs {cf}"
        dp_terms.append(val)

    # 3) Exact 13-state transfer automaton n=3..25
    ta_terms = []
    for n in range(3, 26):
        val, nst = transfer_automaton_sum(n)
        cf = closed_form(n)
        assert val == cf, f"Transfer automaton mismatch at n={n}: {val} vs {cf}"
        if n <= 20:
            assert val == expected_3_20[n - 3]
        ta_terms.append((n, val, nst))

    # 4) Divisibility by 6 check for n=3..500
    for n in range(3, 501):
        closed_form(n)

    script_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    summary = {
        "aday_id": "OEIS-70931-3A544A-1",
        "referee_family": "neon",
        "referee_account": "veira8897",
        "offset": "3,1",
        "verified_n3_15": dp_terms,
        "verified_n3_20": [v for n, v, _ in ta_terms if n <= 20],
        "automaton_state_count_n6_25": sorted({nst for n, _, nst in ta_terms if n >= 6}),
        "script_sha256": script_sha,
        "status": "ALL_PASS",
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
