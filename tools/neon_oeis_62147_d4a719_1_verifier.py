#!/usr/bin/env python3
"""
COI=0 Independent Neon Blind Referee Verifier for OEIS-62147-D4A719-1
Package: PAKET-K4-NEON-HAKEM-CIRCUITS-20261206
Account: mulayimabi98 (Neon referee family)

Definition:
  C(n) (offset=1) is the total number of circuits (minimal dependent subsets)
  of the interval transversal matroid T_n on ground set
      E_n = { [a, d] : 1 <= a <= d <= n }.

Engines (all written from scratch, zero producer code read/copied):
  1. Motor A (n=1..6): Direct textbook bipartite-matching minimal dependent
     subset enumeration over all subsets of E_n of size 3..n+1.
  2. Motor B (n=1..15): Exact prefix-minimum Hall-slack envelope DP in
     arbitrary-precision Python int, computing primitive circuits P(m) and
     C(n) = sum_{m=2..n} (n - m + 1) * P(m).
  3. Motor C (OP-K4-SLACK-ENVELOPE-AUTOMATON-V1, n=1..21): Invariant-delta
     (delta = popcount(mask) - s_1) C11 unsigned __int128 automaton for
     b-file extension C(1..21), cross-checked against Motor B on n=1..15.
"""

from __future__ import annotations

import hashlib
import os
import subprocess
import tempfile
from itertools import combinations
from typing import List, Tuple

CLAIMED_C1_13 = [
    0,
    1,
    11,
    138,
    2254,
    46118,
    1131366,
    32272287,
    1047499983,
    38071770216,
    1530341409187,
    67362298464671,
    3220967737628196,
]


def _is_independent_dfs(intervals: Tuple[Tuple[int, int], ...]) -> bool:
    """Exact bipartite augmenting-path matching for interval SDR."""
    match_pt = {}
    for idx in range(len(intervals)):
        visited = 0

        def dfs(i: int) -> bool:
            nonlocal visited
            a, b = intervals[i]
            for x in range(a, b + 1):
                bit = 1 << x
                if not (visited & bit):
                    visited |= bit
                    if x not in match_pt or dfs(match_pt[x]):
                        match_pt[x] = i
                        return True
            return False

        if not dfs(idx):
            return False
    return True


def _is_independent_edf(intervals: Tuple[Tuple[int, int], ...]) -> bool:
    """Exact earliest-deadline-first greedy matching for intervals."""
    used = 0
    for a, b in sorted(intervals, key=lambda iv: (iv[1], iv[0])):
        assigned = False
        for x in range(a, b + 1):
            bit = 1 << x
            if not (used & bit):
                used |= bit
                assigned = True
                break
        if not assigned:
            return False
    return True


def motor_a_brute_force_circuits(max_n: int = 6) -> Tuple[List[int], List[int]]:
    """Direct minimal dependent subset enumeration for n=1..max_n."""
    c_vals: List[int] = []
    p_vals: List[int] = []
    for n in range(1, max_n + 1):
        intervals = [(a, b) for a in range(1, n + 1) for b in range(a, n + 1)]
        circuits = 0
        primitive = 0
        for k in range(3, n + 2):
            for comb in combinations(intervals, k):
                if not _is_independent_edf(comb):
                    if all(_is_independent_edf(comb[:i] + comb[i + 1 :]) for i in range(k)):
                        # Cross-check every detected circuit with textbook DFS matching
                        assert not _is_independent_dfs(comb)
                        assert all(
                            _is_independent_dfs(comb[:i] + comb[i + 1 :]) for i in range(k)
                        )
                        circuits += 1
                        if min(a for a, _ in comb) == 1 and max(b for _, b in comb) == n:
                            primitive += 1
        c_vals.append(circuits)
        p_vals.append(primitive)
    return c_vals, p_vals


def motor_b_hall_slack_dp_python(max_m: int = 13) -> Tuple[List[int], List[int]]:
    """
    Independent prefix-minimum Hall-slack envelope DP (pure Python int).
    State at step r: (s1, mask), where:
      - s1 = s(1, r) = r - c(1, r)
      - mask bit (u-2) = E(u, r) - E(u+1, r) in {0, 1} for u=2..r,
        with E(u, r) = min_{2 <= j <= u} s(j, r) and E(r+1, r) = 0.
    """
    dp = {(0, 0): 1, (1, 0): 1}
    p_map = [0, 0]
    for r in range(2, max_m + 1):
        bit_r = 1 << (r - 2)
        ndp = {}
        for (s1, mask), cnt in dp.items():
            key = (s1 + 1, mask | bit_r)
            ndp[key] = ndp.get(key, 0) + cnt
        for l_idx in range(r - 1):
            hi_mask = ~((1 << l_idx) - 1)
            nxt = {}
            for (s1, mask), cnt in ndp.items():
                nxt[(s1, mask)] = nxt.get((s1, mask), 0) + cnt
                if s1 >= 0:
                    rem = mask & hi_mask
                    if rem:
                        lowbit = rem & -rem
                        nkey = (s1 - 1, mask ^ lowbit)
                        nxt[nkey] = nxt.get(nkey, 0) + cnt
            ndp = nxt
        p_r = 0
        next_dp = {}
        for (s1, mask), cnt in ndp.items():
            if s1 == -1:
                p_r += cnt
            elif s1 >= 0:
                next_dp[(s1, mask)] = next_dp.get((s1, mask), 0) + cnt
            if s1 - 1 == -1:
                p_r += cnt
            elif s1 - 1 >= 0:
                next_dp[(s1 - 1, mask)] = next_dp.get((s1 - 1, mask), 0) + cnt
        p_map.append(p_r)
        dp = next_dp

    c_vals = [
        sum((n - m + 1) * p_map[m] for m in range(2, n + 1)) for n in range(1, max_m + 1)
    ]
    return c_vals, p_map[1:]


C_AUTOMATON_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;

static void print_u128(u128 x) {
    if (x == 0) { putchar('0'); return; }
    char buf[64];
    int idx = 0;
    while (x > 0) { buf[idx++] = '0' + (int)(x % 10); x /= 10; }
    while (idx > 0) putchar(buf[--idx]);
}

int main(int argc, char **argv) {
    int max_m = (argc > 1) ? atoi(argv[1]) : 21;
    int max_d = max_m + 2;
    u128 **dp = (u128 **)calloc(max_d, sizeof(u128 *));
    dp[0] = (u128 *)calloc(1, sizeof(u128));
    dp[1] = (u128 *)calloc(1, sizeof(u128));
    dp[0][0] = 1;
    dp[1][0] = 1;
    int cur_d_count = 2;

    u128 *P = (u128 *)calloc(max_m + 1, sizeof(u128));

    for (int r = 2; r <= max_m; r++) {
        size_t old_sz = (size_t)1 << (r - 2);
        size_t new_sz = (size_t)1 << (r - 1);
        uint32_t bit_r = (uint32_t)1 << (r - 2);
        int next_d_count = cur_d_count + 1;
        u128 **next_dp = NULL;
        if (r < max_m) {
            next_dp = (u128 **)calloc(max_d, sizeof(u128 *));
            for (int d = 0; d < next_d_count; d++) {
                next_dp[d] = (u128 *)calloc(new_sz, sizeof(u128));
            }
        }
        u128 *cur = (u128 *)malloc(new_sz * sizeof(u128));
        u128 *nxt = (u128 *)malloc(new_sz * sizeof(u128));
        u128 p_r = 0;

        for (int d_idx = 0; d_idx < cur_d_count; d_idx++) {
            int delta = d_idx - 1;
            if (!dp[d_idx]) continue;
            memset(cur, 0, new_sz * sizeof(u128));
            for (size_t m = 0; m < old_sz; m++) {
                u128 v = dp[d_idx][m];
                if (v) cur[m | bit_r] = v;
            }
            for (int l_idx = 0; l_idx < r - 1; l_idx++) {
                uint32_t hi_mask = ~(((uint32_t)1 << l_idx) - 1);
                memcpy(nxt, cur, new_sz * sizeof(u128));
                for (size_t m = 0; m < new_sz; m++) {
                    u128 v = cur[m];
                    if (!v) continue;
                    int pc = __builtin_popcount((uint32_t)m);
                    if (pc >= delta) {
                        uint32_t rem = (uint32_t)m & hi_mask;
                        if (rem) {
                            uint32_t lowbit = rem & (~rem + 1);
                            nxt[m ^ lowbit] += v;
                        }
                    }
                }
                u128 *tmp = cur; cur = nxt; nxt = tmp;
            }
            for (size_t m = 0; m < new_sz; m++) {
                u128 v = cur[m];
                if (!v) continue;
                int pc = __builtin_popcount((uint32_t)m);
                if (pc == delta - 1) p_r += v;
                else if (pc >= delta && r < max_m) next_dp[d_idx][m] += v;
                if (pc == delta) p_r += v;
                else if (pc >= delta + 1 && r < max_m) next_dp[d_idx + 1][m] += v;
            }
            free(dp[d_idx]);
        }
        free(cur); free(nxt); free(dp);
        dp = next_dp;
        cur_d_count = next_d_count;
        P[r] = p_r;
    }

    for (int n = 1; n <= max_m; n++) {
        u128 c_n = 0;
        for (int m = 2; m <= n; m++) c_n += (u128)(n - m + 1) * P[m];
        printf("%d ", n);
        print_u128(c_n);
        putchar(' ');
        print_u128(P[n]);
        putchar('\n');
    }
    free(P);
    return 0;
}
"""


def motor_c_slack_envelope_automaton_v1(max_n: int = 21) -> Tuple[List[int], List[int]]:
    """OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 (invariant-delta C11 u128)."""
    with tempfile.TemporaryDirectory(dir=os.getcwd()) as td:
        c_path = os.path.join(td, "automaton.c")
        bin_path = os.path.join(td, "automaton")
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(C_AUTOMATON_SOURCE)
        subprocess.run(["gcc", "-O3", c_path, "-o", bin_path], check=True)
        out = subprocess.check_output([bin_path, str(max_n)], text=True)
    c_vals, p_vals = [], []
    for line in out.strip().splitlines():
        _, c_s, p_s = line.split()
        c_vals.append(int(c_s))
        p_vals.append(int(p_s))
    return c_vals, p_vals


def main() -> None:
    c_a, p_a = motor_a_brute_force_circuits(6)
    assert c_a == CLAIMED_C1_13[:6], f"Motor A mismatch: {c_a}"
    print(f"[Motor A n=1..6] OK: C={c_a}, P={p_a}")

    c_b, p_b = motor_b_hall_slack_dp_python(15)
    assert c_b[:6] == c_a and p_b[:6] == p_a, "Motor B vs Motor A mismatch"
    assert c_b[:13] == CLAIMED_C1_13, f"Motor B vs Claimed mismatch: {c_b[:13]}"
    print(f"[Motor B n=1..15] OK: C(1..13) == CLAIMED (13/13), C(14)={c_b[13]}, C(15)={c_b[14]}")

    c_c, p_c = motor_c_slack_envelope_automaton_v1(21)
    assert c_c[:15] == c_b and p_c[:15] == p_b, "Motor C vs Motor B mismatch on n=1..15"
    print("[Motor C OP-K4-SLACK-ENVELOPE-AUTOMATON-V1 n=1..21] OK (15/15 parity with Python int)")
    for n, val in enumerate(c_c, start=1):
        print(f"{n} {val}")


if __name__ == "__main__":
    main()
