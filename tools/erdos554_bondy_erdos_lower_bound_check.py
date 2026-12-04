# SPDX-License-Identifier: MIT
"""Independent verifier for the Bondy-Erdos (1973) / Erdos-Graham (1975)
multicolor odd-cycle Ramsey lower bound: n * 2^k + 1 <= R_k(C_{2n+1}).

Constructs the exact quotient-block bit-differentiation k-coloring on
V = {0, ..., n * 2^k - 1} matching formal/Erdos554LowerBound.lean and
verifies:
  1. Symmetry and range [0, k-1] on every unordered pair.
  2. Color 0 decomposes into 2^(k-1) disjoint cliques of size 2n < 2n+1
     (so no copy of C_{2n+1} exists in color 0).
  3. Every color c in 1..k-1 is bipartite (2-colorable), hence contains
     no odd cycle of any odd length, in particular no C_{2n+1}.
"""

from collections import deque
import json
import sys


def bondy_erdos_color(x: int, y: int, n: int, k: int) -> int:
    qx = x // (2 * n)
    qy = y // (2 * n)
    if qx == qy:
        return 0
    xor_val = qx ^ qy
    j = (xor_val & -xor_val).bit_length() - 1
    if not (0 <= j < k - 1):
        raise AssertionError(f"bit index out of range: j={j}, k={k}")
    return j + 1


def check_bipartite_and_max_component(adj: list[list[int]]) -> tuple[bool, int]:
    num_v = len(adj)
    side = [-1] * num_v
    is_bipartite = True
    max_comp = 0
    for start in range(num_v):
        if side[start] != -1:
            continue
        queue = deque([start])
        side[start] = 0
        comp_size = 0
        while queue:
            u = queue.popleft()
            comp_size += 1
            for v in adj[u]:
                if side[v] == -1:
                    side[v] = 1 - side[u]
                    queue.append(v)
                elif side[v] == side[u]:
                    is_bipartite = False
        if comp_size > max_comp:
            max_comp = comp_size
    return is_bipartite, max_comp


def verify_grid(cases: list[tuple[int, int]]) -> list[dict]:
    summary = []
    for n, k in cases:
        num_v = n * (2 ** k)
        odd_len = 2 * n + 1
        adjs = [[[] for _ in range(num_v)] for _ in range(k)]
        for x in range(num_v):
            for y in range(x + 1, num_v):
                c1 = bondy_erdos_color(x, y, n, k)
                c2 = bondy_erdos_color(y, x, n, k)
                if c1 != c2 or not (0 <= c1 < k):
                    raise AssertionError(f"invalid color at ({x},{y}): {c1}, {c2}")
                adjs[c1][x].append(y)
                adjs[c1][y].append(x)
        _, max_c0 = check_bipartite_and_max_component(adjs[0])
        if max_c0 != 2 * n or max_c0 >= odd_len:
            raise AssertionError(f"color 0 max_comp={max_c0} expected {2*n} < {odd_len}")
        for c in range(1, k):
            is_bip, _ = check_bipartite_and_max_component(adjs[c])
            if not is_bip:
                raise AssertionError(f"color {c} not bipartite for (n={n}, k={k})")
        summary.append({
            "n": n,
            "k": k,
            "cycle_len": odd_len,
            "vertices": num_v,
            "lower_bound": num_v + 1,
            "color0_max_component": max_c0,
            "higher_colors_bipartite": True,
            "status": "PASS",
        })
    return summary


def main() -> int:
    cases = [
        (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 1), (2, 2), (2, 3), (2, 4),
        (3, 1), (3, 2), (3, 3),
        (4, 1), (4, 2), (5, 2),
    ]
    rows = verify_grid(cases)
    print(json.dumps({"checked_cases": len(rows), "all_pass": True, "rows": rows}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
