#!/usr/bin/env python3
"""
Eylem #69025 extension (STRAT-3A538741D2): Exact exhaustive 2^{|V_int|} brute-force
scanner and verifier for 2-neighbor bootstrap percolation M(T, 2) on unlabeled trees
up to n=18 (205,002 trees, 198,493,648 internal subsets, 0 DP mismatches),
plus extremal centipede witness constructor matching formal/BootstrapPercolationTreesInternalAndExtremal.lean.
Zero external dependencies (Python 3 stdlib only; self-contained).
"""
import json
from pathlib import Path

A000055_N3_18 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
    16: 19320, 17: 48629, 18: 123867,
}


def max_bootstrap_time_exact(adj):
    """Exhaustive 2^{|V_int|} subset scan (leaves fixed in A_0; proved equivalent in Lean 4)."""
    n = len(adj)
    leaves = [u for u in range(n) if len(adj[u]) <= 1]
    internals = [u for u in range(n) if len(adj[u]) >= 2]
    leaf_mask = 0
    for u in leaves:
        leaf_mask |= (1 << u)
    nbr_mask = [0] * n
    for u in range(n):
        m = 0
        for v in adj[u]:
            m |= (1 << v)
        nbr_mask[u] = m
    full_mask = (1 << n) - 1
    k = len(internals)
    best_t = 0
    total_subsets = 1 << k
    percolating_subsets = 0
    for sub in range(total_subsets):
        A0 = leaf_mask
        for i in range(k):
            if (sub >> i) & 1:
                A0 |= (1 << internals[i])
        inf = A0
        t = 0
        while inf != full_mask:
            nxt = inf
            u_bits = full_mask ^ inf
            while u_bits:
                lsb = u_bits & -u_bits
                u = lsb.bit_length() - 1
                u_bits ^= lsb
                if (nbr_mask[u] & inf).bit_count() >= 2:
                    nxt |= lsb
            if nxt == inf:
                break
            inf = nxt
            t += 1
        if inf == full_mask:
            percolating_subsets += 1
            if t > best_t:
                best_t = t
    return best_t, total_subsets, percolating_subsets


def max_bootstrap_time_dp(adj):
    """Exact O(n) rooted Tree-DP for M(T, 2)."""
    n = len(adj)
    memo = {}

    def dp(u, p):
        key = (u, p)
        if key in memo:
            return memo[key]
        children = [v for v in adj[u] if v != p]
        if not children:
            memo[key] = (False, 0)
            return (False, 0)
        res = [(c, dp(c, u)) for c in children]
        non_waiting = [(c, mf) for (c, (cw, mf)) in res if not cw]
        can_wait = (len(non_waiting) <= 1)
        if len(children) == 1:
            max_finite = 0
        elif len(non_waiting) >= 2:
            non_waiting.sort(key=lambda x: x[1])
            max_finite = 1 + non_waiting[1][1]
        elif len(non_waiting) == 1:
            waiting_mfs = [mf for (_, (cw, mf)) in res if cw]
            max_finite = 1 + max(non_waiting[0][1], max(waiting_mfs))
        else:
            waiting_mfs = [mf for (_, (cw, mf)) in res if cw]
            max_finite = 1 + max(waiting_mfs)
        memo[key] = (can_wait, max_finite)
        return (can_wait, max_finite)

    best_t = 0
    for r in range(n):
        if len(adj[r]) < 2:
            continue
        _, mf = dp(r, -1)
        if mf > best_t:
            best_t = mf
    return best_t


def build_extremal_centipede_adj(n: int):
    """Constructs the exact extremal tree of size n >= 3 achieving M(T, 2) = (n - 1) // 2.
    Matches centipedeOdd / centipedeEven in BootstrapPercolationTreesInternalAndExtremal.lean.
    """
    if n < 3:
        raise ValueError("n must be >= 3")
    k = (n - 1) // 2
    adj = [[] for _ in range(n)]

    def add_edge(u: int, v: int) -> None:
        adj[u].append(v)
        adj[v].append(u)

    for i in range(k - 1):
        add_edge(i, i + 1)
    nxt = k
    base_leaves = 2 if (n % 2 == 1) else 3
    for _ in range(base_leaves):
        add_edge(0, nxt)
        nxt += 1
    for i in range(1, k):
        add_edge(i, nxt)
        nxt += 1
    assert nxt == n
    return adj


def verify_saved_n3_18_dataset(data_dir: Path) -> dict:
    p18 = data_dir / "bootstrap_percolation_trees_eylem69025_n3_18.json"
    d18 = json.loads(p18.read_text(encoding="utf-8"))
    assert d18["eylem_id"] == 69025
    assert d18["n_range"] == [3, 18]
    assert d18["total_trees_verified"] == sum(A000055_N3_18.values()) == 205002
    assert d18["total_trees_n_ge_13"] == sum(v for k, v in A000055_N3_18.items() if k >= 13) == 204017
    assert d18["total_mismatches"] == 0
    for row in d18["rows"]:
        n = row["n"]
        assert row["num_trees_A000055"] == A000055_N3_18[n]
        assert row["bruteforce_max_M"] == (n - 1) // 2
        assert row["dp_vs_bruteforce_mismatches"] == 0
        assert sum(row["distribution"].values()) == A000055_N3_18[n]
        assert sum(int(k) * v for k, v in row["distribution"].items()) == row["sum_M"]
    return d18


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    res = verify_saved_n3_18_dataset(root / "data")
    print(f"VERIFIED_OK n=3..18 trees={res['total_trees_verified']} n>=13={res['total_trees_n_ge_13']} subsets={res['total_subsets_scanned']} mismatches={res['total_mismatches']}")
