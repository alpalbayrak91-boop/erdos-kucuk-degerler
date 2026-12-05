#!/usr/bin/env python3
"""Erdos Problem #1032: Consecutive 4-Regular 4-Critical Seed Basis (n = 12..22)
and Constructive All-Order Hajos Semigroup Builder (forall n >= 12).

Closes all 18 open orders in [15, 55] (15..22, 28..33, 41..44) left below n = 56
by the 3-seed {12, 13, 14} Hajos semigroup construction on erdosproblemaday.com/report/1032,
lowering the explicit minimum-degree-4 threshold from n >= 56 to the sharp bound n >= 12.
"""

from __future__ import annotations
import hashlib
import json
from typing import Dict, List, Optional, Sequence, Tuple

Edge = Tuple[int, int]

SEEDS_12_TO_22: Dict[int, List[Edge]] = {
    12: [(0, 5), (0, 6), (0, 8), (0, 9), (1, 2), (1, 3), (1, 7), (1, 10), (2, 4), (2, 5), (2, 9), (3, 4), (3, 7), (3, 11), (4, 8), (4, 9), (5, 8), (5, 11), (6, 7), (6, 10), (6, 11), (7, 9), (8, 10), (10, 11)],
    13: [(0, 1), (0, 5), (0, 8), (0, 12), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (2, 10), (3, 4), (3, 8), (3, 11), (4, 5), (4, 9), (4, 12), (5, 6), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (9, 10), (10, 11), (11, 12)],
    14: [(0, 1), (0, 6), (0, 7), (0, 10), (1, 2), (1, 8), (1, 11), (2, 3), (2, 9), (2, 12), (3, 4), (3, 10), (3, 13), (4, 5), (4, 7), (4, 11), (5, 6), (5, 8), (5, 12), (6, 9), (6, 13), (7, 9), (7, 12), (8, 10), (8, 13), (9, 11), (10, 12), (11, 13)],
    15: [(0, 1), (0, 2), (0, 8), (0, 10), (1, 2), (1, 7), (1, 12), (2, 3), (2, 14), (3, 4), (3, 8), (3, 11), (4, 6), (4, 11), (4, 12), (5, 6), (5, 8), (5, 10), (5, 14), (6, 7), (6, 9), (7, 12), (7, 13), (8, 12), (9, 10), (9, 11), (9, 13), (10, 14), (11, 13), (13, 14)],
    16: [(0, 3), (0, 4), (0, 9), (0, 13), (1, 3), (1, 5), (1, 6), (1, 7), (2, 8), (2, 10), (2, 12), (2, 15), (3, 8), (3, 12), (4, 10), (4, 11), (4, 14), (5, 7), (5, 13), (5, 14), (6, 9), (6, 11), (6, 13), (7, 8), (7, 9), (8, 14), (9, 12), (10, 11), (10, 12), (11, 15), (13, 15), (14, 15)],
    17: [(0, 2), (0, 7), (0, 10), (0, 11), (1, 4), (1, 5), (1, 12), (1, 14), (2, 3), (2, 4), (2, 5), (3, 14), (3, 15), (3, 16), (4, 7), (4, 8), (5, 11), (5, 13), (6, 10), (6, 11), (6, 12), (6, 13), (7, 13), (7, 15), (8, 9), (8, 12), (8, 13), (9, 10), (9, 14), (9, 16), (10, 16), (11, 15), (12, 15), (14, 16)],
    18: [(0, 2), (0, 6), (0, 7), (0, 8), (1, 3), (1, 11), (1, 15), (1, 17), (2, 3), (2, 4), (2, 6), (3, 4), (3, 15), (4, 11), (4, 14), (5, 6), (5, 9), (5, 14), (5, 16), (6, 16), (7, 8), (7, 13), (7, 15), (8, 16), (8, 17), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (10, 13), (11, 17), (12, 15), (12, 16), (13, 14), (13, 17)],
    19: [(0, 2), (0, 12), (0, 13), (0, 14), (1, 2), (1, 7), (1, 11), (1, 13), (2, 13), (2, 14), (3, 9), (3, 11), (3, 12), (3, 15), (4, 6), (4, 10), (4, 17), (4, 18), (5, 6), (5, 11), (5, 16), (5, 17), (6, 7), (6, 9), (7, 14), (7, 16), (8, 9), (8, 10), (8, 15), (8, 16), (9, 11), (10, 12), (10, 16), (12, 18), (13, 17), (14, 15), (15, 18), (17, 18)],
    20: [(0, 1), (0, 9), (0, 10), (0, 14), (1, 2), (1, 11), (1, 15), (2, 3), (2, 12), (2, 16), (3, 4), (3, 13), (3, 17), (4, 5), (4, 14), (4, 18), (5, 6), (5, 15), (5, 19), (6, 7), (6, 10), (6, 16), (7, 8), (7, 11), (7, 17), (8, 9), (8, 12), (8, 18), (9, 13), (9, 19), (10, 12), (10, 18), (11, 13), (11, 19), (12, 14), (13, 15), (14, 16), (15, 17), (16, 18), (17, 19)],
    21: [(0, 1), (0, 5), (0, 9), (0, 12), (1, 6), (1, 8), (1, 19), (2, 13), (2, 14), (2, 16), (2, 17), (3, 5), (3, 6), (3, 7), (3, 18), (4, 7), (4, 15), (4, 16), (4, 19), (5, 9), (5, 20), (6, 16), (6, 17), (7, 15), (7, 19), (8, 9), (8, 11), (8, 18), (9, 10), (10, 13), (10, 15), (10, 18), (11, 12), (11, 14), (11, 19), (12, 14), (12, 18), (13, 14), (13, 20), (15, 20), (16, 17), (17, 20)],
    22: [(0, 1), (0, 10), (0, 11), (0, 14), (1, 2), (1, 12), (1, 15), (2, 3), (2, 13), (2, 16), (3, 4), (3, 14), (3, 17), (4, 5), (4, 15), (4, 18), (5, 6), (5, 16), (5, 19), (6, 7), (6, 17), (6, 20), (7, 8), (7, 18), (7, 21), (8, 9), (8, 11), (8, 19), (9, 10), (9, 12), (9, 20), (10, 13), (10, 21), (11, 13), (11, 20), (12, 14), (12, 21), (13, 15), (14, 16), (15, 17), (16, 18), (17, 19), (18, 20), (19, 21)],
}

MISSING_ORDERS_BELOW_56: Tuple[int, ...] = (
    15, 16, 17, 18, 19, 20, 21, 22,
    28, 29, 30, 31, 32, 33,
    41, 42, 43, 44,
)


def to_graph6(n: int, edges: Sequence[Edge]) -> str:
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
    bits: List[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append(adj[i][j])
    while len(bits) % 6 != 0:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k : k + 6]:
            val = (val << 1) | b
        out.append(chr(val + 63))
    return "".join(out)


def dsatur_3color(n: int, edges: Sequence[Edge]) -> Optional[List[int]]:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    colors = [-1] * n
    avail = [7] * n

    def bt(cnt: int) -> bool:
        if cnt == n:
            return True
        bv, bc, bd = -1, 4, -1
        for v in range(n):
            if colors[v] == -1:
                m = avail[v]
                if m == 0:
                    return False
                c = m.bit_count()
                if c < bc or (c == bc and (bv == -1 or v < bv)):
                    bc, bv = c, v
                    if c == 1:
                        break
        m = avail[bv]
        max_c = 1 if cnt == 0 else 3
        for c in range(max_c):
            bit = 1 << c
            if m & bit:
                colors[bv] = c
                changed: List[int] = []
                ok = True
                nb = adj[bv]
                while nb:
                    lsb = nb & -nb
                    u = lsb.bit_length() - 1
                    nb ^= lsb
                    if colors[u] == -1 and (avail[u] & bit):
                        avail[u] &= ~bit
                        changed.append(u)
                        if avail[u] == 0:
                            ok = False
                            break
                if ok and bt(cnt + 1):
                    return True
                for u in changed:
                    avail[u] |= bit
                colors[bv] = -1
        return False

    if bt(0):
        for u, v in edges:
            assert 0 <= colors[u] < 3 and 0 <= colors[v] < 3 and colors[u] != colors[v]
        return colors
    return None


def fixed_order_3color(n: int, edges: Sequence[Edge]) -> bool:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    degs = sorted(range(n), key=lambda x: adj[x].bit_count(), reverse=True)
    col = [-1] * n

    def rec(idx: int) -> bool:
        if idx == n:
            return True
        v = degs[idx]
        used = 0
        nb = adj[v]
        while nb:
            lsb = nb & -nb
            u = lsb.bit_length() - 1
            nb ^= lsb
            if col[u] != -1:
                used |= 1 << col[u]
        max_c = 1 if idx == 0 else 3
        for c in range(max_c):
            if not ((used >> c) & 1):
                col[v] = c
                if rec(idx + 1):
                    return True
                col[v] = -1
        return False

    return rec(0)


def verify_4_critical(n: int, edges: Sequence[Edge], check_dual: bool = False) -> Dict[str, object]:
    norm = [(min(u, v), max(u, v)) for u, v in edges]
    assert len(norm) == len(set(norm)), "duplicate edge"
    degs = [0] * n
    for u, v in norm:
        assert 0 <= u < v < n, "vertex out of bounds"
        degs[u] += 1
        degs[v] += 1
    c_full = dsatur_3color(n, norm)
    assert c_full is None, f"graph n={n} is 3-colorable"
    if check_dual:
        assert not fixed_order_3color(n, norm), f"dual solver mismatch on n={n}"
    for idx in range(len(norm)):
        sub = norm[:idx] + norm[idx + 1 :]
        w = dsatur_3color(n, sub)
        assert w is not None, f"edge {norm[idx]} not critical at n={n}"
    return {
        "n": n,
        "m": len(norm),
        "min_deg": min(degs),
        "max_deg": max(degs),
        "is_4_regular": min(degs) == 4 and max(degs) == 4,
        "is_4_critical": True,
        "graph6": to_graph6(n, norm),
    }


def shift_v(n1: int, v: int) -> int:
    return 0 if v == 0 else n1 + v - 1


def hajos_join_with_seed12(n2: int, edges2: Sequence[Edge]) -> Tuple[int, List[Edge]]:
    """Exact mirror of `joinWithS12` in `Erdos1032AllOrdersGe12FourCriticalSoundness.lean`."""
    s12 = SEEDS_12_TO_22[12]
    assert s12[0] == (0, 5) and s12[1] == (0, 6)
    tail12 = s12[2:]
    assert edges2[0][0] == 0
    y2 = edges2[0][1]
    rest2 = edges2[1:]
    bridge = (5, shift_v(12, y2))
    mapped2 = [(shift_v(12, u), shift_v(12, v)) for u, v in rest2]
    joined = [(0, 6), bridge] + tail12 + mapped2
    return 12 + n2 - 1, joined


def build_erdos1032_graph(n: int) -> Tuple[int, List[Edge]]:
    if n < 12:
        raise ValueError("n must be >= 12")
    q, r = divmod(n - 12, 11)
    cur_n = 12 + r
    cur_edges = list(SEEDS_12_TO_22[cur_n])
    for _ in range(q):
        cur_n, cur_edges = hajos_join_with_seed12(cur_n, cur_edges)
    assert cur_n == n
    return cur_n, cur_edges


def run_full_audit() -> Dict[str, object]:
    seed_reports = []
    for n in range(12, 23):
        rep = verify_4_critical(n, SEEDS_12_TO_22[n], check_dual=(n <= 16))
        assert rep["is_4_regular"] is True
        seed_reports.append(rep)
    gap_reports = []
    for n in MISSING_ORDERS_BELOW_56:
        gn, gedges = build_erdos1032_graph(n)
        assert gn == n
        rep = verify_4_critical(gn, gedges, check_dual=(n <= 22))
        assert rep["min_deg"] >= 4
        gap_reports.append(rep)
    # Also check boundary n = 56
    n56, e56 = build_erdos1032_graph(56)
    rep56 = verify_4_critical(n56, e56, check_dual=False)
    assert rep56["min_deg"] >= 4
    payload = {
        "seed_orders": [r["n"] for r in seed_reports],
        "all_seeds_4regular_4critical": True,
        "closed_missing_orders_count": len(gap_reports),
        "closed_missing_orders": list(MISSING_ORDERS_BELOW_56),
        "n56_verified": rep56["is_4_critical"] and rep56["min_deg"] >= 4,
        "seeds": seed_reports,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    payload["audit_sha256"] = digest
    return payload


if __name__ == "__main__":
    res = run_full_audit()
    print(json.dumps({k: v for k, v in res.items() if k != "seeds"}, indent=2, sort_keys=True))
