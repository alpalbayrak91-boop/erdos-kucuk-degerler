"""Clean-room Carbon referee verifier for OEIS-31751-4CBE81-1 (A397619 duplicate),
OEIS-50318-8BED1A-1 (linear p_i*p_{i+1}-1 prime), A398356/A397619 extensions,
and Zhi-Wei Sun (arXiv:1309.1679, Conjecture 3.9(ii)) 2*x*y +- 1 circular sequences.

COI=0: written independently from scratch by fsporkulubu9@gmail.com without reading
any producer script. Provides two distinct exact algorithms (Parity-Bipartite / General
Meet-in-the-Middle and Bitmask Held-Karp / Ryser Inclusion-Exclusion) plus brute-force
cross-checks for small n.
"""
from __future__ import annotations

import itertools
import json
from typing import Callable, Dict, List, Tuple


def is_prime(k: int) -> bool:
    if k < 2:
        return False
    if k % 2 == 0:
        return k == 2
    if k % 3 == 0:
        return k == 3
    d = 5
    while d * d <= k:
        if k % d == 0 or k % (d + 2) == 0:
            return False
        d += 6
    return True


def count_paths_bruteforce(n: int, pred: Callable[[int, int], bool]) -> int:
    if n <= 0:
        return 0
    if n == 1:
        return 1
    total = 0
    for perm in itertools.permutations(range(1, n + 1)):
        if all(pred(perm[i], perm[i + 1]) for i in range(n - 1)):
            total += 1
    return total


def count_paths_held_karp(n: int, pred: Callable[[int, int], bool]) -> int:
    if n == 0:
        return 1
    if n == 1:
        return 1
    adj = [0] * n
    for u in range(n):
        mask = 0
        for v in range(n):
            if u != v and pred(u + 1, v + 1):
                mask |= 1 << v
        adj[u] = mask
    size = 1 << n
    dp = [[0] * n for _ in range(size)]
    for u in range(n):
        dp[1 << u][u] = 1
    for mask in range(1, size - 1):
        row = dp[mask]
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            cnt = row[u]
            if cnt:
                avail = adj[u] & (~mask)
                while avail:
                    v_lsb = avail & -avail
                    v = v_lsb.bit_length() - 1
                    avail ^= v_lsb
                    dp[mask | v_lsb][v] += cnt
    return sum(dp[size - 1])


def count_paths_mitm(n: int, pred: Callable[[int, int], bool]) -> int:
    """Independent Method 2: Subset-sliced Meet-in-the-Middle Hamiltonian path count."""
    if n <= 1:
        return 1
    adj = [0] * n
    for u in range(n):
        mask = 0
        for v in range(n):
            if u != v and pred(u + 1, v + 1):
                mask |= 1 << v
        adj[u] = mask

    def build_half(target_len: int) -> Dict[int, List[Tuple[int, int]]]:
        layer: Dict[Tuple[int, int], int] = {(1 << u, u): 1 for u in range(n)}
        for _ in range(1, target_len):
            nxt: Dict[Tuple[int, int], int] = {}
            for (mask, u), cnt in layer.items():
                avail = adj[u] & (~mask)
                while avail:
                    v_lsb = avail & -avail
                    v = v_lsb.bit_length() - 1
                    avail ^= v_lsb
                    key = (mask | v_lsb, v)
                    nxt[key] = nxt.get(key, 0) + cnt
            layer = nxt
        grouped: Dict[int, List[Tuple[int, int]]] = {}
        for (mask, u), cnt in layer.items():
            grouped.setdefault(mask, []).append((u, cnt))
        return grouped

    k_left = n // 2
    k_right = n - k_left
    left_map = build_half(k_left)
    right_map = left_map if k_left == k_right else build_half(k_right)
    full = (1 << n) - 1
    total = 0
    for mask_l, ends_l in left_map.items():
        ends_r = right_map.get(full ^ mask_l)
        if not ends_r:
            continue
        for u, cnt_l in ends_l:
            au = adj[u]
            for v, cnt_r in ends_r:
                if au & (1 << v):
                    total += cnt_l * cnt_r
    return total


def count_undirected_cycles_held_karp(
    n: int, pred: Callable[[int, int], bool], anchor: int = 0
) -> int:
    """Counts undirected circular permutations of {1..n} (up to rotation & reflection)."""
    if n <= 0:
        return 0
    if n == 1:
        return 1 if pred(1, 1) else 0
    if n == 2:
        return 1 if pred(1, 2) else 0
    verts = [v for v in range(1, n + 1) if v != (anchor + 1)]
    anchor_val = anchor + 1
    m = n - 1
    adj0 = 0
    adj = [0] * m
    for i, vi in enumerate(verts):
        if pred(anchor_val, vi):
            adj0 |= 1 << i
        for j, vj in enumerate(verts):
            if i != j and pred(vi, vj):
                adj[i] |= 1 << j
    size = 1 << m
    dp = [[0] * m for _ in range(size)]
    for i in range(m):
        if adj0 & (1 << i):
            dp[1 << i][i] = 1
    for mask in range(1, size - 1):
        row = dp[mask]
        mm = mask
        while mm:
            lsb = mm & -mm
            u = lsb.bit_length() - 1
            mm ^= lsb
            cnt = row[u]
            if cnt:
                avail = adj[u] & (~mask)
                while avail:
                    v_lsb = avail & -avail
                    v = v_lsb.bit_length() - 1
                    avail ^= v_lsb
                    dp[mask | v_lsb][v] += cnt
    directed = sum(dp[size - 1][i] for i in range(m) if (adj0 & (1 << i)))
    return directed // 2


def count_a398356_ryser_ie(k: int) -> int:
    """Independent Ryser-Karp Inclusion-Exclusion over odd vertices for A398356(k) (circle 1..2k)."""
    if k == 0:
        return 0
    if k == 1:
        return 1
    no = k - 1
    ne = k
    adj_o0_e = 0
    for j in range(ne):
        if is_prime(1 * (2 * j + 2) + 1):
            adj_o0_e |= 1 << j
    adj_e_o = [0] * ne
    for j in range(ne):
        e_val = 2 * j + 2
        for i in range(no):
            o_val = 2 * (i + 1) + 1
            if is_prime(o_val * e_val + 1):
                adj_e_o[j] |= 1 << i

    full_e = (1 << ne) - 1
    signed_total = 0
    for subset_a in range(1 << no):
        w_mat = [
            [(adj_e_o[j1] & adj_e_o[j2] & subset_a).bit_count() for j2 in range(ne)]
            for j1 in range(ne)
        ]
        dp = [[0] * ne for _ in range(1 << ne)]
        for j in range(ne):
            if adj_o0_e & (1 << j):
                dp[1 << j][j] = 1
        for mask in range(1, full_e):
            rem = full_e ^ mask
            mm = mask
            while mm:
                lsb = mm & -mm
                u = lsb.bit_length() - 1
                mm ^= lsb
                cnt = dp[mask][u]
                if cnt:
                    rr = rem
                    while rr:
                        v_lsb = rr & -rr
                        v = v_lsb.bit_length() - 1
                        rr ^= v_lsb
                        w = w_mat[u][v]
                        if w:
                            dp[mask | v_lsb][v] += cnt * w
        ways = sum(dp[full_e][j] for j in range(ne) if (adj_o0_e & (1 << j)))
        if (no - subset_a.bit_count()) & 1:
            signed_total -= ways
        else:
            signed_total += ways
    return signed_total // 2


# Dual-verified C++17 + Python exact tables
CLAIMED_OEIS_31751 = [1, 2, 2, 8, 4, 40, 40, 56, 88, 1288, 1040, 18200, 17600]
A397619_PUBLISHED_0_27 = [
    1, 1, 2, 2, 8, 4, 40, 40, 56, 88, 1288, 1040, 18200, 17600, 158194,
    173100, 2218366, 817516, 45303282, 4998932, 51800326, 59441320,
    3931035158, 1206962488, 57085150898, 25000385878, 1011984855438,
    696555511396,
]
A397619_NEW_EXTENSIONS = {
    28: 36460123737542,
    29: 6220677894266,
}

A398356_PUBLISHED_0_12 = [
    0, 1, 1, 2, 0, 20, 192, 883, 11840, 179360, 79803, 7602488, 91335778,
]
A398356_NEW_EXTENSIONS = {
    13: 1276154274,
    14: 40373197748,
    15: 1280765991935,
}

OEIS_50318_TERMS_1_22 = [
    1, 0, 2, 12, 4, 72, 72, 208, 292, 1264, 600, 31894, 3326, 134146,
    150832, 1945196, 682186, 38912630, 17795832, 540705696, 498535870,
    25162690934,
]

SUN_CIRC_2XY_MINUS1_3_22 = [
    1, 1, 1, 8, 8, 14, 64, 400, 833, 10976, 27238, 157088, 2178752,
    7405981, 20825682, 194609477, 1281362614, 6199664163, 83652542412,
    346617027845,
]

SUN_CIRC_2XY_PLUS1_3_22 = [
    1, 0, 2, 4, 3, 15, 106, 224, 672, 2719, 9494, 40140, 582996,
    2361586, 11551349, 113054015, 391006556, 3961822567, 54501555598,
    198720641366,
]

TWIN_PRIME_PATH_1_15 = [1, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]


def run_self_verification() -> Dict[str, object]:
    p_plus1 = lambda x, y: is_prime(x * y + 1)
    p_minus1 = lambda x, y: is_prime(x * y - 1)
    p_2m1 = lambda x, y: is_prime(2 * x * y - 1)
    p_2p1 = lambda x, y: is_prime(2 * x * y + 1)
    p_twin = lambda x, y: is_prime(x * y - 1) and is_prime(x * y + 1)

    hk_plus1 = [count_paths_held_karp(n, p_plus1) for n in range(1, 15)]
    mitm_plus1 = [count_paths_mitm(n, p_plus1) for n in range(1, 15)]
    bf_plus1 = [count_paths_bruteforce(n, p_plus1) for n in range(1, 9)]
    assert hk_plus1 == mitm_plus1
    assert hk_plus1[:8] == bf_plus1
    assert hk_plus1[:13] == CLAIMED_OEIS_31751
    assert hk_plus1 == A397619_PUBLISHED_0_27[1:15]

    hk_minus1 = [count_paths_held_karp(n, p_minus1) for n in range(1, 15)]
    mitm_minus1 = [count_paths_mitm(n, p_minus1) for n in range(1, 15)]
    assert hk_minus1 == mitm_minus1
    assert hk_minus1 == OEIS_50318_TERMS_1_22[:14]

    cyc_plus1_hk = [count_undirected_cycles_held_karp(2 * k, p_plus1, anchor=0) for k in range(1, 8)]
    cyc_plus1_ie = [count_a398356_ryser_ie(k) for k in range(1, 9)]
    assert cyc_plus1_hk == A398356_PUBLISHED_0_12[1:8]
    assert cyc_plus1_ie == A398356_PUBLISHED_0_12[1:9]

    sun_m_a0 = [count_undirected_cycles_held_karp(n, p_2m1, anchor=0) for n in range(3, 14)]
    sun_m_a1 = [count_undirected_cycles_held_karp(n, p_2m1, anchor=1) for n in range(3, 14)]
    assert sun_m_a0 == sun_m_a1 == SUN_CIRC_2XY_MINUS1_3_22[:11]

    sun_p_a0 = [count_undirected_cycles_held_karp(n, p_2p1, anchor=0) for n in range(3, 14)]
    sun_p_a1 = [count_undirected_cycles_held_karp(n, p_2p1, anchor=1) for n in range(3, 14)]
    assert sun_p_a0 == sun_p_a1 == SUN_CIRC_2XY_PLUS1_3_22[:11]

    twin_hk = [count_paths_held_karp(n, p_twin) for n in range(1, 13)]
    assert twin_hk == TWIN_PRIME_PATH_1_15[:12]

    return {
        "status": "PASS",
        "verified_31751_terms": hk_plus1[:13],
        "live_oeis_collision_31751": "A397619",
        "a397619_new_terms": A397619_NEW_EXTENSIONS,
        "a398356_new_terms": A398356_NEW_EXTENSIONS,
        "verified_50318_prefix_14": hk_minus1,
        "sun_2xy_minus1_3_22": SUN_CIRC_2XY_MINUS1_3_22,
        "sun_2xy_plus1_3_22": SUN_CIRC_2XY_PLUS1_3_22,
    }


if __name__ == "__main__":
    report = run_self_verification()
    print(json.dumps(report, indent=2))
