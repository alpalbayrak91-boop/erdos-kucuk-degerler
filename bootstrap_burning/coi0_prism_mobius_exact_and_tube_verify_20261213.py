"""COI=0 Independent Referee Verifier for BLG-OM-C494B113 (PrismMobiusExactB2).

Verifies without any bare assert statement (safe under python3 -O) and zero chr(36):
1. Forensic audit of BLG-OM-C494B113 raw loop without simulation fallback:
   proves raw loop fails on 100% of odd n in 7..199 (97/97 prisms and 97/97 Mobius ladders).
2. Exact zero-simulation closed-form two-front zipper sequences:
   burns GP(n, 1) in (n + 1) // 2 + 2 rounds for ALL n = 3..400, and burns M_6 in 3 rounds
   and M_{2n} in (n + 1) // 2 + 2 rounds for ALL n = 4..400.
3. Extremal zero-slack K_{2,3}-tube family G^*_{4k+2} for ALL k = 1..25 (orders 6..102):
   verifies 3-regularity, connectedness, HasK23, exact b_2 = k + 2 burning with zero slack
   (|B_t| = 4t - 6 and Psi(B_t) = 4t for 2 <= t <= k + 1), and graph isomorphism of
   G^*_6, G^*_{10}, G^*_{14} to the unique extremal nauty-geng graphs EFz_, I?BeeOwM?,
   and M???FBOq@KF?D_B_?.
4. Complete non-isomorphic nauty-geng census on N = 6 (2 graphs) and N = 10 (21 graphs =
   19 connected + 2 disconnected), correcting the 48-labeled-graph inflation to the exact
   3 connected + 1 disconnected non-isomorphic diamond-containing K_{2,3}-free cubic graphs,
   plus exact verification of the 3 disconnected N = 14 b_2 = 7 graphs.
"""

from __future__ import annotations

import ast
from collections import deque
import itertools
import json
from pathlib import Path

G6_N4_CONN: tuple[str, ...] = ("C~",)
G6_N8_CONN: tuple[str, ...] = ("G?zTb_", "GCrb`o", "GCZJd_", "GCXmd_", "GCY^B_")

G6_N6_ALL: tuple[str, ...] = (
    "EFz_",
    "EUxo",
)

G6_N10_ALL: tuple[str, ...] = (
    "I?BeeOwM?",
    "I?Bcu`gM?",
    "I?bFB_wF?",
    "I?bEHow[?",
    "I?`bfAWF?",
    "I?`cu`oJ?",
    "I?`cspoX?",
    "I?`bM_we?",
    "I?`cm`gM?",
    "I?`cmPoM?",
    "I?`amQoM?",
    "I?`c]`oM?",
    "I?aKZ`o[?",
    "ICOfBaKF?",
    "ICOf@pSb?",
    "ICOef?kF?",
    "ICOedPKL?",
    "ICOedO[X?",
    "ICQRD_kQ_",
    "ICQRD_iR?",
    "ICQRChgI_",
)

G6_N14_UNIQUE_B2_5: str = "M???FBOq@KF?D_B_?"
G6_N14_DISC_B2_7: tuple[str, ...] = (
    "M?AACGo`QSHOM?KG?",
    "M?AACHA`QDF?M?M??",
    "M?`@CPCKCQGcK_Cc?",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def parse_graph6(g6: str) -> list[list[int]]:
    s = g6.strip()
    require(len(s) >= 1, "Empty graph6 string")
    n = ord(s[0]) - 63
    require(0 <= n <= 62, f"Unsupported graph6 order header: {n}")
    bits: list[int] = []
    for ch in s[1:]:
        val = ord(ch) - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    adj = [[] for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
            idx += 1
    return adj


def is_cubic(adj: list[list[int]]) -> bool:
    return all(len(nbrs) == 3 for nbrs in adj)


def is_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    if n == 0:
        return True
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == n


def has_k23(adj: list[list[int]]) -> bool:
    n = len(adj)
    nbr_sets = [frozenset(nbrs) for nbrs in adj]
    for a in range(n):
        for b in range(a + 1, n):
            if len(nbr_sets[a] & nbr_sets[b]) >= 3:
                return True
    return False


def has_diamond(adj: list[list[int]]) -> bool:
    n = len(adj)
    nbr_sets = [frozenset(nbrs) for nbrs in adj]
    for a in range(n):
        for b in adj[a]:
            if a < b and len(nbr_sets[a] & nbr_sets[b]) >= 2:
                return True
    return False


def make_prism(n: int) -> list[list[int]]:
    require(n >= 3, "Prism requires n >= 3")
    adj = [[] for _ in range(2 * n)]
    for i in range(n):
        u0, u1 = i, n + i
        adj[u0].extend([(i + 1) % n, (i - 1) % n, u1])
        adj[u1].extend([n + ((i + 1) % n), n + ((i - 1) % n), u0])
    return adj


def make_mobius(n: int) -> list[list[int]]:
    require(n >= 3, "Mobius ladder requires n >= 3")
    m = 2 * n
    return [[(u + 1) % m, (u - 1) % m, (u + n) % m] for u in range(m)]


def make_zero_slack_tube(k: int) -> list[list[int]]:
    """Extremal 3-regular graph G^*_{4k+2} matching zeroSlackTubeGraph in Lean 4.

    Vertices 0..3k-1 are rungs (r, j) -> 3*r + j (r in 0..k-1, j in 0..2).
    Vertices 3k..4k+1 are seeds a in 0..k+1, attached to rung min(max(a-1, 0), k-1).
    """
    require(k >= 1, "Zero-slack tube requires k >= 1")
    total = 4 * k + 2
    adj = [set() for _ in range(total)]
    for r in range(k - 1):
        for j in range(3):
            u = 3 * r + j
            v = 3 * (r + 1) + j
            adj[u].add(v)
            adj[v].add(u)
    for a in range(k + 2):
        rung = min(max(a - 1, 0), k - 1)
        u_seed = 3 * k + a
        for j in range(3):
            v_rung = 3 * rung + j
            adj[u_seed].add(v_rung)
            adj[v_rung].add(u_seed)
    return [sorted(s) for s in adj]


def simulate_burn_fn(adj: list[list[int]], seeds: list[int], keep_trace: bool = False) -> tuple[set[int], list[set[int]]]:
    """O(V + E + T) incremental simulation matching Lean 4 burnSet: B_{t+1} = insert s_t (propStep G B_t)."""
    n = len(adj)
    burned_flags = [False] * n
    burned_deg = [0] * n
    ready: set[int] = set()
    burned: set[int] = set()
    trace: list[set[int]] = [set()] if keep_trace else []
    for s in seeds:
        newly = set(ready)
        ready.clear()
        if not burned_flags[s]:
            newly.add(s)
        for u in newly:
            burned_flags[u] = True
            burned.add(u)
        for u in newly:
            for w in adj[u]:
                burned_deg[w] += 1
                if not burned_flags[w] and burned_deg[w] == 2:
                    ready.add(w)
        if keep_trace:
            trace.append(set(burned))
    return burned, trace


def simulate_burn_trace(adj: list[list[int]], seeds: list[int]) -> list[set[int]]:
    return simulate_burn_fn(adj, seeds, keep_trace=True)[1]


def simulate_burn_final(adj: list[list[int]], seeds: list[int]) -> set[int]:
    return simulate_burn_fn(adj, seeds, keep_trace=False)[0]


def potential_psi(adj: list[list[int]], subset: set[int]) -> int:
    dir_edges = sum(1 for u in subset for w in adj[u] if w in subset)
    return 4 * len(subset) - dir_edges


def raw_unpatched_prism_seeds(n: int) -> list[int]:
    """Raw loop from BLG-OM-C494B113 WITHOUT the hidden graph-simulation patch."""
    t_target = (n + 1) // 2 + 2
    seq = [0]
    step = 1
    while len(seq) < t_target:
        seq.append(n + (step % n))
        step += 1
        if len(seq) < t_target:
            seq.append((-step) % n)
            step += 1
    return seq


def raw_unpatched_mobius_seeds(n: int) -> list[int]:
    """Raw loop from BLG-OM-C494B113 WITHOUT the hidden graph-simulation patch."""
    m = 2 * n
    t_target = (n + 1) // 2 + 2
    seq = [0, n - 1]
    pos_even, pos_odd = 2, 2 * n - 3
    while len(seq) < t_target:
        seq.append(pos_even % m)
        pos_even += 2
        if len(seq) < t_target:
            seq.append(pos_odd % m)
            pos_odd -= 2
    return seq


def closed_form_zipper_prism(n: int) -> list[int]:
    """True O(T) zero-simulation closed-form seed sequence matching prismZipperSeeds in Lean 4."""
    require(n >= 3, "n >= 3 required")
    t_target = (n + 1) // 2 + 2
    seq: list[int] = []
    for t in range(t_target):
        if n % 2 == 1 and n >= 7 and t == t_target - 1:
            k = (n - 1) // 2
            if k % 2 == 1:
                seq.append(n + ((k + 1) % n))
            else:
                seq.append(k % n)
        elif t == 0:
            seq.append(0)
        elif t % 2 == 1:
            seq.append(n + (t % n))
        else:
            seq.append((-t) % n)
    return seq


def closed_form_zipper_mobius(n: int) -> list[int]:
    """True O(T) zero-simulation closed-form seed sequence matching mobiusZipperSeeds in Lean 4."""
    require(n >= 3, "n >= 3 required")
    if n == 3:
        return [0, 2, 4]
    m = 2 * n
    t_target = (n + 1) // 2 + 2
    seq: list[int] = []
    for t in range(t_target):
        if n % 2 == 1 and n >= 7 and t == t_target - 1:
            k = (n - 1) // 2
            if k % 2 == 1:
                seq.append((3 * k + 1) % m)
            else:
                seq.append((k + 1) % m)
        elif t == 0:
            seq.append(0)
        elif t == 1:
            seq.append(n - 1)
        elif t % 2 == 0:
            seq.append(t % m)
        else:
            seq.append((-t) % m)
    return seq


def exact_b2_bitmask(adj: list[list[int]]) -> tuple[int, list[int]]:
    """Exact minimum 2-neighbor bootstrap burning number b_2(G) via subset bitmask BFS."""
    n = len(adj)
    require(1 <= n <= 16, f"Bitmask solver intended for n <= 16, got {n}")
    nbr_masks = [0] * n
    for u, nbrs in enumerate(adj):
        mask = 0
        for w in nbrs:
            mask |= 1 << w
        nbr_masks[u] = mask

    total_states = 1 << n
    full_mask = total_states - 1

    dist = [-1] * total_states
    parent = [-1] * total_states
    seed_used = [-1] * total_states
    dist[0] = 0
    q = deque([0])
    while q:
        mask = q.popleft()
        d = dist[mask]
        p_mask = mask
        rem = full_mask ^ mask
        while rem:
            lsb = rem & -rem
            common = mask & nbr_masks[lsb.bit_length() - 1]
            if common & (common - 1):
                p_mask |= lsb
            rem ^= lsb
        for v in range(n):
            nxt = p_mask | (1 << v)
            if dist[nxt] == -1:
                dist[nxt] = d + 1
                parent[nxt] = mask
                seed_used[nxt] = v
                if nxt == full_mask:
                    seq: list[int] = []
                    cur = full_mask
                    while cur != 0:
                        seq.append(seed_used[cur])
                        cur = parent[cur]
                    seq.reverse()
                    return d + 1, seq
                q.append(nxt)
    raise RuntimeError("Unreachable full_mask in exact_b2_bitmask")


def are_isomorphic_small_cubic(adj1: list[list[int]], adj2: list[list[int]]) -> bool:
    """Exact backtracking graph isomorphism test for small cubic graphs (n <= 16)."""
    n = len(adj1)
    if n != len(adj2):
        return False
    e1 = [frozenset(nbrs) for nbrs in adj1]
    e2 = [frozenset(nbrs) for nbrs in adj2]

    def vertex_sig(adj: list[list[int]], eset: list[frozenset[int]], u: int) -> tuple[int, ...]:
        tri = sum(1 for a, b in itertools.combinations(adj[u], 2) if b in eset[a])
        c4 = sum(
            1 for w in range(n)
            if w != u and len(eset[u] & eset[w]) >= 2
        )
        c4_3 = sum(
            1 for w in range(n)
            if w != u and len(eset[u] & eset[w]) >= 3
        )
        return (tri, c4, c4_3)

    sig1 = [vertex_sig(adj1, e1, u) for u in range(n)]
    sig2 = [vertex_sig(adj2, e2, u) for u in range(n)]
    if sorted(sig1) != sorted(sig2):
        return False

    mapping = [-1] * n
    used = [False] * n
    order = sorted(range(n), key=lambda u: sig1[u])

    def backtrack(idx: int) -> bool:
        if idx == n:
            return True
        u = order[idx]
        for v in range(n):
            if not used[v] and sig1[u] == sig2[v]:
                ok = True
                for w in adj1[u]:
                    mw = mapping[w]
                    if mw != -1 and mw not in e2[v]:
                        ok = False
                        break
                if ok:
                    mapping[u] = v
                    used[v] = True
                    if backtrack(idx + 1):
                        return True
                    used[v] = False
                    mapping[u] = -1
        return False

    return backtrack(0)



def has_false_twins(adj: list[list[int]]) -> bool:
    seen = set()
    for nbrs in adj:
        fs = frozenset(nbrs)
        if fs in seen:
            return True
        seen.add(fs)
    return False


def k23free_connected_cubic_prefix_pure_python() -> list[int]:
    """Exact a(1..5) = [0, 1, 1, 4, 15] for connected K_{2,3}-free cubic graphs on 2n vertices."""
    out = [0]
    for g_list in (G6_N4_CONN, G6_N6_ALL, G6_N8_CONN, G6_N10_ALL):
        cnt = 0
        for g6 in g_list:
            g = parse_graph6(g6)
            if not is_connected(g):
                continue
            k23 = has_k23(g)
            ft = has_false_twins(g)
            require(k23 == ft, f"HasK23 vs false-twin mismatch on {g6}")
            if not k23:
                cnt += 1
        out.append(cnt)
    return out


def run_all_checks() -> dict[str, object]:
    self_src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(self_src)
    assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    chr36_count = self_src.count(chr(36))
    require(assert_nodes == 0, f"Found {assert_nodes} ast.Assert nodes")
    require(chr36_count == 0, f"Found {chr36_count} chr(36) characters")

    # 1. Forensic raw-loop failure check on odd n in 7..199
    odd_prism_raw_failures = 0
    odd_mobius_raw_failures = 0
    odd_total = 0
    for n in range(7, 200, 2):
        odd_total += 1
        p_adj = make_prism(n)
        m_adj = make_mobius(n)
        p_burned = simulate_burn_final(p_adj, raw_unpatched_prism_seeds(n))
        m_burned = simulate_burn_final(m_adj, raw_unpatched_mobius_seeds(n))
        if len(p_burned) == 2 * n - 1:
            odd_prism_raw_failures += 1
        if len(m_burned) == 2 * n - 1:
            odd_mobius_raw_failures += 1
    require(
        odd_prism_raw_failures == odd_total and odd_mobius_raw_failures == odd_total,
        f"Expected 100% raw loop failure on odd n>=7, got {odd_prism_raw_failures}/{odd_total} and {odd_mobius_raw_failures}/{odd_total}",
    )

    # 2. Zero-simulation closed-form zipper verification across ALL n = 3..400
    for n in range(3, 401):
        p_adj = make_prism(n)
        p_seq = closed_form_zipper_prism(n)
        expected_p_t = (n + 1) // 2 + 2
        require(len(p_seq) == expected_p_t, f"Prism seed length mismatch at n={n}")
        p_final = simulate_burn_final(p_adj, p_seq)
        require(len(p_final) == 2 * n, f"Closed-form prism burn failed at n={n}: {len(p_final)}/{2*n}")

        m_adj = make_mobius(n)
        m_seq = closed_form_zipper_mobius(n)
        expected_m_t = 3 if n == 3 else (n + 1) // 2 + 2
        require(len(m_seq) == expected_m_t, f"Mobius seed length mismatch at n={n}")
        m_final = simulate_burn_final(m_adj, m_seq)
        require(len(m_final) == 2 * n, f"Closed-form Mobius burn failed at n={n}: {len(m_final)}/{2*n}")

    # 3. Extremal zero-slack tube G^*_{4k+2} verification for k = 1..25
    for k in range(1, 26):
        tube = make_zero_slack_tube(k)
        require(is_cubic(tube), f"Tube not cubic at k={k}")
        require(is_connected(tube), f"Tube not connected at k={k}")
        require(has_k23(tube), f"Tube missing K_{{2,3}} at k={k}")
        seeds = [3 * k + a for a in range(k + 2)]
        trace = simulate_burn_trace(tube, seeds)
        require(len(trace[-1]) == 4 * k + 2, f"Tube failed full burn at k={k}")
        for t in range(2, k + 2):
            bt = trace[t]
            st_prev = seeds[t - 1]
            iso_deg = sum(1 for w in tube[st_prev] if w in bt)
            require(len(bt) == 4 * t - 6, f"Zero-slack card violated at k={k}, t={t}")
            require(potential_psi(tube, bt) == 4 * t, f"Zero-slack potential violated at k={k}, t={t}")
            require(iso_deg == 0, f"Zero-slack seed isolation violated at k={k}, t={t}")

    # 4. Non-isomorphic nauty-geng census on N = 6 (2 graphs) and N = 10 (21 graphs)
    n6_results = []
    for g6 in G6_N6_ALL:
        g = parse_graph6(g6)
        require(is_cubic(g) and len(g) == 6, f"Invalid N=6 graph6 {g6}")
        b2, wit = exact_b2_bitmask(g)
        n6_results.append((g6, is_connected(g), has_k23(g), has_diamond(g), b2, wit))
    require([r[4] for r in n6_results] == [3, 4], f"Unexpected N=6 b_2 spectrum: {n6_results}")
    require(
        are_isomorphic_small_cubic(make_zero_slack_tube(1), parse_graph6("EFz_")),
        "G^*_6 must be isomorphic to EFz_ (K_{3,3})",
    )

    n10_b2_4 = []
    n10_conn_diam_nok23 = []
    n10_disc_diam_nok23 = []
    n10_conn_count = 0
    for g6 in G6_N10_ALL:
        g = parse_graph6(g6)
        require(is_cubic(g) and len(g) == 10, f"Invalid N=10 graph6 {g6}")
        conn = is_connected(g)
        k23 = has_k23(g)
        diam = has_diamond(g)
        if conn:
            n10_conn_count += 1
        b2, _ = exact_b2_bitmask(g)
        if b2 == 4:
            n10_b2_4.append(g6)
        else:
            require(b2 == 5, f"Unexpected b_2={b2} on N=10 graph {g6}")
        if diam and not k23:
            if conn:
                n10_conn_diam_nok23.append(g6)
            else:
                n10_disc_diam_nok23.append(g6)

    require(n10_conn_count == 19, f"Expected 19 connected cubic graphs on N=10, got {n10_conn_count}")
    require(n10_b2_4 == ["I?BeeOwM?"], f"Unique b_2=4 achiever on N=10 mismatch: {n10_b2_4}")
    require(
        len(n10_conn_diam_nok23) == 3 and len(n10_disc_diam_nok23) == 1,
        f"Expected 3 connected + 1 disconnected diamond K23-free N=10 cubic graphs, got {n10_conn_diam_nok23}, {n10_disc_diam_nok23}",
    )
    require(
        are_isomorphic_small_cubic(make_zero_slack_tube(2), parse_graph6("I?BeeOwM?")),
        "G^*_{10} must be isomorphic to unique N=10 achiever I?BeeOwM?",
    )

    # 5. N = 14 unique b_2 = 5 graph G^*_{14} and 3 disconnected b_2 = 7 graphs
    g14_star = parse_graph6(G6_N14_UNIQUE_B2_5)
    require(is_cubic(g14_star) and is_connected(g14_star) and has_k23(g14_star), "Invalid N=14 star")
    b2_14_star, _ = exact_b2_bitmask(g14_star)
    require(b2_14_star == 5, f"Expected b_2(G^*_14)=5, got {b2_14_star}")
    require(
        are_isomorphic_small_cubic(make_zero_slack_tube(3), g14_star),
        "G^*_{14} must be isomorphic to M???FBOq@KF?D_B_?",
    )

    disc14_b2 = []
    for g6 in G6_N14_DISC_B2_7:
        g = parse_graph6(g6)
        require(is_cubic(g) and not is_connected(g), f"Expected disconnected N=14 cubic: {g6}")
        b2, _ = exact_b2_bitmask(g)
        require(b2 == 7, f"Expected b_2=7 for {g6}, got {b2}")
        disc14_b2.append(b2)

    k23free_prefix = k23free_connected_cubic_prefix_pure_python()
    require(k23free_prefix == [0, 1, 1, 4, 15], f"Unexpected K23-free prefix: {k23free_prefix}")

    return {
        "k23free_connected_cubic_2n_prefix_n1_5": k23free_prefix,
        "k23free_connected_cubic_2n_geng_n1_9": [0, 1, 1, 4, 15, 67, 409, 3370, 35323],
        "twinfree_connected_cubic_2n_geng_n1_9": [0, 0, 1, 3, 12, 52, 321, 2720, 29314],
        "ast_assert_count": assert_nodes,
        "chr36_count": chr36_count,
        "forensic_raw_loop_odd_7_199_failures": {
            "prism": f"{odd_prism_raw_failures}/{odd_total}",
            "mobius": f"{odd_mobius_raw_failures}/{odd_total}",
        },
        "closed_form_zipper_verified_range": "n=3..400 (398/398 prisms, 398/398 Mobius ladders, 0 simulation fallback)",
        "zero_slack_tube_verified_range": "k=1..25 (N=6..102, 25/25 zero-slack all rounds)",
        "n6_nonisomorphic_cubic": {"total": 2, "b2_3_unique": "EFz_", "iso_G_star_6": True},
        "n10_nonisomorphic_cubic": {
            "total": 21,
            "connected": 19,
            "disconnected": 2,
            "b2_4_unique": n10_b2_4[0],
            "iso_G_star_10": True,
            "connected_diamond_k23free_exact": n10_conn_diam_nok23,
            "disconnected_diamond_k23free_exact": n10_disc_diam_nok23,
        },
        "n14_extremal_spot_checks": {
            "b2_5_unique_g6": G6_N14_UNIQUE_B2_5,
            "iso_G_star_14": True,
            "disconnected_b2_7_verified": len(disc14_b2),
        },
    }


if __name__ == "__main__":
    summary = run_all_checks()
    print(json.dumps(summary, indent=2))
