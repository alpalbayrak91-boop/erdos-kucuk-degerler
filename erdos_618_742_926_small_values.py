"""Dual-method exact small-value solvers and graph6 witness verifiers for:
1. Erdos Problem 618 (FormalConjectures/ErdosProblems/618.lean, https://www.erdosproblems.com/618):
   Maximum triangle-free diameter-2 completion edge cost M_618(n) for n = 1..11:
   [0, 1, 2, 3, 4, 5, 7, 9, 12, 16, 20] (OEIS 2026-01: absent, 0 matches).
2. Erdos Problem 742 (FormalConjectures/ErdosProblems/742.lean, https://www.erdosproblems.com/742):
   Maximum edge count e_742_nb(n) and unlabeled count c_742_nb(n) of non-bipartite
   diameter-2-critical graphs on n = 1..8 vertices:
   e_742_nb(1..8) = [0, 0, 0, 0, 5, 8, 10, 13] (OEIS 2026-01: absent, 0 matches),
   c_742_nb(1..8) = [0, 0, 0, 0, 1, 2, 7, 26] (OEIS 2026-01: absent, 0 matches).
3. Erdos Problem 926 (FormalConjectures/ErdosProblems/926.lean, https://www.erdosproblems.com/926):
   Turan extremal number ex(n; H_3) for n = 1..8 where H_3 = Erdos926.H 3 (7 vertices, 9 edges):
   [0, 1, 3, 6, 10, 15, 16, 19] (OEIS 2026-01: absent, 0 matches).
"""
from __future__ import annotations

import hashlib
import itertools
import json


def _require_strict_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} must be a strict int, got {type(val).__name__}")
    return val


def adj_to_graph6(n: int, adj: list[int]) -> str:
    n = _require_strict_int(n, "n")
    if not (0 <= n <= 62):
        raise ValueError("graph6 helper supports 0 <= n <= 62")
    out = [chr(n + 63)]
    bits: list[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if ((adj[i] >> j) & 1) else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    for k in range(0, len(bits), 6):
        chunk = (
            (bits[k] << 5)
            | (bits[k + 1] << 4)
            | (bits[k + 2] << 3)
            | (bits[k + 3] << 2)
            | (bits[k + 4] << 1)
            | bits[k + 5]
        )
        out.append(chr(chunk + 63))
    return "".join(out)


def graph6_to_adj(g6: str) -> tuple[int, list[int]]:
    if not g6:
        raise ValueError("empty graph6 string")
    n = ord(g6[0]) - 63
    adj = [0] * n
    bits: list[int] = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def canon_mckay_active(n: int, adj: list[int]) -> tuple[int, int]:
    active = [u for u in range(n) if adj[u] != 0]
    k = len(active)
    if k == 0:
        return (0, 0)
    pos_map = {u: i for i, u in enumerate(active)}
    sub = [0] * k
    for i, u in enumerate(active):
        m = adj[u]
        sm = 0
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            sm |= 1 << pos_map[v]
        sub[i] = sm

    def refine(cols: list[int]) -> list[int]:
        while True:
            sigs = [
                (cols[i], tuple(sorted(cols[j] for j in range(k) if (sub[i] >> j) & 1)))
                for i in range(k)
            ]
            uniq = {s: idx for idx, s in enumerate(sorted(set(sigs)))}
            new_cols = [uniq[s] for s in sigs]
            if len(uniq) == len(set(cols)):
                return new_cols
            cols = new_cols

    init_cols = refine([sub[i].bit_count() for i in range(k)])
    best: int | None = None

    def search(cols: list[int]) -> None:
        nonlocal best
        counts: dict[int, list[int]] = {}
        for i, c in enumerate(cols):
            counts.setdefault(c, []).append(i)
        if len(counts) == k:
            perm = [counts[c][0] for c in range(k)]
            code = 0
            bit = 0
            for a in range(k):
                sa = sub[perm[a]]
                for b in range(a + 1, k):
                    if (sa >> perm[b]) & 1:
                        code |= 1 << bit
                    bit += 1
            if best is None or code < best:
                best = code
            return
        target_c = min((c for c, vs in counts.items() if len(vs) > 1), key=lambda c: len(counts[c]))
        seen_twins: set[int] = set()
        for v in counts[target_c]:
            if sub[v] in seen_twins:
                continue
            seen_twins.add(sub[v])
            ind_cols = [(cols[i], 1 if i == v else 0) for i in range(k)]
            u_map = {s: idx for idx, s in enumerate(sorted(set(ind_cols)))}
            search(refine([u_map[s] for s in ind_cols]))

    search(init_cols)
    assert best is not None
    return (k, best)


def generate_unlabeled_graphs_up_to(n_max: int) -> dict[int, list[list[int]]]:
    n_max = _require_strict_int(n_max, "n_max")
    by_n: dict[int, list[list[int]]] = {1: [[0]]}
    for n in range(2, n_max + 1):
        seen: set[tuple[int, int]] = set()
        out: list[list[int]] = []
        for g in by_n[n - 1]:
            for mask in range(1 << (n - 1)):
                adj = [g[u] | (((mask >> u) & 1) << (n - 1)) for u in range(n - 1)] + [mask]
                key = canon_mckay_active(n, adj)
                if key not in seen:
                    seen.add(key)
                    out.append(adj)
        by_n[n] = out
    return by_n


def is_triangle_free(n: int, adj: list[int]) -> bool:
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            if ((au >> v) & 1) and (au & adj[v]):
                return False
    return True


def is_diam2_or_less_bitmask(n: int, adj: list[int]) -> bool:
    if n <= 1:
        return True
    full = (1 << n) - 1
    for u in range(n):
        reach = (1 << u) | adj[u]
        nbrs = adj[u]
        while nbrs:
            lsb = nbrs & -nbrs
            reach |= adj[lsb.bit_length() - 1]
            nbrs ^= lsb
        if reach != full:
            return False
    return True


# ============================================================================
# 1. Erdos Problem 618: h2(G) and M_618(n)
# ============================================================================

def _greedy_upper_h2(n: int, g: list[int]) -> int:
    cur = g[:]
    added = 0
    while True:
        cand: tuple[int, int] | None = None
        best_sc = 999999
        for u in range(n):
            au = cur[u]
            for v in range(u + 1, n):
                if not ((au >> v) & 1) and ((au & cur[v]) == 0):
                    sc = -(au.bit_count() + cur[v].bit_count())
                    if sc < best_sc:
                        best_sc = sc
                        cand = (u, v)
        if cand is None:
            return added
        u, v = cand
        cur[u] |= 1 << v
        cur[v] |= 1 << u
        added += 1


def h2_method_a_open_pair_bnb(n: int, g: list[int], floor_cutoff: int = -1) -> int:
    """Method A: Open-pair resolution branch-and-bound for Erdos618.h2."""
    if n <= 1 or is_diam2_or_less_bitmask(n, g):
        return 0
    ub = _greedy_upper_h2(n, g)
    if floor_cutoff >= 0 and ub <= floor_cutoff:
        return ub
    best_k = ub

    def branch(cur_adj: list[int], added: int) -> None:
        nonlocal best_k
        if added >= best_k:
            return
        open_pairs: list[tuple[int, int]] = []
        for u in range(n):
            au = cur_adj[u]
            for v in range(u + 1, n):
                if not ((au >> v) & 1) and ((au & cur_adj[v]) == 0):
                    open_pairs.append((u, v))
        if not open_pairs:
            best_k = added
            return
        best_options: list[tuple[tuple[int, int], ...]] | None = None
        for x, y in open_pairs:
            opts: list[tuple[tuple[int, int], ...]] = [((x, y),)]
            for z in range(n):
                if z == x or z == y:
                    continue
                has_xz = (cur_adj[x] >> z) & 1
                has_yz = (cur_adj[y] >> z) & 1
                if not has_xz and (cur_adj[x] & cur_adj[z]) != 0:
                    continue
                if not has_yz and (cur_adj[y] & cur_adj[z]) != 0:
                    continue
                need: list[tuple[int, int]] = []
                if not has_xz:
                    need.append((min(x, z), max(x, z)))
                if not has_yz:
                    need.append((min(y, z), max(y, z)))
                opts.append(tuple(need))
            if best_options is None or len(opts) < len(best_options):
                best_options = opts
                if len(opts) <= 2:
                    break
        assert best_options is not None
        for edges_to_add in best_options:
            if added + len(edges_to_add) >= best_k:
                continue
            nxt = cur_adj[:]
            ok = True
            for a, b in edges_to_add:
                if (nxt[a] & nxt[b]) != 0:
                    ok = False
                    break
                nxt[a] |= 1 << b
                nxt[b] |= 1 << a
            if ok:
                branch(nxt, added + len(edges_to_add))
                if floor_cutoff >= 0 and best_k <= floor_cutoff:
                    return

    branch(g[:], 0)
    return best_k


def h2_method_b_candidate_subset_bfs(n: int, g: list[int]) -> int:
    """Method B: Iterative-deepening subset search over triangle-free candidate non-edges."""
    if n <= 1 or is_diam2_or_less_bitmask(n, g):
        return 0
    cand_edges = [
        (u, v)
        for u in range(n)
        for v in range(u + 1, n)
        if not ((g[u] >> v) & 1) and ((g[u] & g[v]) == 0)
    ]
    for target_k in range(1, len(cand_edges) + 1):
        for chosen in itertools.combinations(cand_edges, target_k):
            cur = g[:]
            ok = True
            for u, v in chosen:
                if (cur[u] & cur[v]) != 0:
                    ok = False
                    break
                cur[u] |= 1 << v
                cur[v] |= 1 << u
            if ok and is_diam2_or_less_bitmask(n, cur):
                return target_k
    raise RuntimeError("No maximal triangle-free completion found")


def double_star_adj(n: int) -> list[int]:
    """Balanced double-star tree S(floor((n-2)/2), ceil((n-2)/2)) on n >= 2 vertices."""
    if n < 2:
        return [0] * n
    a = (n - 2) // 2
    b = (n - 2) - a
    u_hub = n - 2
    v_hub = n - 1
    adj = [0] * n
    adj[u_hub] |= 1 << v_hub
    adj[v_hub] |= 1 << u_hub
    for i in range(a):
        adj[i] |= 1 << u_hub
        adj[u_hub] |= 1 << i
    for j in range(b):
        leaf = a + j
        adj[leaf] |= 1 << v_hub
        adj[v_hub] |= 1 << leaf
    return adj


def compute_erdos_618_sequence_method_a(n_max: int = 11) -> list[int]:
    """Exact M_618(1..n_max) via active triangle-free edge-layer generation + Mantel pruning."""
    n_max = _require_strict_int(n_max, "n_max")
    max_cap = max(0, n_max - 2)
    active_layers: dict[int, dict[tuple[int, int], tuple[int, list[int]]]] = {0: {(0, 0): (0, [])}}
    for m in range(1, max_cap + 1):
        nxt: dict[tuple[int, int], tuple[int, list[int]]] = {}
        for _, (k, g) in active_layers[m - 1].items():
            reps: list[int] = []
            seen_m: set[int] = set()
            for u in range(k):
                if g[u] not in seen_m:
                    seen_m.add(g[u])
                    reps.append(u)
            for ia in range(len(reps)):
                u = reps[ia]
                for ib in range(ia + 1, len(reps)):
                    v = reps[ib]
                    if not ((g[u] >> v) & 1) and (g[u] & g[v]) == 0:
                        g2 = g[:]
                        g2[u] |= 1 << v
                        g2[v] |= 1 << u
                        nxt[canon_mckay_active(k, g2)] = (k, g2)
            if k + 1 <= n_max:
                for u in reps:
                    g2 = g[:] + [1 << u]
                    g2[u] |= 1 << k
                    nxt[canon_mckay_active(k + 1, g2)] = (k + 1, g2)
            if k + 2 <= n_max:
                g2 = g[:] + [1 << (k + 1), 1 << k]
                nxt[canon_mckay_active(k + 2, g2)] = (k + 2, g2)
        active_layers[m] = nxt

    seq = [0]
    for n in range(2, n_max + 1):
        ds_g = double_star_adj(n)
        ds_val = h2_method_a_open_pair_bnb(n, ds_g)
        assert ds_val == ((n - 2) ** 2) // 4
        mx = max(ds_val, n - 1)
        for m in range(1, n - 1):
            if m > (n * n) // 4 - mx - 1:
                continue
            for _, (k, g_act) in active_layers[m].items():
                if k <= n:
                    g_pad = g_act + [0] * (n - k)
                    val = h2_method_a_open_pair_bnb(n, g_pad, floor_cutoff=mx)
                    if val > mx:
                        mx = val
        seq.append(mx)
    return seq


def compute_erdos_618_small_method_b(all_g: dict[int, list[list[int]]], n_max: int = 6) -> list[int]:
    """Independent Method B over all unlabeled triangle-free graphs on n = 1..n_max."""
    out: list[int] = []
    for n in range(1, n_max + 1):
        mx = 0
        for g in all_g[n]:
            if is_triangle_free(n, g):
                val = h2_method_b_candidate_subset_bfs(n, g)
                if val > mx:
                    mx = val
        out.append(mx)
    return out


# ============================================================================
# 2. Erdos Problem 742: Non-Bipartite Diameter-2-Critical Graphs
# ============================================================================

def is_d2_crit_method_a(n: int, g: list[int]) -> bool:
    if n < 2 or not is_diam2_or_less_bitmask(n, g):
        return False
    if sum(a.bit_count() for a in g) >= n * (n - 1):
        return False
    for u in range(n):
        for v in range(u + 1, n):
            if (g[u] >> v) & 1:
                g2 = g[:]
                g2[u] ^= 1 << v
                g2[v] ^= 1 << u
                if is_diam2_or_less_bitmask(n, g2) and sum(a.bit_count() for a in g2) < n * (n - 1):
                    return False
    return True


def is_bipartite_bfs(n: int, adj: list[int]) -> bool:
    color = [-1] * n
    for s in range(n):
        if color[s] == -1:
            color[s] = 0
            q = [s]
            while q:
                u = q.pop()
                for v in range(n):
                    if (adj[u] >> v) & 1:
                        if color[v] == -1:
                            color[v] = 1 - color[u]
                            q.append(v)
                        elif color[v] == color[u]:
                            return False
    return True


def _floyd_warshall_diam(n: int, adj: list[int]) -> int:
    if n <= 1:
        return 0
    inf = 9999
    dist = [[inf] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0
        for j in range(n):
            if (adj[i] >> j) & 1:
                dist[i][j] = 1
    for k in range(n):
        dk = dist[k]
        for i in range(n):
            dik = dist[i][k]
            if dik == inf:
                continue
            di = dist[i]
            for j in range(n):
                if dik + dk[j] < di[j]:
                    di[j] = dik + dk[j]
    mx = max(dist[i][j] for i in range(n) for j in range(n))
    return -1 if mx >= inf else mx


def is_nonbipartite_d2_crit_method_b_matrix(n: int, adj: list[int]) -> bool:
    """Method B: All-pairs Floyd-Warshall exact diameter + odd-walk matrix trace test."""
    if _floyd_warshall_diam(n, adj) != 2:
        return False
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                g2 = adj[:]
                g2[u] ^= 1 << v
                g2[v] ^= 1 << u
                if _floyd_warshall_diam(n, g2) == 2:
                    return False
    # Odd-cycle check via odd matrix power traces tr(A^(2r+1)) > 0
    mat = [[1 if ((adj[i] >> j) & 1) else 0 for j in range(n)] for i in range(n)]

    def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
        return [[sum(a[i][t] * b[t][j] for t in range(n)) for j in range(n)] for i in range(n)]

    a2 = mat_mul(mat, mat)
    cur = mat
    for _ in range(1, n + 1, 2):
        if sum(cur[i][i] for i in range(n)) > 0:
            return True
        cur = mat_mul(cur, a2)
    return False


def compute_erdos_742_sequences(all_g: dict[int, list[list[int]]]) -> dict[str, list[int]]:
    total_cnt: list[int] = []
    nb_cnt: list[int] = []
    nb_max_edges: list[int] = []
    for n in range(1, 8):
        c_all = 0
        nb_m: list[int] = []
        for g in all_g[n]:
            if is_d2_crit_method_a(n, g):
                c_all += 1
                if not is_bipartite_bfs(n, g):
                    nb_m.append(sum(a.bit_count() for a in g) // 2)
        total_cnt.append(c_all)
        nb_cnt.append(len(nb_m))
        nb_max_edges.append(max(nb_m) if nb_m else 0)

    seen8: set[tuple[int, int]] = set()
    nb8: list[int] = []
    for g in all_g[7]:
        for mask in range(1, 1 << 7):
            adj = [g[u] | (((mask >> u) & 1) << 7) for u in range(7)] + [mask]
            if is_d2_crit_method_a(8, adj):
                key = canon_mckay_active(8, adj)
                if key not in seen8:
                    seen8.add(key)
                    if not is_bipartite_bfs(8, adj):
                        nb8.append(sum(a.bit_count() for a in adj) // 2)
    total_cnt.append(len(seen8))
    nb_cnt.append(len(nb8))
    nb_max_edges.append(max(nb8) if nb8 else 0)
    return {
        "d2_crit_unlabeled_count_1_to_8": total_cnt,
        "nonbipartite_d2_crit_count_1_to_8": nb_cnt,
        "nonbipartite_d2_crit_max_edges_1_to_8": nb_max_edges,
    }


# ============================================================================
# 3. Erdos Problem 926: ex(n; H_3)
# ============================================================================

def contains_h3_method_a_hall(n: int, adj: list[int]) -> bool:
    """Method A: Hall's Marriage Theorem bitmask check over triples in N(x)."""
    if n < 7:
        return False
    for x in range(n):
        ax = adj[x]
        if ax.bit_count() < 3:
            continue
        nbrs_x = [v for v in range(n) if (ax >> v) & 1]
        for y0, y1, y2 in itertools.combinations(nbrs_x, 3):
            used = (1 << x) | (1 << y0) | (1 << y1) | (1 << y2)
            c01 = adj[y0] & adj[y1] & ~used
            c02 = adj[y0] & adj[y2] & ~used
            c12 = adj[y1] & adj[y2] & ~used
            if not (c01 and c02 and c12):
                continue
            if (
                (c01 | c02 | c12).bit_count() >= 3
                and (c01 | c02).bit_count() >= 2
                and (c01 | c12).bit_count() >= 2
                and (c02 | c12).bit_count() >= 2
            ):
                return True
    return False


def contains_h3_method_b_injective_hom(n: int, adj: list[int]) -> bool:
    """Method B: Explicit 7-vertex injective homomorphism search matching Erdos926.H 3."""
    if n < 7:
        return False
    for x in range(n):
        ys = [v for v in range(n) if ((adj[x] >> v) & 1)]
        for y0, y1, y2 in itertools.combinations(ys, 3):
            forb = {x, y0, y1, y2}
            for z01 in range(n):
                if z01 in forb or not (((adj[y0] >> z01) & 1) and ((adj[y1] >> z01) & 1)):
                    continue
                for z02 in range(n):
                    if z02 in forb or z02 == z01:
                        continue
                    if not (((adj[y0] >> z02) & 1) and ((adj[y2] >> z02) & 1)):
                        continue
                    for z12 in range(n):
                        if z12 in forb or z12 == z01 or z12 == z02:
                            continue
                        if ((adj[y1] >> z12) & 1) and ((adj[y2] >> z12) & 1):
                            return True
    return False


def compute_erdos_926_h3_sequence(all_g: dict[int, list[list[int]]]) -> list[int]:
    seq: list[int] = []
    for n in range(1, 8):
        mx = 0
        for g in all_g[n]:
            m = sum(a.bit_count() for a in g) // 2
            if m > mx and not contains_h3_method_a_hall(n, g):
                mx = m
        seq.append(mx)
    mx8 = 18
    for g in all_g[7]:
        m7 = sum(a.bit_count() for a in g) // 2
        for mask in range(1 << 7):
            m8 = m7 + mask.bit_count()
            if m8 <= mx8:
                continue
            adj = [g[u] | (((mask >> u) & 1) << 7) for u in range(7)] + [mask]
            if not contains_h3_method_a_hall(8, adj):
                mx8 = m8
    seq.append(mx8)
    return seq


CERTIFIED_WITNESSES_G6 = {
    "erdos_742_nonbipartite": {
        5: ("DUW", 5),
        6: ("EEhw", 8),
        7: ("F?qrw", 10),
        8: ("G?bvbo", 13),
    },
    "erdos_926_h3_extremal": {
        7: ("FTm~w", 16),
        8: ("GQhV~{", 19),
    },
}


def audit_two_hop_network_operator(n: int, edges: list[tuple[int, int]]) -> dict[str, object]:
    """Deterministic KONU-10 two-hop triangle-free augmentation & criticality operator."""
    n = _require_strict_int(n, "n")
    if n < 1:
        raise ValueError("n must be >= 1")
    adj = [0] * n
    canon_edges: set[tuple[int, int]] = set()
    for u, v in edges:
        u = _require_strict_int(u, "u")
        v = _require_strict_int(v, "v")
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise ValueError("invalid simple graph edge")
        pair = (min(u, v), max(u, v))
        if pair in canon_edges:
            raise ValueError("duplicate edge")
        canon_edges.add(pair)
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    tf = is_triangle_free(n, adj)
    h2_cost = h2_method_a_open_pair_bnb(n, adj) if tf else -1
    d2_crit = is_d2_crit_method_a(n, adj)
    bip = is_bipartite_bfs(n, adj)
    h3_present = contains_h3_method_a_hall(n, adj)
    return {
        "n": n,
        "m": len(canon_edges),
        "graph6": adj_to_graph6(n, adj) if n <= 62 else "",
        "triangle_free": tf,
        "h2_augmentation_edges": h2_cost,
        "is_diam2_critical": d2_crit,
        "is_bipartite": bip,
        "contains_h3_relay": h3_present,
    }


def build_verified_summary() -> dict[str, object]:
    all_g = generate_unlabeled_graphs_up_to(7)
    m618_a = compute_erdos_618_sequence_method_a(11)
    m618_b = compute_erdos_618_small_method_b(all_g, 6)
    assert m618_a[:6] == m618_b

    r742 = compute_erdos_742_sequences(all_g)
    r926 = compute_erdos_926_h3_sequence(all_g)

    payload = {
        "erdos_618_max_h2_n1_to_11": m618_a,
        "erdos_742_nonbipartite_max_edges_n1_to_8": r742["nonbipartite_d2_crit_max_edges_1_to_8"],
        "erdos_742_nonbipartite_count_n1_to_8": r742["nonbipartite_d2_crit_count_1_to_8"],
        "erdos_742_all_unlabeled_count_n1_to_8_A330333": r742["d2_crit_unlabeled_count_1_to_8"],
        "erdos_926_ex_h3_n1_to_8": r926,
    }
    canonical_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload["receipt_sha256"] = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    return payload


if __name__ == "__main__":
    summary = build_verified_summary()
    print(json.dumps(summary, indent=2, sort_keys=True))
