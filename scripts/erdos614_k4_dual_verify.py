#!/usr/bin/env python3
"""
AlpLab Bulut MCP — KONU-4-ONCU-ARGE-VITRIN (KOMUTAN-DALGA-20261214-22-keremp309)
Independent verification of Erdos Problem #614 (k = 4) closing defect D1 of
peer critique ETK-B8D8522524B6 on BLG-A1284406.
python3 -O clean: zero bare assert statements (raises RuntimeError on mismatch).
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations
import time


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def mask_to_adj(n: int, mask: int):
    adj = [0] * n
    idx = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            idx += 1
    return adj


def min_degree(n: int, adj) -> int:
    return min(adj[u].bit_count() for u in range(n))


def canonical_form_6(adj) -> int:
    best = None
    deg_groups = defaultdict(list)
    for v in range(6):
        deg_groups[adj[v].bit_count()].append(v)
    ordered_groups = [deg_groups[d] for d in sorted(deg_groups.keys())]

    def gen_perms(groups):
        if not groups:
            yield ()
            return
        for p in permutations(groups[0]):
            for rest in gen_perms(groups[1:]):
                yield p + rest

    for perm in gen_perms(ordered_groups):
        code = 0
        bit = 0
        for i in range(6):
            ai = adj[perm[i]]
            for j in range(i + 1, 6):
                if (ai >> perm[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
    return best


def classify_f4_name(adj) -> str:
    degs = tuple(sorted(adj[v].bit_count() for v in range(6)))
    edges = sum(degs) // 2
    seen = 0
    comps = 0
    for v in range(6):
        if not ((seen >> v) & 1):
            comps += 1
            stack = [v]
            seen |= 1 << v
            while stack:
                cur = stack.pop()
                nbrs = adj[cur] & ~seen
                while nbrs:
                    lsb = nbrs & -nbrs
                    seen |= lsb
                    stack.append(lsb.bit_length() - 1)
                    nbrs ^= lsb
    if edges == 6 and degs == (2, 2, 2, 2, 2, 2):
        return "2K_3" if comps == 2 else "C_6"
    if edges == 7 and degs == (2, 2, 2, 2, 2, 4):
        return "B(3,4)"
    if edges == 7 and degs == (2, 2, 2, 2, 3, 3):
        d3 = [v for v in range(6) if adj[v].bit_count() == 3]
        if not ((adj[d3[0]] >> d3[1]) & 1):
            return "Theta(2,2,3)"
    if edges == 8 and degs == (2, 2, 2, 2, 4, 4):
        d4 = [v for v in range(6) if adj[v].bit_count() == 4]
        if not ((adj[d4[0]] >> d4[1]) & 1):
            return "K_{2,4}"
    raise RuntimeError(f"Unrecognized F_4 graph: edges={edges}, degs={degs}, comps={comps}")


def is_f4_free_with_new_vertex(n: int, adj) -> bool:
    last = n - 1
    if n < 6:
        return True
    for sub5 in combinations(range(last), 5):
        subset_mask = 1 << last
        for v in sub5:
            subset_mask |= 1 << v
        if (adj[last] & subset_mask).bit_count() < 2:
            continue
        all_ge_2 = True
        for v in sub5:
            if (adj[v] & subset_mask).bit_count() < 2:
                all_ge_2 = False
                break
        if all_ge_2:
            return False
    return True


def wl_refined_canon(n: int, adj) -> int:
    colors = [adj[v].bit_count() for v in range(n)]
    for _ in range(n):
        sigs = []
        for v in range(n):
            nbr_cols = sorted(colors[u] for u in range(n) if (adj[v] >> u) & 1)
            sigs.append((colors[v], tuple(nbr_cols)))
        unique = {s: i for i, s in enumerate(sorted(set(sigs)))}
        new_colors = [unique[s] for s in sigs]
        if new_colors == colors:
            break
        colors = new_colors
    groups = defaultdict(list)
    for v, c in enumerate(colors):
        groups[c].append(v)
    ordered_groups = [groups[c] for c in sorted(groups.keys())]
    if all(len(g) == 1 for g in ordered_groups):
        perm = [g[0] for g in ordered_groups]
        code = 0
        bit = 0
        for i in range(n):
            ai = adj[perm[i]]
            for j in range(i + 1, n):
                if (ai >> perm[j]) & 1:
                    code |= 1 << bit
                bit += 1
        return code
    best = None

    def rec(g_idx, current):
        nonlocal best
        if g_idx == len(ordered_groups):
            code = 0
            bit = 0
            for i in range(n):
                ai = adj[current[i]]
                for j in range(i + 1, n):
                    if (ai >> current[j]) & 1:
                        code |= 1 << bit
                    bit += 1
            if best is None or code < best:
                best = code
            return
        for p in permutations(ordered_groups[g_idx]):
            rec(g_idx + 1, current + list(p))

    rec(0, [])
    return best


def main():
    t0 = time.perf_counter()
    has_min_deg_2 = [False] * (1 << 15)
    for mask in range(1 << 15):
        if min_degree(6, mask_to_adj(6, mask)) >= 2:
            has_min_deg_2[mask] = True
    minimal_masks = []
    for mask in range(1 << 15):
        if not has_min_deg_2[mask]:
            continue
        is_min = True
        rem = mask
        while rem:
            lsb = rem & -rem
            if has_min_deg_2[mask ^ lsb]:
                is_min = False
                break
            rem ^= lsb
        if is_min:
            minimal_masks.append(mask)
    class_counts = Counter()
    canon_to_name = {}
    for mask in minimal_masks:
        adj = mask_to_adj(6, mask)
        canon = canonical_form_6(adj)
        name = classify_f4_name(adj)
        if canon in canon_to_name:
            check(canon_to_name[canon] == name, f"Canonical mismatch for {name}")
        else:
            canon_to_name[canon] = name
        class_counts[name] += 1
    expected_counts = {"2K_3": 10, "C_6": 60, "B(3,4)": 180, "Theta(2,2,3)": 180, "K_{2,4}": 15}
    check(len(minimal_masks) == 445, f"Expected 445, got {len(minimal_masks)}")
    check(len(canon_to_name) == 5, f"Expected 5, got {len(canon_to_name)}")
    check(dict(class_counts) == expected_counts, f"Mismatch: {dict(class_counts)}")

    graphs_by_n = {}
    seen5 = {}
    for mask in range(1 << 10):
        adj = mask_to_adj(5, mask)
        c = wl_refined_canon(5, adj)
        if c not in seen5:
            seen5[c] = tuple(adj)
    graphs_by_n[5] = list(seen5.values())
    check(len(graphs_by_n[5]) == 34, "Expected 34 non-iso 5-vertex graphs")

    results = {}
    for n in (6, 7, 8):
        seen = {}
        max_edges = -1
        for base_adj in graphs_by_n[n - 1]:
            for new_nbrs in range(1 << (n - 1)):
                adj = list(base_adj) + [new_nbrs]
                for u in range(n - 1):
                    if (new_nbrs >> u) & 1:
                        adj[u] |= 1 << (n - 1)
                if not is_f4_free_with_new_vertex(n, adj):
                    continue
                edges = sum(x.bit_count() for x in adj) // 2
                if edges > max_edges:
                    max_edges = edges
                c = wl_refined_canon(n, adj)
                if c not in seen:
                    seen[c] = tuple(adj)
        graphs_by_n[n] = list(seen.values())
        results[n] = (max_edges, (n * (n - 1)) // 2 - max_edges, len(graphs_by_n[n]))

    max_edges_9 = -1
    witness_9 = None
    g8_sorted = sorted(
        graphs_by_n[8], key=lambda a: sum(x.bit_count() for x in a) // 2, reverse=True
    )
    for base_adj in g8_sorted:
        base_e = sum(x.bit_count() for x in base_adj) // 2
        if base_e + 8 <= max_edges_9:
            break
        for new_nbrs in range(1 << 8):
            e9 = base_e + new_nbrs.bit_count()
            if e9 <= max_edges_9:
                continue
            adj = list(base_adj) + [new_nbrs]
            for u in range(8):
                if (new_nbrs >> u) & 1:
                    adj[u] |= 1 << 8
            if is_f4_free_with_new_vertex(9, adj):
                max_edges_9 = e9
                witness_9 = tuple(adj)
    results[9] = (max_edges_9, 36 - max_edges_9, None)

    expected_g = {6: 11, 7: 12, 8: 13, 9: 15}
    expected_f = {6: 4, 7: 9, 8: 15, 9: 21}
    for n in (6, 7, 8, 9):
        check(results[n][0] == expected_g[n], f"g({n},4) mismatch")
        check(results[n][1] == expected_f[n], f"f({n},4) mismatch")
    print("F4_COUNT=", len(minimal_masks), "CLASSES=", dict(class_counts))
    print("RESULTS=", results)
    print("WITNESS_9=", witness_9)
    print("ELAPSED=", round(time.perf_counter() - t0, 3))
    print("ALL_OK=True")


if __name__ == "__main__":
    main()
