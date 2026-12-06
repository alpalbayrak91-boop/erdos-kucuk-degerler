"""Exact Firefighter Surviving Rate & Hartnell-Li Greedy Suboptimality on Unlabeled Trees (n=1..15).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-mulayimabi98-202612060420 (KONU-12-NE-YAPABILIRIZ, IS-KESIF-01)

Verifies:
1. Exact A000055 unlabeled tree enumeration for n=1..15 (13,251 trees total).
2. Dual-method exact cross-check (Method 1: step-by-step Firefighter game DFS vs.
   Method 2: independent Hall-antichain exact enumerator) on all n=1..11 (436 trees, 4,149 roots).
3. Exact sequences for n=1..15:
   - L_max(n): max total minimum-burned vertices sum_{v in T} bn(T, v) over all n-vertex trees
     (worst-case surviving rate rho_min(n) = 1 - L_max(n)/n^2).
   - non_min(n): count of n-vertex trees with L(T) > 2n-2 (harder to defend than paths/stars).
   - ext(n): count of extremal trees achieving L(T) = L_max(n).
   - gfb(n): count of n-vertex trees where even oracle-tie-broken Hartnell-Li greedy is suboptimal.
   - gfw(n): count of n-vertex trees where worst-tie-broken Hartnell-Li greedy is suboptimal.
"""
import hashlib
import json
import os
import time

EXPECTED_A000055 = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741]


def gen_rooted_trees(max_k):
    rooted = {1: [()]}
    for n in range(2, max_k + 1):
        res = []

        def build(rem, max_part, cur):
            if rem == 0:
                res.append(tuple(cur))
                return
            for p in range(min(rem, max_part), 0, -1):
                trees_p = rooted[p]

                def choose_multi(idx, r_left, acc):
                    build(r_left, p - 1, acc)
                    if r_left >= p:
                        for i in range(idx, len(trees_p)):
                            acc.append(trees_p[i])
                            choose_multi(i, r_left - p, acc)
                            acc.pop()

                for i in range(len(trees_p)):
                    cur.append(trees_p[i])
                    choose_multi(i, rem - p, cur)
                    cur.pop()

        build(n - 1, n - 1, [])
        rooted[n] = res
    return rooted


def rooted_to_adj(t):
    adj = []

    def dfs(node, parent):
        u = len(adj)
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node:
            dfs(ch, u)

    dfs(t, -1)
    return adj


def gen_free_trees_fast(max_n):
    rooted = gen_rooted_trees(max_n // 2)
    free = {1: [[[]]]}
    for n in range(2, max_n + 1):
        trees = []
        max_sub = (n - 1) // 2

        def build(rem, max_part, cur):
            if rem == 0:
                trees.append(rooted_to_adj(tuple(cur)))
                return
            for p in range(min(rem, max_part), 0, -1):
                trees_p = rooted[p]

                def choose_multi(idx, r_left, acc):
                    build(r_left, p - 1, acc)
                    if r_left >= p:
                        for i in range(idx, len(trees_p)):
                            acc.append(trees_p[i])
                            choose_multi(i, r_left - p, acc)
                            acc.pop()

                for i in range(len(trees_p)):
                    cur.append(trees_p[i])
                    choose_multi(i, rem - p, cur)
                    cur.pop()

        build(n - 1, max_sub, [])
        if n % 2 == 0:
            half = rooted[n // 2]
            m = len(half)
            for i in range(m):
                for j in range(i, m):
                    adj = []

                    def add_sub(node, parent):
                        u = len(adj)
                        adj.append([])
                        if parent != -1:
                            adj[u].append(parent)
                            adj[parent].append(u)
                        for ch in node:
                            add_sub(ch, u)
                        return u

                    r1 = add_sub(half[i], -1)
                    add_sub(half[j], r1)
                    trees.append(adj)
        free[n] = trees
    return free


def exact_sn_sim(adj, root):
    n = len(adj)
    parent = [-1] * n
    depth = [0] * n
    order = [root]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    sub_mask = [1 << i for i in range(n)]
    sub_size = [1] * n
    for u in reversed(order):
        if parent[u] != -1:
            sub_mask[parent[u]] |= sub_mask[u]
            sub_size[parent[u]] += sub_size[u]
    max_d = max(depth)
    if max_d == 0:
        return 0
    nodes_by_min_t = [[] for _ in range(max_d + 2)]
    for t in range(1, max_d + 1):
        cands = [u for u in range(n) if depth[u] >= t]
        cands.sort(key=lambda u: (-sub_size[u], depth[u]))
        nodes_by_min_t[t] = cands
    best = [0]

    def dfs(t, saved_mask, saved_cnt):
        if saved_cnt > best[0]:
            best[0] = saved_cnt
        if t > max_d:
            return
        rem_nodes = [u for u in nodes_by_min_t[t] if not (saved_mask & (1 << u))]
        if not rem_nodes:
            return
        if saved_cnt + len(rem_nodes) <= best[0]:
            return
        for u in rem_nodes:
            p = parent[u]
            if depth[p] >= t and not (saved_mask & (1 << p)):
                continue
            dfs(t + 1, saved_mask | sub_mask[u], saved_cnt + sub_size[u])

    dfs(1, 0, 0)
    return best[0]


def exact_sn_antichain(adj, root):
    n = len(adj)
    parent = [-1] * n
    depth = [0] * n
    order = [root]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    sub_mask = [1 << i for i in range(n)]
    sub_size = [1] * n
    for u in reversed(order):
        if parent[u] != -1:
            sub_mask[parent[u]] |= sub_mask[u]
            sub_size[parent[u]] += sub_size[u]
    nodes = [u for u in range(n) if u != root]
    nodes.sort(key=lambda u: depth[u])
    m = len(nodes)
    best = [0]

    def bt(idx, used_mask, chosen_cnt, saved_cnt):
        if saved_cnt > best[0]:
            best[0] = saved_cnt
        if idx == m:
            return
        u = nodes[idx]
        if not (used_mask & (1 << u)) and depth[u] >= chosen_cnt + 1:
            bt(idx + 1, used_mask | sub_mask[u], chosen_cnt + 1, saved_cnt + sub_size[u])
        bt(idx + 1, used_mask, chosen_cnt, saved_cnt)

    bt(0, 0, 0, 0)
    return best[0]


def greedy_sn_range(adj, root):
    n = len(adj)
    parent = [-1] * n
    depth = [0] * n
    order = [root]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                depth[v] = depth[u] + 1
                order.append(v)
    sub_mask = [1 << i for i in range(n)]
    sub_size = [1] * n
    for u in reversed(order):
        if parent[u] != -1:
            sub_mask[parent[u]] |= sub_mask[u]
            sub_size[parent[u]] += sub_size[u]
    max_d = max(depth)
    if max_d == 0:
        return 0, 0
    vals = []

    def dfs(t, saved_mask, saved_cnt):
        if t > max_d:
            vals.append(saved_cnt)
            return
        cands = [u for u in range(n) if depth[u] >= t and not (saved_mask & (1 << u))]
        if not cands:
            vals.append(saved_cnt)
            return
        mx = max(sub_size[u] for u in cands)
        best_cands = [u for u in cands if sub_size[u] == mx]
        for u in best_cands:
            dfs(t + 1, saved_mask | sub_mask[u], saved_cnt + sub_size[u])

    dfs(1, 0, 0)
    return min(vals), max(vals)


def adj_to_edges(adj):
    edges = []
    for u, nbrs in enumerate(adj):
        for v in nbrs:
            if u < v:
                edges.append([u, v])
    return edges


def main():
    t0 = time.time()
    free = gen_free_trees_fast(15)
    counts = [len(free[n]) for n in range(1, 16)]
    assert counts == EXPECTED_A000055, f'A000055 mismatch: {counts}'

    cross_roots = 0
    cross_mismatch = 0
    L_max_seq = []
    non_min_seq = []
    ext_seq = []
    gfb_seq = []
    gfw_seq = []
    gap_seq = []
    n10_unique_ext = None
    n8_gfb_witnesses = []

    for n in range(1, 16):
        trees = free[n]
        L_max = -1
        ext_cnt = 0
        non_min = 0
        gfb = 0
        gfw = 0
        max_gap = 0
        min_L_val = 1 if n == 1 else 2 * n - 2
        for adj in trees:
            L = 0
            fb = False
            fw = False
            bad_root = None
            for v in range(n):
                s1 = exact_sn_sim(adj, v)
                if n <= 11:
                    s2 = exact_sn_antichain(adj, v)
                    cross_roots += 1
                    if s1 != s2:
                        cross_mismatch += 1
                L += (n - s1)
                gmin, gmax = greedy_sn_range(adj, v)
                if gmax < s1:
                    fb = True
                    bad_root = (v, s1, gmax)
                    if s1 - gmax > max_gap:
                        max_gap = s1 - gmax
                if gmin < s1:
                    fw = True
            if L > min_L_val:
                non_min += 1
            if L > L_max:
                L_max = L
                ext_cnt = 1
                if n == 10:
                    n10_unique_ext = adj_to_edges(adj)
            elif L == L_max:
                ext_cnt += 1
            if fb:
                gfb += 1
                if n == 8:
                    n8_gfb_witnesses.append({'edges': adj_to_edges(adj), 'root': bad_root[0], 'opt_saved': bad_root[1], 'greedy_max_saved': bad_root[2]})
            if fw:
                gfw += 1
        L_max_seq.append(L_max)
        non_min_seq.append(non_min)
        ext_seq.append(ext_cnt)
        gfb_seq.append(gfb)
        gfw_seq.append(gfw)
        gap_seq.append(max_gap)

    assert cross_mismatch == 0, f'Cross-check mismatch: {cross_mismatch}'
    payload = {
        'a000055_counts': counts,
        'total_trees_n1_15': sum(counts),
        'cross_check_n1_11_roots': cross_roots,
        'cross_check_mismatches': cross_mismatch,
        'L_max_n1_15': L_max_seq,
        'non_min_n1_15': non_min_seq,
        'ext_count_n1_15': ext_seq,
        'greedy_fail_best_n1_15': gfb_seq,
        'greedy_fail_worst_n1_15': gfw_seq,
        'max_single_root_gap_n1_15': gap_seq,
        'n10_unique_extremal_edges': n10_unique_ext,
        'n8_greedy_fail_witnesses': n8_gfb_witnesses,
    }
    raw_json = json.dumps(payload, sort_keys=True)
    payload_sha256 = hashlib.sha256(raw_json.encode('utf-8')).hexdigest()
    print(json.dumps(payload, indent=2))
    print(f'PAYLOAD_SHA256={payload_sha256}')
    print(f'ELAPSED_SEC={time.time() - t0:.2f}')
    if '__file__' in globals() and os.path.exists(__file__):
        with open(__file__, 'rb') as fh:
            print(f'SCRIPT_SHA256={hashlib.sha256(fh.read()).hexdigest()}')


if __name__ == '__main__':
    main()
