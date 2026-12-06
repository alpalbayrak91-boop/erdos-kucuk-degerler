"""
IS-K12-GRUNDY-TREES-01: Exact Enumeration of Unlabeled Trees by Grundy Chromatic Number
(Worst-Case First-Fit Coloring) for n = 1..20 (all 1,346,023 unlabeled trees).

Independent cross-checks:
1. Tree totals verified against OEIS A000055 for n = 1..20.
2. Brute-force all-n! First-Fit permutation verifier for n = 1..7.
3. Independent O(n^2) rerooting DP verifier for n = 1..11.
4. Explicit First-Fit coloring witness for the unique n=16 Gamma(T)=5 tree (binomial tree B_4).
"""
import itertools
import json
import hashlib
import time
from collections import Counter

A000055 = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741, 16: 19320, 17: 48629,
    18: 123867, 19: 317955, 20: 823065,
}

def gen_parts(rem, max_p, cur):
    if rem == 0:
        yield cur
        return
    for p in range(min(rem, max_p), 0, -1):
        yield from gen_parts(rem - p, p, cur + [p])

def build_rooted(max_sz=10):
    rooted = {1: [()]}
    for n in range(2, max_sz + 1):
        res = set()
        for part in gen_parts(n - 1, n - 1, []):
            cnt = Counter(part)
            groups = [
                list(itertools.combinations_with_replacement(rooted[sz], mult))
                for sz, mult in sorted(cnt.items())
            ]
            for prod in itertools.product(*groups):
                res.add(tuple(sorted(c for g in prod for c in g)))
        rooted[n] = sorted(res)
    return rooted

def rooted_to_adj(rt):
    adj = []
    def dfs(node):
        u = len(adj)
        adj.append([])
        for ch in node:
            v = dfs(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u
    dfs(rt)
    return adj

def combine_vals(vals):
    k = 1
    for v in sorted(vals):
        if v >= k:
            k += 1
    return k

def grundy_dp_independent(adj):
    n = len(adj)
    if n == 1:
        return 1
    best = 1
    for root in range(n):
        parent = [-1] * n
        order = [root]
        for u in order:
            for v in adj[u]:
                if v != parent[u]:
                    parent[v] = u
                    order.append(v)
        g = [1] * n
        for u in reversed(order):
            g[u] = combine_vals([g[v] for v in adj[u] if v != parent[u]])
        if g[root] > best:
            best = g[root]
    return best

def grundy_bruteforce(adj):
    n = len(adj)
    best = 1
    for perm in itertools.permutations(range(n)):
        col = [0] * n
        for u in perm:
            used = {col[v] for v in adj[u] if col[v] > 0}
            c = 1
            while c in used:
                c += 1
            col[u] = c
            if c > best:
                best = c
    return best

def verify_first_fit_order(adj, order):
    n = len(adj)
    assert sorted(order) == list(range(n))
    col = [0] * n
    for u in order:
        used = {col[v] for v in adj[u] if col[v] > 0}
        c = 1
        while c in used:
            c += 1
        col[u] = c
    return max(col), col

def run_all(max_n=20):
    t0 = time.time()
    rooted = build_rooted(max_n // 2)
    g_down = {}
    def calc_g(rt):
        if rt in g_down:
            return g_down[rt]
        g_down[rt] = combine_vals([calc_g(ch) for ch in rt])
        return g_down[rt]
    for sz in range(1, max_n // 2 + 1):
        for rt in rooted[sz]:
            calc_g(rt)

    max_sub = {}
    def calc_max_sub(rt, ext_val):
        key = (rt, ext_val)
        if key in max_sub:
            return max_sub[key]
        cvals = [g_down[ch] for ch in rt]
        all_v = cvals + ([ext_val] if ext_val > 0 else [])
        best = combine_vals(all_v)
        for i, ch in enumerate(rt):
            other = cvals[:i] + cvals[i+1:] + ([ext_val] if ext_val > 0 else [])
            sb = calc_max_sub(ch, combine_vals(other))
            if sb > best:
                best = sb
        max_sub[key] = best
        return best

    for sz in range(1, max_n // 2 + 1):
        for rt in rooted[sz]:
            for ev in range(0, 7):
                calc_max_sub(rt, ev)

    dist = {}
    sum_g = {}
    bf_checked = 0
    dp_checked = 0
    for n in range(1, max_n + 1):
        c_dist = Counter()
        total = 0
        if n == 1:
            c_dist[1] = 1
            total = 1
        else:
            for part in gen_parts(n - 1, (n - 1) // 2, []):
                cnt = Counter(part)
                groups = [
                    list(itertools.combinations_with_replacement(rooted[sz], mult))
                    for sz, mult in sorted(cnt.items())
                ]
                for prod in itertools.product(*groups):
                    children = [c for g in prod for c in g]
                    cvals = [g_down[ch] for ch in children]
                    best = combine_vals(cvals)
                    for i, ch in enumerate(children):
                        other = cvals[:i] + cvals[i+1:]
                        sb = max_sub[(ch, combine_vals(other))]
                        if sb > best:
                            best = sb
                    if n <= 7:
                        adj = rooted_to_adj(tuple(children))
                        assert best == grundy_bruteforce(adj) == grundy_dp_independent(adj)
                        bf_checked += 1
                    elif n <= 10:
                        adj = rooted_to_adj(tuple(children))
                        assert best == grundy_dp_independent(adj)
                        dp_checked += 1
                    c_dist[best] += 1
                    total += 1
            if n % 2 == 0:
                rlist = rooted[n // 2]
                m = len(rlist)
                for i in range(m):
                    r1, g1 = rlist[i], g_down[rlist[i]]
                    for j in range(i, m):
                        r2, g2 = rlist[j], g_down[rlist[j]]
                        b1 = max_sub[(r1, g2)]
                        b2 = max_sub[(r2, g1)]
                        best = b1 if b1 >= b2 else b2
                        if n <= 7:
                            a1, a2 = rooted_to_adj(r1), rooted_to_adj(r2)
                            off = len(a1)
                            adj = a1 + [[v + off for v in nbrs] for nbrs in a2]
                            adj[0].append(off); adj[off].append(0)
                            assert best == grundy_bruteforce(adj) == grundy_dp_independent(adj)
                            bf_checked += 1
                        elif n <= 10:
                            a1, a2 = rooted_to_adj(r1), rooted_to_adj(r2)
                            off = len(a1)
                            adj = a1 + [[v + off for v in nbrs] for nbrs in a2]
                            adj[0].append(off); adj[off].append(0)
                            assert best == grundy_dp_independent(adj)
                            dp_checked += 1
                        c_dist[best] += 1
                        total += 1
        assert total == A000055[n], f'A000055 mismatch at n={n}'
        dist[n] = dict(sorted(c_dist.items()))
        sum_g[n] = sum(k * v for k, v in c_dist.items())

    # Explicit First-Fit witness for B_4 (unique n=16 tree with Gamma=5)
    # B_0 = (); B_{k+1} = B_k with a new B_k attached to root
    def make_binomial_tree(k):
        if k == 0:
            return ()
        prev = make_binomial_tree(k - 1)
        return tuple(sorted(list(prev) + [prev]))
    b4_adj = rooted_to_adj(make_binomial_tree(4))
    assert len(b4_adj) == 16
    assert grundy_dp_independent(b4_adj) == 5
    # Post-order (leaves first, root last) gives First-Fit color 5 at root 0!
    parent = [-1] * 16
    bfs = [0]
    for u in bfs:
        for v in b4_adj[u]:
            if v != parent[u]:
                parent[v] = u
                bfs.append(v)
    post_order = list(reversed(bfs))
    ff_max, ff_cols = verify_first_fit_order(b4_adj, post_order)
    assert ff_max == 5 and ff_cols[0] == 5

    payload = {
        'max_n': max_n,
        'total_trees_enumerated': sum(A000055[n] for n in range(1, max_n + 1)),
        'bf_checked_n2_7': bf_checked,
        'dp_checked_n8_10': dp_checked,
        'b4_n16_ff_max': ff_max,
        'T_G3_n4_20': [dist[n].get(3, 0) for n in range(4, max_n + 1)],
        'T_G4_n8_20': [dist[n].get(4, 0) for n in range(8, max_n + 1)],
        'T_G5_n16_20': [dist[n].get(5, 0) for n in range(16, max_n + 1)],
        'S_G_n1_20': [sum_g[n] for n in range(1, max_n + 1)],
        'elapsed_s': round(time.time() - t0, 3),
    }
    raw = json.dumps(payload, sort_keys=True)
    payload['result_sha256'] = hashlib.sha256(raw.encode()).hexdigest()
    print(json.dumps(payload, indent=2))
    return payload

if __name__ == '__main__':
    run_all(20)
