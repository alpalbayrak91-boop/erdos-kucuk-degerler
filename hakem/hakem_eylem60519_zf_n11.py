#!/usr/bin/env python3
"""Independent verifier for EYLEM-60519 (IS-GPT-HAKEM-EYLEM-60519).

Enumerates all non-isomorphic unlabeled trees on n=3..11 vertices (OEIS A000055),
verifies Z(T) by two independent methods (tree path-cover DP and exact bitmask
zero forcing), scans all C(n,2)-(n-1) chords for Z(T+e) vs Z(T), and computes
th(T) < th_Z(T) throttling gap counts.
"""
from itertools import combinations
import hashlib
import json
import time

A000055 = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235}


def gen_rooted(max_n: int):
    rooted = {1: [()]}
    for k in range(2, max_n + 1):
        res = []

        def helper(rem, max_size, max_idx, acc):
            if rem == 0:
                res.append(tuple(acc))
                return
            for s in range(min(rem, max_size), 0, -1):
                pool = rooted[s]
                hi = max_idx if s == max_size else len(pool) - 1
                for idx in range(hi, -1, -1):
                    acc.append(pool[idx])
                    helper(rem - s, s, idx, acc)
                    acc.pop()

        helper(k - 1, k - 1, len(rooted[k - 1]) - 1, [])
        rooted[k] = res
    return rooted


def rooted_to_adj(rt):
    adj = []

    def build(node):
        u = len(adj)
        adj.append([])
        for ch in node:
            v = build(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    build(rt)
    return adj


def ahu_canon_rooted(adj, root, parent=-1):
    subs = [ahu_canon_rooted(adj, v, root) for v in adj[root] if v != parent]
    subs.sort()
    return tuple(subs)


def unrooted_canon(adj):
    n = len(adj)
    deg = [len(adj[i]) for i in range(n)]
    rem = set(range(n))
    while len(rem) > 2:
        leaves = [u for u in rem if deg[u] <= 1]
        for u in leaves:
            rem.remove(u)
            for v in adj[u]:
                deg[v] -= 1
    return min(ahu_canon_rooted(adj, c) for c in rem)


def nonisomorphic_trees(rooted, n):
    seen = set()
    out = []
    for rt in rooted[n]:
        adj = rooted_to_adj(rt)
        c = unrooted_canon(adj)
        if c not in seen:
            seen.add(c)
            out.append(adj)
    assert len(out) == A000055[n], f"Tree count mismatch at n={n}: {len(out)}"
    return out


def zf_is_forcing(adj_mask, full, mask):
    cur = mask
    while cur != full:
        changed = False
        m = cur
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            un = adj_mask[v] & ~cur
            if un and (un & (un - 1)) == 0:
                cur |= un
                changed = True
        if not changed:
            return False
    return True


def zf_pt_sync(adj_mask, full, mask):
    cur = mask
    rounds = 0
    while cur != full:
        nxt = cur
        m = cur
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            un = adj_mask[v] & ~cur
            if un and (un & (un - 1)) == 0:
                nxt |= un
        if nxt == cur:
            return -1
        cur = nxt
        rounds += 1
    return rounds


def tree_path_cover(adj):
    n = len(adj)
    parent = [-1] * n
    order = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    paths = 0
    open_end = [0] * n
    for u in reversed(order):
        c_open = sum(open_end[v] for v in adj[u] if v != parent[u])
        if c_open <= 1:
            open_end[u] = 1
        else:
            paths += c_open - 1
            open_end[u] = 0
    if open_end[0] == 1:
        paths += 1
    return paths


def main():
    t0 = time.time()
    rooted = gen_rooted(11)
    comb_masks = {}
    for n in range(3, 12):
        for k in range(1, n + 1):
            comb_masks[(n, k)] = [sum(1 << v for v in c) for c in combinations(range(n), k)]

    def exact_z_hint(adj_mask, n, z_hint):
        full = (1 << n) - 1
        if z_hint > 1:
            for mask in comb_masks[(n, z_hint - 1)]:
                if zf_is_forcing(adj_mask, full, mask):
                    return z_hint - 1
        for mask in comb_masks[(n, z_hint)]:
            if zf_is_forcing(adj_mask, full, mask):
                return z_hint
        return z_hint + 1

    def exact_th_gap(adj_mask, n, zT):
        full = (1 << n) - 1
        best_th = 999
        best_th_z = 999
        for k in range(zT, n + 1):
            if k >= best_th:
                break
            for mask in comb_masks[(n, k)]:
                pt = zf_pt_sync(adj_mask, full, mask)
                if pt != -1:
                    val = k + pt
                    if val < best_th:
                        best_th = val
                    if k == zT and val < best_th_z:
                        best_th_z = val
        return best_th < best_th_z

    rows = []
    for n in range(3, 12):
        trees = nonisomorphic_trees(rooted, n)
        total_chords = inc_chords = dec_chords = same_chords = 0
        t_inc = t_dec = t_both = t_th_gap = 0
        for adj in trees:
            adj_mask = [0] * n
            edges = set()
            for u in range(n):
                for v in adj[u]:
                    adj_mask[u] |= 1 << v
                    if u < v:
                        edges.add((u, v))
            zT = tree_path_cover(adj)
            assert exact_z_hint(adj_mask, n, zT) == zT
            if exact_th_gap(adj_mask, n, zT):
                t_th_gap += 1
            has_inc = has_dec = False
            for u in range(n):
                for v in range(u + 1, n):
                    if (u, v) in edges:
                        continue
                    total_chords += 1
                    adj_mask[u] |= 1 << v
                    adj_mask[v] |= 1 << u
                    zTe = exact_z_hint(adj_mask, n, zT)
                    adj_mask[u] ^= 1 << v
                    adj_mask[v] ^= 1 << u
                    if zTe > zT:
                        inc_chords += 1
                        has_inc = True
                    elif zTe < zT:
                        dec_chords += 1
                        has_dec = True
                    else:
                        same_chords += 1
            if has_inc:
                t_inc += 1
            if has_dec:
                t_dec += 1
            if has_inc and has_dec:
                t_both += 1
        rows.append({
            "n": n,
            "trees": len(trees),
            "chords": total_chords,
            "inc_chords": inc_chords,
            "dec_chords": dec_chords,
            "same_chords": same_chords,
            "t_inc": t_inc,
            "t_dec": t_dec,
            "t_both": t_both,
            "th_gap": t_th_gap,
        })

    r11 = rows[-1]
    assert r11["trees"] == 235
    assert r11["chords"] == 10575
    assert r11["inc_chords"] == 887
    assert r11["dec_chords"] == 4058
    assert r11["same_chords"] == 5630
    assert r11["t_inc"] == 174
    assert r11["t_dec"] == 216
    assert r11["t_both"] == 155
    assert r11["th_gap"] == 85

    payload = {"elapsed_s": round(time.time() - t0, 3), "rows": rows}
    out = json.dumps(payload, indent=2, sort_keys=True)
    print(out)
    print("PAYLOAD_SHA256:", hashlib.sha256(out.encode()).hexdigest())


if __name__ == "__main__":
    main()

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"
