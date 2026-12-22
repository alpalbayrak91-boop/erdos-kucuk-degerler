#!/usr/bin/env python3
"""Independent Python verification of Erdos #272 dyadic zigzag c=3..6 exact ZPK closure,
1-private-kill co-optimal extension counts (OEIS A054567(c-2)), and Z_zigzag(c) for c=3..10.
Account: veira8897 | Packet: FLEX-202612152246-BC8A61 | Date: 2026-12-22
"""
import itertools
import time
from math import comb, gcd


def is_ap_sorted(v):
    n = len(v)
    if n <= 2:
        return n >= 1
    d = v[1] - v[0]
    for i in range(1, n - 1):
        if v[i + 1] - v[i] != d:
            return False
    return True


def passes_local_cover_gcd(A_sorted, z, C_set, A_set, N):
    n = len(A_sorted)
    for i in range(n):
        x = A_sorted[i]
        if x == z:
            continue
        for j in range(i + 1, n):
            y = A_sorted[j]
            if y == z:
                continue
            if x in C_set and y in C_set:
                continue
            v = sorted((z, x, y))
            if v[1] - v[0] == v[2] - v[1]:
                continue
            g = gcd(abs(x - z), abs(y - z))
            mn, mx = v[0], v[2]
            covered = False
            f = 1
            while f * f <= g:
                if g % f == 0:
                    for d in (f, g // f):
                        if all(pt in A_set for pt in range(mn + d, mx, d)):
                            tot = (mx - mn) // d + 1
                            if mn - d >= 1 and (mn - d) in A_set:
                                tot += 1
                            if mx + d <= N and (mx + d) in A_set:
                                tot += 1
                            if tot >= 4:
                                covered = True
                                break
                    if covered:
                        break
                f += 1
            if not covered:
                return False
    return True


def solve_zpk_py(c):
    N = (1 << c) + 1
    z = (1 << (c - 1)) + 1
    shifts = [(-2) ** k for k in range(c)]
    C_set = {z + s for s in shifts}
    Q = [x for x in range(1, N + 1) if x != z and x not in C_set]
    Q_set = set(Q)
    q_aps = [(q,) for q in Q]
    for i in range(len(Q)):
        for j in range(i + 1, len(Q)):
            a, b = Q[i], Q[j]
            d = b - a
            ap = [a, b]
            q_aps.append(tuple(ap))
            cur = b + d
            while cur <= N and cur in Q_set:
                ap.append(cur)
                q_aps.append(tuple(ap))
                cur += d
    C_list = sorted(C_set)
    c_subs = [sub for r in range(c + 1) for sub in itertools.combinations(C_list, r)]
    surv = []
    z_total = 0
    for p in q_aps:
        lp = len(p)
        for s in c_subs:
            if 1 + lp + len(s) < 4:
                continue
            z_total += 1
            A = sorted((z,) + p + s)
            if passes_local_cover_gcd(A, z, C_set, set(A), N):
                surv.append(frozenset(A))

    def get_kills(A):
        ks = set()
        arr = sorted(A)
        for i in range(len(arr)):
            x = arr[i]
            if x == z:
                continue
            for j in range(i + 1, len(arr)):
                y = arr[j]
                if y == z:
                    continue
                if x in C_set and y in C_set:
                    continue
                v = sorted((z, x, y))
                if v[1] - v[0] != v[2] - v[1]:
                    ks.add((x, y))
        return frozenset(ks)

    cur = list(surv)
    history = [z_total, len(cur)]
    while True:
        m = len(cur)
        kills = [get_kills(A) for A in cur]
        adj = [set() for _ in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                if is_ap_sorted(sorted(cur[i] & cur[j])):
                    adj[i].add(j)
                    adj[j].add(i)
        keep = []
        for i in range(m):
            sh = set()
            for j in adj[i]:
                sh |= kills[j]
            if kills[i].issubset(sh):
                keep.append(cur[i])
        if len(keep) == m:
            break
        cur = keep
        history.append(len(cur))

    m = len(cur)
    kills_list = [get_kills(A) for A in cur]
    all_k = sorted(set().union(*kills_list)) if kills_list else []
    k_idx = {k: i for i, k in enumerate(all_k)}
    kmask = [sum(1 << k_idx[k] for k in ks) for ks in kills_list]
    adj_mask = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if is_ap_sorted(sorted(cur[i] & cur[j])):
                adj_mask[i] |= (1 << j)
                adj_mask[j] |= (1 << i)
    order = sorted(range(m), key=lambda i: (kmask[i].bit_count(), -adj_mask[i].bit_count()))
    cur = [cur[i] for i in order]
    kmask = [kmask[i] for i in order]
    adj_mask = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if is_ap_sorted(sorted(cur[i] & cur[j])):
                adj_mask[i] |= (1 << j)
                adj_mask[j] |= (1 << i)

    best_f = 0
    best_cliques = [[]]
    nodes = 0

    def dfs(clq, cm, uk):
        nonlocal best_f, best_cliques, nodes
        nodes += 1
        cf = len(clq) - uk.bit_count()
        if cf > best_f:
            best_f = cf
            best_cliques = [list(clq)]
        elif cf == best_f:
            best_cliques.append(list(clq))
        if cf + cm.bit_count() < best_f:
            return
        while cm:
            lsb = cm & -cm
            v = lsb.bit_length() - 1
            cm ^= lsb
            if cf + cm.bit_count() + 1 < best_f:
                break
            dfs(clq + [v], cm & adj_mask[v], uk | kmask[v])

    dfs([], (1 << m) - 1, 0)
    base = comb(N, 2) - comb(c + 1, 2)
    max_G = base + best_f
    return {
        "c": c, "N": N, "z": z, "history": history, "nodes": nodes,
        "best_f": best_f, "max_G": max_G, "loss": comb(N, 2) - max_G,
        "opt_peeled": len(best_cliques),
    }


def main():
    t0 = time.time()
    expected = {3: 35, 4: 134, 5: 524, 6: 2073}
    for c in range(3, 7):
        r = solve_zpk_py(c)
        assert r["max_G"] == expected[c]
        assert r["history"][-1] == 6 * c - 8
        print(
            f"ZPK_PY c={c} N={r['N']} z={r['z']} core={r['history'][-1]} "
            f"max_G={r['max_G']} loss={r['loss']} opt_peeled={r['opt_peeled']} "
            f"nodes={r['nodes']} history={r['history']}"
        )

    for c in range(3, 11):
        N = (1 << c) + 1
        z = (1 << (c - 1)) + 1
        shifts = [(-2) ** k for k in range(c)]
        C_set = {z + s for s in shifts}
        Q_set = set(range(1, N + 1)) - {z} - C_set
        Z = []
        for j in range(c - 1):
            s = shifts[j]
            Z.append(frozenset((z - 2 * s, z - s, z, z + s)))
            Z.append(frozenset((z - s, z, z + s, z + 2 * s)))
            Z.append(frozenset((z - 2 * s, z - s, z, z + s, z + 2 * s)))
        for j in range(c - 2):
            s = shifts[j]
            Z.append(frozenset((z, z + s, z + 2 * s, z + 4 * s)))
        assert len(set(Z)) == 4 * c - 5
        assert all(all(1 <= x <= N for x in A) for A in Z)
        assert all(is_ap_sorted(sorted(A & Q_set)) for A in Z)
        assert all(
            is_ap_sorted(sorted(Z[i] & Z[j]))
            for i in range(len(Z))
            for j in range(i + 1, len(Z))
        )
        kills = set()
        for A in Z:
            arr = sorted(A)
            for i in range(len(arr)):
                x = arr[i]
                if x == z:
                    continue
                for j in range(i + 1, len(arr)):
                    y = arr[j]
                    if y == z:
                        continue
                    if x in C_set and y in C_set:
                        continue
                    if not is_ap_sorted(sorted((z, x, y))):
                        kills.add((x, y))
        assert len(kills) == c - 1
        g_sz = comb(N, 2) - comb(c + 1, 2) + len(Z) - len(kills)
        loss = comb(N, 2) - g_sz
        assert loss == (c - 3) * (c - 2) // 2 + 1
        print(f"Z_ZIGZAG c={c} N={N} |Z|={len(Z)} |kills|={len(kills)} |G|={g_sz} loss={loss} OK")

    print(f"ALL_PYTHON_CHECKS_PASSED elapsed={time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
