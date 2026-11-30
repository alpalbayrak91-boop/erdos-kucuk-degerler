#!/usr/bin/env python3
"""Exact small-value computation and self-test for Erdos Problems #272, #443, and #563.
Matches FormalConjectures/ErdosProblems/{272,443,563}.lean definitions.
"""
from itertools import combinations


def is_nonempty_ap(mask: int) -> bool:
    if mask == 0:
        return False
    elems = [i for i in range(1, 20) if (mask >> (i - 1)) & 1]
    if len(elems) <= 2:
        return True
    d = elems[1] - elems[0]
    return all(elems[i] - elems[i - 1] == d for i in range(2, len(elems)))


def erdos272_max_arith_inter(N: int):
    nodes = list(range(1, 1 << N))
    m = len(nodes)
    adj = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if is_nonempty_ap(nodes[i] & nodes[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    order = sorted(range(m), key=lambda i: adj[i].bit_count(), reverse=True)
    inv = [0] * m
    for new_i, old_i in enumerate(order):
        inv[old_i] = new_i
    adj2 = [0] * m
    for new_i, old_i in enumerate(order):
        mask = 0
        a = adj[old_i]
        while a:
            b = a & -a
            j = b.bit_length() - 1
            mask |= 1 << inv[j]
            a &= ~b
        adj2[new_i] = mask
    best = [0]
    best_clique = [[]]

    def bk(R, P):
        if len(R) + P.bit_count() <= best[0]:
            return
        if P == 0:
            if len(R) > best[0]:
                best[0] = len(R)
                best_clique[0] = list(R)
            return
        u = -1
        u_deg = -1
        tmp = P
        while tmp:
            b = tmp & -tmp
            v = b.bit_length() - 1
            d = (adj2[v] & P).bit_count()
            if d > u_deg:
                u_deg = d
                u = v
            tmp &= ~b
        cand = P & ~adj2[u]
        while cand:
            v_bit = cand & -cand
            v = v_bit.bit_length() - 1
            bk(R + [v], P & adj2[v])
            P &= ~v_bit
            cand &= ~v_bit
            if len(R) + P.bit_count() <= best[0]:
                return

    bk([], (1 << m) - 1)
    return best[0], [nodes[order[i]] for i in best_clique[0]]


def erdos443_sets(max_m: int):
    return [{k * (m - k) for k in range(1, m // 2 + 1)} for m in range(max_m + 1)]


def erdos443_sequences(max_m: int = 300):
    sets = erdos443_sets(max_m)
    M_seq = []
    for m in range(1, min(31, max_m + 1)):
        M_seq.append(max((len(sets[n] & sets[m]) for n in range(1, m)), default=0))
    g_map = {}
    for m in range(2, max_m + 1):
        Am = sets[m]
        for n in range(1, m):
            c = len(sets[n] & Am)
            for s in range(1, c + 1):
                if s not in g_map:
                    g_map[s] = (m, n)
    g_seq = [g_map[s][0] for s in sorted(g_map)]
    return M_seq, g_seq


def erdos563_exists_balanced(n: int, m: int, num: int, den: int) -> bool:
    if m > n:
        return True
    adj = [0] * n

    def bt(v):
        if v == n:
            return True
        start_mask = 1 if v == 1 else 0
        end_mask = 2 if v == 1 else (1 << v)
        for mask in range(start_mask, end_mask):
            adj[v] = mask
            ok = True
            for k in range(m, v + 2):
                c2 = k * (k - 1) // 2
                lo = num * c2
                hi = (den - num) * c2
                for rest in combinations(range(v), k - 1):
                    e = sum(1 for u in rest if (mask >> u) & 1)
                    for i in range(k - 1):
                        u = rest[i]
                        for j in range(i + 1, k - 1):
                            if (adj[u] >> rest[j]) & 1:
                                e += 1
                    if not (lo < den * e < hi):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                for u in range(v):
                    if (mask >> u) & 1:
                        adj[u] |= 1 << v
                if bt(v + 1):
                    return True
                for u in range(v):
                    if (mask >> u) & 1:
                        adj[u] &= ~(1 << v)
            adj[v] = 0
        return False

    return bt(0)


def main():
    e272 = [erdos272_max_arith_inter(N)[0] for N in range(1, 8)]
    assert e272 == [1, 2, 4, 7, 12, 17, 23], f"E272 mismatch: {e272}"
    M443, g443 = erdos443_sequences(300)
    assert M443[:30] == [0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]
    assert g443[:10] == [5, 17, 31, 47, 73, 97, 111, 131, 213, 277]
    e563_q = []
    for n in range(1, 9):
        start_m = e563_q[-1] if e563_q else 2
        for m in range(start_m, n + 2):
            if erdos563_exists_balanced(n, m, 1, 4):
                e563_q.append(m)
                break
    assert e563_q == [2, 3, 3, 3, 3, 4, 4, 4]
    e563_t = []
    for n in range(1, 9):
        start_m = e563_t[-1] if e563_t else 2
        for m in range(start_m, n + 2):
            if erdos563_exists_balanced(n, m, 1, 3):
                e563_t.append(m)
                break
    assert e563_t == [2, 3, 4, 4, 4, 5, 5, 5]
    print("ALL PASS: E272=", e272, "g443=", g443[:10], "E563(1/4)=", e563_q, "E563(1/3)=", e563_t)


if __name__ == "__main__":
    main()
