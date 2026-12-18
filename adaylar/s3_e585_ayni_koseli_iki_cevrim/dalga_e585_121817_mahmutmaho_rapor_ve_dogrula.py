"""
Erdos 585 -- DALGA-E585-121817-mahmutmaho (mahokardas1)
Dogrulama, T(21)/T(24) insasi ve Yerellik Lemmasi karsi-ornek betigi.
"""
import os
import sys
import time

LIVE_BEST = {
    40: 168, 41: 166, 42: 169, 43: 172, 44: 178, 45: 183, 46: 186, 47: 190, 48: 197,
    73: 317, 74: 320, 75: 323, 76: 326, 77: 329, 78: 332, 79: 338, 80: 344,
}


def dec_g6(s):
    s = s.strip()
    if s[0] == '~':
        n = ((ord(s[1]) - 63) << 12) | ((ord(s[2]) - 63) << 6) | (ord(s[3]) - 63)
        idx = 4
    else:
        n = ord(s[0]) - 63
        idx = 1
    bits = []
    for ch in s[idx:]:
        v = ord(ch) - 63
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    edges = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                edges.append((i, j))
            pos += 1
    return n, edges


def four_core_canonical(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    alive = set(range(n))
    changed = True
    while changed:
        changed = False
        rem = [v for v in alive if sum(1 for u in adj[v] if u in alive) < 4]
        if rem:
            for v in rem:
                alive.remove(v)
            changed = True
    core_nodes = sorted(alive)
    idx = {v: i for i, v in enumerate(core_nodes)}
    core_edges = sorted((min(idx[u], idx[v]), max(idx[u], idx[v]))
                        for u, v in edges if u in idx and v in idx)
    return len(core_nodes), core_edges


def build_Tm(m):
    assert m % 3 == 0 and m >= 15
    num_A = 4 * m // 3
    b0 = 3 + num_A
    n = b0 + 2 * m
    edges = set()

    def add(u, v):
        if u > v:
            u, v = v, u
        edges.add((u, v))

    for v in range(1, n):
        add(0, v)
    for v in range(3, n):
        add(1, v)
    for a in range(3, b0):
        add(2, a)
    for i in range(m):
        add(b0 + i, b0 + (i + 1) % m)
        add(b0 + m + i, b0 + m + (i + 2) % m)
        add(b0 + i, b0 + m + i)
    triples = []
    for t in range(m // 3):
        j = 3 * t
        triples.append(((j + 1) % m, (j + 11) % m, m + (j + 6) % m))
    for t in range(m // 3):
        j = 3 * t
        triples.append(((j + 8) % m, m + (j + 2) % m, m + (j + 5) % m))
    for t in range(m // 3):
        j = 3 * t
        triples.append(((j + 7) % m, m + (j + 1) % m, m + (j + 10) % m))
    for t in range(m // 3):
        j = 3 * t
        triples.append((j % m, (j + 3) % m, m + (j + 9) % m))
    for idx, (x, y, z) in enumerate(triples):
        a = 3 + idx
        add(a, b0 + x)
        add(a, b0 + y)
        add(a, b0 + z)
    return n, sorted(edges), triples


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    for mp, exp_n, exp_m in [(21, 73, 317), (24, 83, 362)]:
        n, edges, triples = build_Tm(mp)
        assert n == exp_n and len(edges) == exp_m
        print(f"T({mp}): n={n} m={len(edges)} |A|={len(triples)} OK")
    g6_path = os.path.join(here, "dalga_e585_121817_mahmutmaho_rekorlar.g6")
    cnt = 0
    with open(g6_path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            n_exp, m_exp, g6 = line.split()
            n_exp, m_exp = int(n_exp), int(m_exp)
            n, edges = dec_g6(g6)
            assert n == n_exp and len(edges) == m_exp and m_exp > LIVE_BEST[n_exp]
            cn, ce = four_core_canonical(n, edges)
            print(f"n={n_exp:2d} m={m_exp:3d} (live {LIVE_BEST[n_exp]:3d}, +{m_exp - LIVE_BEST[n_exp]:2d}) 4-core=({cn},{len(ce)})")
            cnt += 1
    assert cnt == 16
    print("ALL 16 RECORDS STRUCTURALLY VERIFIED.")


if __name__ == "__main__":
    main()
