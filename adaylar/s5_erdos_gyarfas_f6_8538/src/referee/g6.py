#!/usr/bin/env python3
"""Bagimsiz hakem dogrulayicisi: graph6 okuyucu ve temel denetimler (numpy ile hizli)."""
import sys
import numpy as np


def read_g6(path):
    with open(path, 'rb') as f:
        s = f.readline().strip()
    if s.startswith(b'>>graph6<<'):
        s = s[10:]
    b = np.frombuffer(s, dtype=np.uint8).astype(np.int64) - 63
    if b[0] == 63:  # '~'
        if b[1] == 63:
            raise ValueError('n > 258047 desteklenmiyor')
        n = (int(b[1]) << 12) | (int(b[2]) << 6) | int(b[3])
        body = b[4:]
    else:
        n = int(b[0])
        body = b[1:]
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    if len(body) != need:
        raise ValueError(f'govde uzunlugu {len(body)} != beklenen {need}')
    if body.min() < 0 or body.max() > 63:
        raise ValueError('gecersiz graph6 karakteri')
    bits = np.unpackbits(body.astype(np.uint8)[:, None], axis=1)[:, 2:].reshape(-1)[:nbits]
    # dolgu bitleri sifir olmali
    pad = np.unpackbits(body.astype(np.uint8)[:, None], axis=1)[:, 2:].reshape(-1)[nbits:]
    if pad.any():
        raise ValueError('dolgu bitleri sifir degil')
    k = np.nonzero(bits)[0].astype(np.int64)
    # k = j*(j-1)/2 + i, 0<=i<j
    j = np.floor((1 + np.sqrt(1 + 8 * k.astype(np.float64))) / 2).astype(np.int64)
    # duzeltme (kayan nokta)
    for _ in range(3):
        over = j * (j - 1) // 2 > k
        j[over] -= 1
        under = (j + 1) * j // 2 <= k
        j[under] += 1
    i = k - j * (j - 1) // 2
    assert np.all((i >= 0) & (i < j))
    edges = np.stack([i, j], axis=1)
    adj = [[] for _ in range(n)]
    for a, c in edges.tolist():
        adj[a].append(c)
        adj[c].append(a)
    for x in adj:
        x.sort()
    return n, adj, edges


def basic_checks(n, adj):
    degs = [len(a) for a in adj]
    cubic = all(d == 3 for d in degs)
    simple = all(len(set(a)) == len(a) and (v not in a) for v, a in enumerate(adj))
    # baglilik
    seen = [False] * n
    seen[0] = True
    st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if not seen[y]:
                seen[y] = True
                st.append(y)
    conn = all(seen)
    # iki parcali mi
    col = [-1] * n
    bip = True
    for s0 in range(n):
        if col[s0] != -1:
            continue
        col[s0] = 0
        st = [s0]
        while st:
            x = st.pop()
            for y in adj[x]:
                if col[y] == -1:
                    col[y] = 1 - col[x]
                    st.append(y)
                elif col[y] == col[x]:
                    bip = False
    return dict(n=n, m=sum(degs) // 2, cubic=cubic, simple=simple, connected=conn,
                bipartite=bip, mindeg=min(degs), maxdeg=max(degs))


def girth(n, adj):
    best = 10 ** 9
    from collections import deque
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        dq = deque([s])
        while dq:
            x = dq.popleft()
            if 2 * dist[x] + 1 >= best:
                break
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    par[y] = x
                    dq.append(y)
                elif par[x] != y:
                    best = min(best, dist[x] + dist[y] + 1)
    return best


def write_adjlist(path, n, adj):
    with open(path, 'w') as f:
        f.write(f'{n}\n')
        for v in range(n):
            f.write(' '.join(map(str, adj[v])) + '\n')


if __name__ == '__main__':
    for p in sys.argv[1:]:
        n, adj, _ = read_g6(p)
        info = basic_checks(n, adj)
        print(p, info)
