#!/usr/bin/env python3
"""cyc_mitm dogrulayicisini kaba-kuvvet DFS dongu sayimina karsi sinar."""
import random, subprocess, sys, os
import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, '..', 'bin', 'cyc_mitm')
TMP = os.path.join(os.getcwd(), 'work', 'brute_validate')
os.makedirs(TMP, exist_ok=True)


def brute_counts(adj):
    n = len(adj)
    cnt = {}
    for s in range(n):
        path = [s]
        vis = [False] * n
        vis[s] = True

        def dfs(u):
            for v in adj[u]:
                if v < s:
                    continue
                if v == s:
                    if len(path) >= 3 and path[1] < path[-1]:
                        cnt[len(path)] = cnt.get(len(path), 0) + 1
                elif not vis[v]:
                    vis[v] = True
                    path.append(v)
                    dfs(v)
                    path.pop()
                    vis[v] = False
        dfs(s)
    return cnt


def mitm_counts(adj, Ls):
    n = len(adj)
    p = os.path.join(TMP, 'val_adj.txt')
    with open(p, 'w') as f:
        f.write(f'{n}\n')
        for v in range(n):
            f.write(' '.join(map(str, adj[v])) + '\n')
    out = subprocess.run([BIN, p] + [str(L) for L in Ls], capture_output=True, text=True, check=True).stdout
    res = {}
    for line in out.strip().splitlines():
        a, b = line.split()[:2]
        res[int(a.split('=')[1])] = int(b.split('=')[1])
    return res


def to_adj(G):
    G = nx.convert_node_labels_to_integers(G)
    return [sorted(G[v]) for v in range(G.number_of_nodes())]


tests = {
    'petersen': to_adj(nx.petersen_graph()),
    'heawood': to_adj(nx.heawood_graph()),
    'tutte_coxeter': to_adj(nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5)),
}
rng = random.Random(12345)
for i in range(4):
    G = nx.random_regular_graph(3, 18 + 2 * i, seed=rng.randrange(10**9))
    tests[f'rastgele_kubik_{18+2*i}'] = to_adj(G)

allok = True
for name, adj in tests.items():
    n = len(adj)
    Lmax = n if n <= 24 else 12
    b = brute_counts(adj) if n <= 24 else None
    Ls = list(range(3, Lmax + 1))
    m = mitm_counts(adj, Ls)
    if b is None:
        # buyuk graf: sadece L<=12 icin kaba kuvvet (sinirli)
        b = {}
        bb = brute_counts(adj) if n <= 30 else {}
        b = {L: bb.get(L, 0) for L in Ls}
    ok = all(m.get(L, 0) == b.get(L, 0) for L in Ls)
    allok &= ok
    print(name, 'n=', n, 'OK' if ok else 'UYUSMAZLIK', {L: m[L] for L in Ls if m[L]})
print('TUM TESTLER', 'GECTI' if allok else 'BASARISIZ')
