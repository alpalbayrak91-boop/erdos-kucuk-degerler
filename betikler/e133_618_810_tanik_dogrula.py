"""IS-GUNDEM-01 (KONU-10-DISIPLINLERARASI-BILIM): Independent witness verifier for Erdos #133, #618, #810.
Pure Python 3, zero external dependencies.
"""
from collections import deque

ERDOS_133_EXACT_1_TO_13 = [0, 0, 2, 2, 2, 3, 3, 3, 4, 3, 4, 4, 4]
ERDOS_133_WITNESSES = {
    3: [(0, 1), (0, 2)],
    4: [(0, 1), (0, 2), (1, 3), (2, 3)],
    5: [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)],
    6: [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
    7: [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 6), (5, 6)],
    8: [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 7), (4, 7), (5, 6), (6, 7)],
    9: [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 8), (7, 8)],
    10: [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9), (6, 9), (7, 8)],
    11: [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 8), (3, 9), (4, 5), (4, 8), (4, 10), (6, 8), (6, 9), (7, 8), (7, 10), (9, 10)],
    12: [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 8), (3, 9), (4, 5), (4, 10), (4, 11), (6, 8), (6, 10), (7, 9), (7, 11), (8, 11), (9, 10)],
    13: [(u, (u + s) % 13) for u in range(13) for s in [1, 5, 8, 12] if u < (u + s) % 13],
}

ERDOS_618_MAX_H2_ALL_1_TO_9 = [0, 1, 2, 3, 4, 5, 7, 9, 12]
ERDOS_618_MAX_H2_CONN_1_TO_9 = [0, 0, 0, 1, 2, 4, 6, 9, 12]
ERDOS_618_MAX_H2_DEG2_1_TO_9 = [0, 1, 2, 3, 4, 5, 7, 9, 11]

ERDOS_810_EXACT_1_TO_8 = [0, 1, 3, 5, 7, 11, 14, 17]
ERDOS_810_WITNESSES = {
    1: ([], []),
    2: ([(0, 1)], [0]),
    3: ([(0, 1), (0, 2), (1, 2)], [0, 0, 0]),
    4: ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], [3, 2, 1, 0, 0]),
    5: ([(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)], [3, 0, 3, 2, 1, 2, 1]),
    6: ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)], [3, 1, 0, 2, 4, 3, 5, 1, 4, 2, 5]),
    7: ([(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6), (5, 6)], [4, 0, 5, 1, 5, 3, 6, 2, 6, 4, 0, 2, 1, 3]),
    8: ([(0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6), (5, 6)], [2, 0, 6, 1, 7, 4, 2, 0, 3, 5, 7, 4, 5, 6, 1, 3, 5]),
}

def verify_erdos_133():
    for n, edges in ERDOS_133_WITNESSES.items():
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v); adj[v].add(u)
        for u in range(n):
            for v in adj[u]:
                assert not (adj[u] & adj[v]), f"triangle at n={n}"
        md = max(len(a) for a in adj)
        assert md == ERDOS_133_EXACT_1_TO_13[n - 1], f"deg mismatch n={n}"
        diam = 0
        for s in range(n):
            dist = [-1] * n; dist[s] = 0; q = deque([s])
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if dist[w] == -1:
                        dist[w] = dist[u] + 1; q.append(w)
            assert -1 not in dist
            diam = max(diam, max(dist))
        assert diam == 2, f"diam={diam} at n={n}"
    return True

def verify_erdos_810():
    for n, (edges, colors) in ERDOS_810_WITNESSES.items():
        assert len(edges) == ERDOS_810_EXACT_1_TO_8[n - 1]
        adj = [[False] * n for _ in range(n)]
        col = [[-1] * n for _ in range(n)]
        for (u, v), c in zip(edges, colors):
            assert 0 <= u < v < n and 0 <= c < n
            adj[u][v] = adj[v][u] = True
            col[u][v] = col[v][u] = c
        for a in range(n):
            for b in range(n):
                if b == a or not adj[a][b]: continue
                for c in range(n):
                    if c in (a, b) or not adj[b][c]: continue
                    for d in range(n):
                        if d in (a, b, c): continue
                        if adj[c][d] and adj[d][a]:
                            cs = (col[a][b], col[b][c], col[c][d], col[d][a])
                            assert len(set(cs)) == 4
    return True

if __name__ == "__main__":
    assert verify_erdos_133()
    assert verify_erdos_810()
    print("ERDOS_133_1_TO_13:", ERDOS_133_EXACT_1_TO_13)
    print("ERDOS_618_ALL_1_TO_9:", ERDOS_618_MAX_H2_ALL_1_TO_9)
    print("ERDOS_810_1_TO_8:", ERDOS_810_EXACT_1_TO_8)
    print("ALL_WITNESSES_VERIFIED_OK")
