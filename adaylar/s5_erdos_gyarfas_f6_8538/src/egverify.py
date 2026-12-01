#!/usr/bin/python3
"""Independent verifier: explicit graph (graph6 or adjacency) -> cubic? simple? and the exact set of
cycle lengths up to a bound, by plain depth-first enumeration of simple cycles (no gadget theory).
Only suitable for small graphs / small length bounds; it shares no code with the optimiser model.
"""
import sys


def read_g6(s):
    s = s.strip()
    d = [ord(c) - 63 for c in s]
    if d[0] <= 62:
        n = d[0]; d = d[1:]
    else:
        n = (d[1] << 12) | (d[2] << 6) | d[3]; d = d[4:]
    adj = [[] for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if (d[k // 6] >> (5 - k % 6)) & 1:
                adj[i].append(j); adj[j].append(i)
            k += 1
    return adj


def cycle_length_counts(adj, maxlen):
    """count[L] = number of simple cycles of length L (each counted once), for L <= maxlen."""
    n = len(adj)
    cnt = [0] * (maxlen + 1)
    for s in range(n):
        on = bytearray(n); on[s] = 1
        stack = [(s, 0, 0)]
        # iterative DFS: (vertex, depth, second vertex) ; count each cycle once via second < last
        def dfs(u, depth, second):
            for v in adj[u]:
                if v == s:
                    if depth >= 2 and second < u:
                        cnt[depth + 1] += 1
                elif v > s and not on[v] and depth + 1 < maxlen:
                    on[v] = 1
                    dfs(v, depth + 1, second if depth else v)
                    on[v] = 0
        dfs(s, 0, -1)
    return cnt


def check(adj, k, verbose=True):
    n = len(adj)
    ok = True
    if any(len(a) != 3 for a in adj) or any(len(set(a)) != 3 for a in adj) or any(x in adj[x] for x in range(n)):
        ok = False
        if verbose:
            print('NOT a simple cubic graph')
    for x in range(n):
        for w in adj[x]:
            if x not in adj[w]:
                ok = False
    # connected?
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v); st.append(v)
    conn = len(seen) == n
    top = 2 ** k
    sys.setrecursionlimit(10000)
    cnt = cycle_length_counts(adj, top)
    bad = {L: cnt[L] for L in [2 ** m for m in range(2, k + 1)] if cnt[L]}
    if verbose:
        print(f'n={n} cubic_simple={ok} connected={conn} cycle counts (len:count) up to {top}: '
              + ' '.join(f'{L}:{c}' for L, c in enumerate(cnt) if c))
        print('forbidden lengths present:', bad if bad else 'NONE')
    return ok and conn and not bad


if __name__ == '__main__':
    k = int(sys.argv[2])
    for line in open(sys.argv[1]):
        if line.strip():
            print('VERDICT', check(read_g6(line), k))
