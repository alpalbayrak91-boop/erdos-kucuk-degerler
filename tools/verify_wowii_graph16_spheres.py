#!/usr/bin/env python3
"""Independent verification for WrittenOnTheWallII/GraphConjecture16.lean:
1. Verifies the 14-vertex obstruction G2+(2,9) showing distance-sphere independent
   sets rooted at a single vertex u cannot alone establish 2*(r-1) + maxL <= b(G)
   for r >= 3 (radius r=5, ecc(0)=5, sum_{d>=2} alpha(S_d(0)) = 6 < 7 = 2*r - 3,
   while exact b(G) = 13 >= 11 = 2*(r-1) + maxL).
2. Exhaustively checks all 728 labeled connected graphs on n=5 vertices against
   both the sphere lower bound (ecc(u) + indepNeighborsCard(u) <= b(G)) and
   the full GraphConjecture16 inequality (2*(r-1) + maxL <= b(G)).
"""

from collections import deque


def analyze_graph(n: int, edges: list[tuple[int, int]]):
    adj = [0] * n
    adj_list = [[] for _ in range(n)]
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        adj_list[u].append(v)
        adj_list[v].append(u)

    dists = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj_list[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        if -1 in d:
            return None
        dists.append(d)

    eccs = [max(d) for d in dists]
    radius = min(eccs)

    def alpha(vs: list[int]) -> int:
        best = 0
        for mask in range(1, 1 << len(vs)):
            pc = mask.bit_count()
            if pc <= best:
                continue
            sub = [vs[i] for i in range(len(vs)) if (mask >> i) & 1]
            ok = True
            for i, u in enumerate(sub):
                for v in sub[i + 1 :]:
                    if (adj[u] >> v) & 1:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                best = pc
        return best

    indep_nbrs = [alpha(adj_list[u]) for u in range(n)]
    max_l = max(indep_nbrs)

    best_b = 0
    best_witness = []
    for mask in range(1, 1 << n):
        pc = mask.bit_count()
        if pc <= best_b:
            continue
        verts = [v for v in range(n) if (mask >> v) & 1]
        color = {}
        ok = True
        for s in verts:
            if s in color:
                continue
            color[s] = 0
            q = deque([s])
            while q and ok:
                u = q.popleft()
                m = adj[u] & mask
                while m:
                    lb = m & -m
                    v = lb.bit_length() - 1
                    m ^= lb
                    if v not in color:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        ok = False
                        break
        if ok:
            best_b = pc
            best_witness = verts

    return {
        "n": n,
        "m": len(edges),
        "radius": radius,
        "eccs": eccs,
        "dists": dists,
        "indep_nbrs": indep_nbrs,
        "max_l": max_l,
        "b": best_b,
        "witness": best_witness,
        "alpha_fn": alpha,
    }


def main() -> None:
    n14 = 14
    edges14 = (
        [(i, (i + 1) % 11) for i in range(11)]
        + [(3, 8), (4, 7), (2, 9), (0, 11), (11, 12), (12, 13)]
    )
    res14 = analyze_graph(n14, edges14)
    assert res14 is not None
    assert res14["radius"] == 5
    assert res14["eccs"][0] == 5
    assert res14["indep_nbrs"][0] == 3
    assert res14["b"] == 13
    spheres = {}
    for v in range(n14):
        spheres.setdefault(res14["dists"][0][v], []).append(v)
    sphere_sum_ge2 = sum(
        res14["alpha_fn"](vs) for d, vs in spheres.items() if d >= 2
    )
    assert sphere_sum_ge2 == 6
    assert sphere_sum_ge2 < 2 * res14["radius"] - 3
    assert 2 * (res14["radius"] - 1) + res14["max_l"] <= res14["b"]
    print(
        f"G2+(2,9) PASS: r={res14['radius']}, ecc(0)={res14['eccs'][0]}, "
        f"sum_{{d>=2}} alpha(S_d(0))={sphere_sum_ge2} < {2*res14['radius']-3}, "
        f"b(G)={res14['b']} >= {2*(res14['radius']-1)+res14['max_l']}"
    )

    checked = 0
    for mask in range(1, 1 << 10):
        edges = []
        idx = 0
        for i in range(5):
            for j in range(i + 1, 5):
                if (mask >> idx) & 1:
                    edges.append((i, j))
                idx += 1
        res = analyze_graph(5, edges)
        if res is None:
            continue
        for u in range(5):
            assert res["eccs"][u] + res["indep_nbrs"][u] <= res["b"]
        assert 2 * (res["radius"] - 1) + res["max_l"] <= res["b"]
        checked += 1
    assert checked == 728
    print(f"Exhaustive n=5 PASS: {checked} labeled connected graphs verified.")


if __name__ == "__main__":
    main()
