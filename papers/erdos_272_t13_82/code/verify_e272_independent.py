#!/usr/bin/env python3
"""
Independent verification script for Erdos Problem #272 (DNS-20261202-644c5c).
Verifies from scratch:
1. Exact values t(N) for N = 1..9 (1, 2, 4, 7, 12, 17, 23, 30, 39)
2. Exact non-starred values t_ns(N) for N = 3..8 (4, 7, 11, 16, 22, 29) and N=9 (37)
3. Full pairwise verification of the 82-member witness for t(13) >= 82
4. Canonical root counts and Szabo bound B(N) = C(N,2) + floor((N-1)/4) + 1 for N = 1..14
"""
import math
import time
import hashlib

def is_ap(mask: int, N: int) -> bool:
    if mask == 0:
        return False
    els = [i + 1 for i in range(N) if (mask >> i) & 1]
    if len(els) <= 2:
        return True
    d = els[1] - els[0]
    for k in range(2, len(els)):
        if els[k] - els[k - 1] != d:
            return False
    return True

def build_graph(N: int, non_starred_only: bool = False):
    ap = [False] * (1 << N)
    for m in range(1, 1 << N):
        ap[m] = is_ap(m, N)
    verts = [m for m in range(1, 1 << N) if (not non_starred_only or m.bit_count() >= 2)]
    M = len(verts)
    adj = [0] * M
    for i in range(M):
        mi = verts[i]
        row = 0
        for j in range(M):
            if i != j and ap[mi & verts[j]]:
                row |= (1 << j)
        adj[i] = row
    return verts, adj

def color_order(P: int, adj: list):
    """Greedy sequential coloring on bitmask P; returns (order, colors)."""
    order = []
    colors = []
    U = P
    c = 0
    while U:
        c += 1
        Q = U
        while Q:
            lsb = Q & -Q
            v = lsb.bit_length() - 1
            Q &= ~lsb
            U &= ~lsb
            order.append(v)
            colors.append(c)
            Q &= ~adj[v]
    return order, colors

def exact_max_clique(N: int, non_starred_only: bool = False):
    verts, adj = build_graph(N, non_starred_only)
    M = len(verts)
    # Sort vertices by degree descending for tighter coloring
    idx_order = sorted(range(M), key=lambda i: -adj[i].bit_count())
    verts = [verts[i] for i in idx_order]
    # Rebuild adj in new order
    ap = [False] * (1 << N)
    for m in range(1, 1 << N):
        ap[m] = is_ap(m, N)
    adj = [0] * M
    for i in range(M):
        mi = verts[i]
        row = 0
        for j in range(M):
            if i != j and ap[mi & verts[j]]:
                row |= (1 << j)
        adj[i] = row

    avoid = [0] * N
    for i, m in enumerate(verts):
        for e in range(N):
            if not ((m >> e) & 1):
                avoid[e] |= (1 << i)

    best = [0]
    best_clique = [[]]
    nodes = [0]
    cur = []

    def expand(P: int, cm: int):
        nodes[0] += 1
        if non_starred_only and cm != 0:
            # Must still eliminate every bit in cm
            best_e = -1
            best_cnt = 1 << 30
            tmp = cm
            while tmp:
                lsb = tmp & -tmp
                e = lsb.bit_length() - 1
                tmp &= ~lsb
                av = P & avoid[e]
                cnt = av.bit_count()
                if cnt == 0:
                    return
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_e = e
            # Also check color bound
            order, colors = color_order(P, adj)
            if not colors or len(cur) + colors[-1] <= best[0]:
                return
            av = P & avoid[best_e]
            Pw = P
            while av:
                lsb = av & -av
                v = lsb.bit_length() - 1
                av &= ~lsb
                Pw &= ~lsb
                cur.append(verts[v])
                new_cm = cm & verts[v]
                Pn = Pw & adj[v]
                if len(cur) > best[0] and new_cm == 0:
                    best[0] = len(cur)
                    best_clique[0] = list(cur)
                if Pn and len(cur) + Pn.bit_count() > best[0]:
                    expand(Pn, new_cm)
                cur.pop()
            return

        order, colors = color_order(P, adj)
        Pw = P
        for idx in range(len(order) - 1, -1, -1):
            if len(cur) + colors[idx] <= best[0]:
                return
            v = order[idx]
            Pw &= ~(1 << v)
            cur.append(verts[v])
            new_cm = cm & verts[v] if cur else verts[v]
            if not non_starred_only or new_cm == 0:
                if len(cur) > best[0]:
                    best[0] = len(cur)
                    best_clique[0] = list(cur)
            Pn = Pw & adj[v]
            if Pn and len(cur) + Pn.bit_count() > best[0]:
                expand(Pn, new_cm)
            cur.pop()

    full_P = (1 << M) - 1
    full_cm = (1 << N) - 1
    expand(full_P, full_cm if non_starred_only else 0)
    return best[0], best_clique[0], nodes[0]

def verify_family(N: int, fam: list, require_non_starred: bool = False):
    assert len(fam) == len(set(fam)), "Duplicate sets"
    for m in fam:
        assert 1 <= m < (1 << N), f"Invalid mask {m}"
    for i in range(len(fam)):
        for j in range(i + 1, len(fam)):
            assert is_ap(fam[i] & fam[j], N), f"Non-AP intersection: {fam[i]} & {fam[j]}"
    cm = (1 << N) - 1
    for m in fam:
        cm &= m
    if require_non_starred:
        assert cm == 0, f"Expected non-starred, got common mask {cm}"
    return cm

print("=== 1. Exact t(N) for N = 1..9 ===")
expected_t = {1:1, 2:2, 3:4, 4:7, 5:12, 6:17, 7:23, 8:30, 9:39}
for N in range(1, 10):
    t0 = time.time()
    val, fam, nd = exact_max_clique(N, non_starred_only=False)
    dt = time.time() - t0
    cm = verify_family(N, fam, require_non_starred=False)
    B_N = math.comb(N, 2) + (N - 1) // 4 + 1
    assert val == expected_t[N], f"Mismatch at N={N}: got {val}, expected {expected_t[N]}"
    print(f"N={N}: t(N)={val} (B(N)={B_N}, match={val==expected_t[N]}, nodes={nd}, time={dt:.3f}s, witness_kernel_mask={cm})")

print("\n=== 2. Exact t_ns(N) for N = 3..9 ===")
for N in range(3, 10):
    t0 = time.time()
    val, fam, nd = exact_max_clique(N, non_starred_only=True)
    dt = time.time() - t0
    cm = verify_family(N, fam, require_non_starred=True)
    exp = math.comb(N, 2) + 1
    assert val == exp, f"Mismatch t_ns at N={N}: got {val}, expected {exp}"
    print(f"N={N}: t_ns(N)={val} (C(N,2)+1={exp}, match={val==exp}, nodes={nd}, time={dt:.3f}s)")

print("\n=== 3. Witness t(13) >= 82 verification ===")
w82 = [496,4672,4161,4160,2114,2112,1344,1092,1088,584,576,448,336,320,224,192,112,96,84,80,73,72,68,66,65,64,585,4680,480,340,1360,240,6208,5184,4416,4288,4192,4176,4164,4162,3136,2624,2368,2240,2144,2128,2120,2116,2113,1600,1472,1120,1096,1090,1089,832,704,608,592,580,578,328,322,321,200,196,194,193,104,116,98,97,88,82,81,76,74,70,69,67,4681,1364]
cm82 = verify_family(13, w82, require_non_starred=False)
kernel82 = [i + 1 for i in range(13) if (cm82 >> i) & 1]
sizes82 = {}
for m in w82:
    k = m.bit_count()
    sizes82[k] = sizes82.get(k, 0) + 1
print(f"t(13) witness: size={len(w82)}, all {len(w82)*(len(w82)-1)//2} pairs valid AP, kernel={kernel82}, size_dist={dict(sorted(sizes82.items()))}")

print("\n=== 4. Canonical root counts and Szabo bound B(N) ===")
def refl(m, N):
    r = 0
    for i in range(N):
        if (m >> i) & 1:
            r |= 1 << (N - 1 - i)
    return r

for N in range(1, 14):
    M_all = (1 << N) - 1
    M_ns = max(0, M_all - N)
    can_all = sum(1 for m in range(1, 1 << N) if m <= refl(m, N))
    can_ns = sum(1 for m in range(1, 1 << N) if m.bit_count() >= 2 and m <= refl(m, N))
    B_N = math.comb(N, 2) + (N - 1) // 4 + 1
    print(f"N={N:2d}: B(N)={B_N:2d}, C(N,2)+1={math.comb(N,2)+1:2d}, M_all={M_all:4d}, can_all={can_all:4d}, M_ns={M_ns:4d}, can_ns={can_ns:4d}")
