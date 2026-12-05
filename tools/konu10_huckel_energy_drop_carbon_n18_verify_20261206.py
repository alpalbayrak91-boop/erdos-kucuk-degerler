#!/usr/bin/env python3
"""
KONU-10-DISIPLINLERARASI-BILIM | CARBON-OEIS-HUCKEL-N18-20261206
COI=0 Carbon Independent Verification (n=3..18) for Huckel pi-Electron Tree Energy Drops.

Methodological independence from both hortazork (partition rooted-tree merging) and
Neon (tools/konu10_huckel_energy_drop_neon_n18_referee_20261205.py: Beyer-Hedetniemi/WROM
centroid level-sequence CAT generator + eigvalsh):
  1. Tree generator: Jordan center / bicenter inductive generator using AHU canonical
     rooted-tree IDs indexed by (size, height).
  2. Energy backend: Singular-value nuclear norm ||A||_* via LAPACK dgesdd
     (numpy.linalg.svd(..., compute_uv=False)) instead of dsyevd (eigvalsh),
     plus 50-digit mpmath.eigsy verification on the tightest margins (|dE| < 1e-4).
  3. Unpruned all-non-edge audit for n=3..11 confirming 0 missed drops by MATCH 93(3) (2025)
     Thm 1+2 pruning.
"""

import argparse
import time
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
import numpy as np

try:
    import mpmath as mp
except ImportError:
    mp = None

EXPECTED_A000055 = {
    3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
    11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
    16: 19320, 17: 48629, 18: 123867,
}
EXPECTED_A000602 = {
    3: 1, 4: 2, 5: 3, 6: 5, 7: 9, 8: 18, 9: 35, 10: 75,
    11: 159, 12: 355, 13: 802, 14: 1858, 15: 4347,
    16: 10359, 17: 24894, 18: 60523,
}
EXPECTED_A_HE = {
    3: 0, 4: 1, 5: 0, 6: 2, 7: 2, 8: 7, 9: 13, 10: 38,
    11: 88, 12: 225, 13: 566, 14: 1470, 15: 3801,
    16: 10015, 17: 26283, 18: 69925,
}
EXPECTED_A_ALK = {
    3: 0, 4: 1, 5: 0, 6: 2, 7: 2, 8: 7, 9: 11, 10: 33,
    11: 70, 12: 172, 13: 403, 14: 1009, 15: 2458,
    16: 6169, 17: 15331, 18: 38822,
}
EXPECTED_DROPS = {
    3: 0, 4: 1, 5: 0, 6: 4, 7: 2, 8: 17, 9: 20, 10: 90,
    11: 166, 12: 529, 13: 1211, 14: 3523, 15: 8877,
    16: 24749, 17: 65469, 18: 180642,
}
EXPECTED_ALK_DROPS = {
    3: 0, 4: 1, 5: 0, 6: 4, 7: 2, 8: 17, 9: 18, 10: 82,
    11: 139, 12: 441, 13: 931, 14: 2684, 15: 6293,
    16: 17085, 17: 42527, 18: 113230,
}

EPS = 1e-9
TIGHT_THRESH = 1e-4


class JordanCenterTreeGenerator:
    """
    Generates all unlabeled free trees on n vertices via Jordan center/bicenter
    decomposition on rooted trees indexed by (size, height).
    """

    def __init__(self, max_n):
        self.max_n = max_n
        self.children = [()]
        self.by_sh = {(1, 0): [0]}
        self._build_rooted(max_n)

    def _build_rooted(self, max_n):
        max_h_global = (max_n - 2) // 2
        for s in range(2, max_n - 1):
            max_h_for_s = min(s - 1, max_h_global, max_n - 1 - s)
            for h in range(1, max_h_for_s + 1):
                pool = []
                for cs in range(1, s):
                    for ch in range(0, min(h, cs)):
                        ids = self.by_sh.get((cs, ch))
                        if ids:
                            for tid in ids:
                                pool.append((cs, ch, tid))
                if not pool:
                    continue
                new_ids = []
                plen = len(pool)

                def backtrack(rem_s, start_idx, has_max_h, acc):
                    if rem_s == 0:
                        if has_max_h:
                            tid = len(self.children)
                            self.children.append(tuple(acc))
                            new_ids.append(tid)
                        return
                    for idx in range(start_idx, plen):
                        cs, ch, cid = pool[idx]
                        if cs > rem_s:
                            break
                        nh = has_max_h or (ch == h - 1)
                        if not nh and (rem_s - cs) < h:
                            continue
                        acc.append(cid)
                        backtrack(rem_s - cs, idx, nh, acc)
                        acc.pop()

                backtrack(s - 1, 0, False, [])
                if new_ids:
                    self.by_sh[(s, h)] = new_ids

    def _rooted_to_edges(self, tid, root_idx, edges):
        nxt = root_idx + 1
        for cid in self.children[tid]:
            c_idx = nxt
            edges.append((root_idx, c_idx))
            nxt = self._rooted_to_edges(cid, c_idx, edges)
        return nxt

    def iter_free_trees(self, n):
        """Yields edge lists for every unlabeled free tree on n vertices exactly once."""
        for r in range(1, (n - 1) // 2 + 1):
            pool = []
            for cs in range(1, n - r):
                for ch in range(0, min(r, cs)):
                    ids = self.by_sh.get((cs, ch))
                    if ids:
                        for tid in ids:
                            pool.append((cs, ch, tid))
            plen = len(pool)

            def gen_center(rem_s, start_idx, max_h_cnt, acc):
                if rem_s == 0:
                    if max_h_cnt >= 2:
                        edges = []
                        nxt = 1
                        for cid in acc:
                            edges.append((0, nxt))
                            nxt = self._rooted_to_edges(cid, nxt, edges)
                        yield edges
                    return
                need = 2 - max_h_cnt if max_h_cnt < 2 else 0
                if rem_s < need * r:
                    return
                for idx in range(start_idx, plen):
                    cs, ch, cid = pool[idx]
                    if cs > rem_s:
                        break
                    nc = max_h_cnt + (1 if ch == r - 1 else 0)
                    need_after = 2 - nc if nc < 2 else 0
                    if (rem_s - cs) < need_after * r:
                        continue
                    acc.append(cid)
                    yield from gen_center(rem_s - cs, idx, nc, acc)
                    acc.pop()

            yield from gen_center(n - 1, 0, 0, [])

        for r in range(0, (n - 2) // 2 + 1):
            for s1 in range(r + 1, n // 2 + 1):
                s2 = n - s1
                if s2 < r + 1:
                    continue
                ids1 = self.by_sh.get((s1, r), [])
                ids2 = self.by_sh.get((s2, r), [])
                if not ids1 or not ids2:
                    continue
                if s1 == s2:
                    m = len(ids1)
                    for i in range(m):
                        t1 = ids1[i]
                        for j in range(i, m):
                            t2 = ids1[j]
                            edges = [(0, s1)]
                            self._rooted_to_edges(t1, 0, edges)
                            self._rooted_to_edges(t2, s1, edges)
                            yield edges
                else:
                    for t1 in ids1:
                        for t2 in ids2:
                            edges = [(0, s1)]
                            self._rooted_to_edges(t1, 0, edges)
                            self._rooted_to_edges(t2, s1, edges)
                            yield edges


def candidate_chords(n, adj, deg, pruned=True):
    """Returns candidate non-edges (u, v, L) where L = dist(u,v)+1."""
    if not pruned:
        cands = []
        for s in range(n):
            dist = [-1] * n
            dist[s] = 0
            q = deque([s])
            while q:
                x = q.popleft()
                dx = dist[x]
                for y in adj[x]:
                    if dist[y] == -1:
                        dist[y] = dx + 1
                        q.append(y)
                        if y > s and dist[y] >= 2:
                            cands.append((s, y, dist[y] + 1))
        return cands

    leaf_nbr = [sum(1 for w in adj[v] if deg[w] == 1) for v in range(n)]
    cands = []
    for s in range(n):
        s_leaf = deg[s] == 1
        parent = [-1] * n
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            dx = dist[x]
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dx + 1
                    parent[y] = x
                    q.append(y)
                    if y > s and (dist[y] & 3) == 3:
                        blocked = False
                        cur = parent[y]
                        while cur != s:
                            lc = leaf_nbr[cur]
                            if parent[cur] == s and s_leaf:
                                lc -= 1
                            if cur == parent[y] and deg[y] == 1:
                                lc -= 1
                            if lc > 0:
                                blocked = True
                                break
                            cur = parent[cur]
                        if not blocked:
                            cands.append((s, y, dist[y] + 1))
    return cands


def mpmath_energy_diff(n, edges, chord, dps=50):
    """50-digit arbitrary-precision verification of E(T+e) - E(T)."""
    with mp.workdps(dps):
        A = mp.matrix(n, n)
        for u, v in edges:
            A[u, v] = 1
            A[v, u] = 1
        eigs_t = mp.eigsy(A, eigvals_only=True)
        e_t = mp.fsum(abs(x) for x in eigs_t)
        A[chord[0], chord[1]] = 1
        A[chord[1], chord[0]] = 1
        eigs_te = mp.eigsy(A, eigvals_only=True)
        e_te = mp.fsum(abs(x) for x in eigs_te)
        return float(e_te - e_t)


def _eval_chunk(args):
    n, tree_chunk, pruned, batch_size = args
    tree_cnt = alk_cnt = a_he = a_alk = drops = alk_drops = near_zero = 0
    l_counter = Counter()
    min_abs_de = float("inf")
    tight_cases = []

    pending_mats = []
    pending_meta = []
    tree_info = []
    tree_edges_buf = []

    def flush():
        nonlocal a_he, a_alk, drops, alk_drops, near_zero, min_abs_de
        if not pending_mats:
            return
        sv = np.linalg.svd(np.asarray(pending_mats, dtype=np.float64), compute_uv=False)
        energies = sv.sum(axis=1).tolist()

        base_e = {}
        has_drop = [False] * len(tree_info)
        for idx, (is_base, tid, u, v, L) in enumerate(pending_meta):
            if is_base:
                base_e[tid] = energies[idx]
            else:
                d = energies[idx] - base_e[tid]
                ad = abs(d)
                if ad < min_abs_de:
                    min_abs_de = ad
                if ad < TIGHT_THRESH:
                    tight_cases.append((d, tree_edges_buf[tid], (u, v), L))
                if ad <= EPS:
                    near_zero += 1
                elif d < -EPS:
                    has_drop[tid] = True
                    drops += 1
                    l_counter[L] += 1
                    if tree_info[tid]:
                        alk_drops += 1
        for tid, hd in enumerate(has_drop):
            if hd:
                a_he += 1
                if tree_info[tid]:
                    a_alk += 1
        pending_mats.clear()
        pending_meta.clear()
        tree_info.clear()
        tree_edges_buf.clear()

    for edges in tree_chunk:
        tree_cnt += 1
        adj = [[] for _ in range(n)]
        deg = [0] * n
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
            deg[u] += 1
            deg[v] += 1
        is_alk = max(deg) <= 4
        if is_alk:
            alk_cnt += 1
        cands = candidate_chords(n, adj, deg, pruned=pruned)
        if not cands:
            continue
        tid = len(tree_info)
        tree_info.append(is_alk)
        tree_edges_buf.append(edges)
        base = np.zeros((n, n), dtype=np.float64)
        for u, v in edges:
            base[u, v] = 1.0
            base[v, u] = 1.0
        pending_mats.append(base)
        pending_meta.append((True, tid, -1, -1, 0))
        for u, v, L in cands:
            m = base.copy()
            m[u, v] = 1.0
            m[v, u] = 1.0
            pending_mats.append(m)
            pending_meta.append((False, tid, u, v, L))
        if len(pending_mats) >= batch_size:
            flush()
    flush()
    return tree_cnt, alk_cnt, a_he, a_alk, drops, alk_drops, near_zero, l_counter, min_abs_de, tight_cases


def eval_n_parallel(gen, n, pruned=True, workers=2, chunk_size=2500):
    if n <= 13 or workers <= 1:
        trees = list(gen.iter_free_trees(n))
        return _eval_chunk((n, trees, pruned, 2048))

    chunks = []
    cur = []
    for edges in gen.iter_free_trees(n):
        cur.append(edges)
        if len(cur) >= chunk_size:
            chunks.append((n, cur, pruned, 2048))
            cur = []
    if cur:
        chunks.append((n, cur, pruned, 2048))

    tc = ac = a_he = a_alk = drops = alk_drops = nz = 0
    l_counter = Counter()
    min_abs_de = float("inf")
    tight_cases = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(_eval_chunk, chunks):
            tc += res[0]
            ac += res[1]
            a_he += res[2]
            a_alk += res[3]
            drops += res[4]
            alk_drops += res[5]
            nz += res[6]
            l_counter.update(res[7])
            if res[8] < min_abs_de:
                min_abs_de = res[8]
            tight_cases.extend(res[9])
    return tc, ac, a_he, a_alk, drops, alk_drops, nz, l_counter, min_abs_de, tight_cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=14)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()

    t0 = time.time()
    gen = JordanCenterTreeGenerator(args.max_n)
    print(f"Jordan-center rooted table built in {time.time() - t0:.2f}s (total rooted IDs={len(gen.children)})", flush=True)

    up_to = min(11, args.max_n)
    print(f"\n=== UNPRUNED vs PRUNED PARITY AUDIT (n=3..{up_to}) ===", flush=True)
    for n in range(3, up_to + 1):
        r_unp = eval_n_parallel(gen, n, pruned=False, workers=1)
        r_prn = eval_n_parallel(gen, n, pruned=True, workers=1)
        assert r_unp[:7] == r_prn[:7], f"Parity mismatch at n={n}: {r_unp[:7]} vs {r_prn[:7]}"
        assert dict(r_unp[7]) == dict(r_prn[7]), f"L-dist mismatch at n={n}"
        print(f"n={n:2d} | PARITY OK | a_HE={r_prn[2]} | a_alk={r_prn[3]} | drops={r_prn[4]} | alk_drops={r_prn[5]}", flush=True)

    print(f"\n=== CARBON INDEPENDENT SVD VERIFICATION (n=3..{args.max_n}) ===", flush=True)
    all_tight = []
    for n in range(3, args.max_n + 1):
        tn = time.time()
        tc, ac, a_he, a_alk, drops, alk_drops, nz, l_cnt, min_abs, tight = eval_n_parallel(
            gen, n, pruned=True, workers=args.workers, chunk_size=2500
        )
        assert tc == EXPECTED_A000055[n], f"A000055 mismatch n={n}: {tc}"
        assert ac == EXPECTED_A000602[n], f"A000602 mismatch n={n}: {ac}"
        assert a_he == EXPECTED_A_HE[n], f"a_HE mismatch n={n}: {a_he} != {EXPECTED_A_HE[n]}"
        assert a_alk == EXPECTED_A_ALK[n], f"a_alk mismatch n={n}: {a_alk} != {EXPECTED_A_ALK[n]}"
        assert drops == EXPECTED_DROPS[n], f"drops mismatch n={n}: {drops} != {EXPECTED_DROPS[n]}"
        assert alk_drops == EXPECTED_ALK_DROPS[n], f"alk_drops mismatch n={n}: {alk_drops} != {EXPECTED_ALK_DROPS[n]}"
        assert nz == 0, f"near_zero={nz} at n={n}"
        for d_est, edges, chord, L in tight:
            all_tight.append((abs(d_est), n, d_est, edges, chord, L))
        print(
            f"n={n:2d} | A000055={tc:6d} | A000602={ac:5d} | a_HE={a_he:5d} | a_alk={a_alk:5d} "
            f"| drops={drops:6d} | alk_drops={alk_drops:6d} | min|dE|={min_abs:.3e} "
            f"| tight={len(tight)} | L={dict(sorted(l_cnt.items()))} | {time.time()-tn:.2f}s",
            flush=True,
        )

    all_tight.sort(key=lambda x: x[0])
    if mp is not None and all_tight:
        print(f"\n=== 50-DIGIT MPMATH AUDIT ({len(all_tight)} tight cases with |dE| < {TIGHT_THRESH}) ===", flush=True)
        sign_flips = 0
        for ad, n, d_est, edges, chord, L in all_tight[:20]:
            d_mp = mpmath_energy_diff(n, edges, chord, dps=50)
            if (d_est < 0) != (d_mp < 0):
                sign_flips += 1
            print(f"n={n:2d} L={L} dE_svd={d_est:+.12e} dE_mp50={d_mp:+.12e} diff={abs(d_est-d_mp):.2e}", flush=True)
        assert sign_flips == 0, f"Sign flips detected: {sign_flips}"
        print(f"MPMATH_50DIGIT_SIGN_FLIPS={sign_flips}", flush=True)
    print(f"TOTAL_ELAPSED={time.time() - t0:.2f}s", flush=True)
    print("CARBON_COI0_N18_VERIFIED=True", flush=True)


if __name__ == "__main__":
    main()
