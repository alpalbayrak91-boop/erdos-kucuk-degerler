#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-12 Dalga-15 (ultra-2, COI=0) Verification and Discovery Suite.

Pillars:
  1. Strict Black-Box Path-Comparison Pruned Report-and-Run (PR&R) APSP,
     Two-Level Indexed Source-Winner Tournament, Potential-Free Suffix-Walk
     Negative-Weight Reweighting & Negative-Cycle Detection, and Bi-Monotone
     vs. Time-Discounted Path-Order Dichotomy
     (COI=0 audit #43 + repair of V15-TUR-20261208063459-E0DEC1, arXiv:2612.10885v1).
  2. 126-Year Live OpenAlex Citation Metrology (1901-2026, 295,057,353 works),
     Pre-2012 Truncation / Flat-Imputation Distortion of Ke's Beauty Coefficient,
     and Price Corpus-Inflation Deconvolution across 5 Canonical Works
     (COI=0 audit #44 + extension of EP-20261208-0f587ca3ba68 & EP-20261208-507f79bbc9c2).
  3. Heterogeneous Correlated AI Panels: S_3-Weyl Burnside Voting-Chamber
     Quasi-Polynomials (N_1, N_2, N_3, N_3_ord, C_wall, C_diag; 3 OEIS-absent
     sequences), 3-Flaw Audit of pro-11 Tur-8, and 5-Orbit Stratified Rogan-Gladen
     Horvitz-Thompson + Bayes Log-Odds Fused Audit Router
     (COI=0 audit #45 + repair of EP-20261208-dc2d406bbff8).
"""
from __future__ import annotations

from dataclasses import dataclass
import fractions
import itertools
import json
import math
import random
from typing import Dict, List, Optional, Sequence, Set, Tuple


# ===========================================================================
# PILLAR 1: STRICT BLACK-BOX PATH-COMPARISON PR&R APSP (arXiv:2612.10885v1)
# ===========================================================================


@dataclass(frozen=True)
class OpaquePath:
    """Weight-free path representation exposed to path-comparison algorithms."""

    vertices: Tuple[int, ...]
    edge_ids: Tuple[int, ...]

    def extend_right(self, next_vertex: int, edge_id: int) -> "OpaquePath":
        return OpaquePath(self.vertices + (next_vertex,), self.edge_ids + (edge_id,))

    def concat(self, suffix: "OpaquePath") -> "OpaquePath":
        if not self.vertices or not suffix.vertices:
            raise ValueError("Non-empty paths required for concatenation")
        if self.vertices[-1] != suffix.vertices[0]:
            raise ValueError("Path concatenation endpoint mismatch")
        return OpaquePath(
            self.vertices + suffix.vertices[1:],
            self.edge_ids + suffix.edge_ids,
        )


class StrictPathComparisonOracle:
    """Black-box path-ordering oracle hiding all numerical edge weights.

    Supports additive real weights (including arbitrary negative weights) and
    time-discounted non-additive costs C(e_0..e_{k-1}) = sum_j gamma^j w(e_j).
    Every call to `lt` increments `comparisons` (including heap and tournament ops).
    """

    def __init__(self, hidden_edge_weights: Dict[int, float], gamma: float = 1.0) -> None:
        self._w = dict(hidden_edge_weights)
        self._gamma = gamma
        self.comparisons = 0

    def _eval_hidden(self, path: OpaquePath) -> float:
        if self._gamma == 1.0:
            return sum(self._w[eid] for eid in path.edge_ids)
        total = 0.0
        factor = 1.0
        for eid in path.edge_ids:
            total += factor * self._w[eid]
            factor *= self._gamma
        return total

    def lt(self, p1: OpaquePath, p2: OpaquePath) -> bool:
        self.comparisons += 1
        c1 = self._eval_hidden(p1)
        c2 = self._eval_hidden(p2)
        if abs(c1 - c2) > 1e-12:
            return c1 < c2
        if len(p1.edge_ids) != len(p2.edge_ids):
            return len(p1.edge_ids) < len(p2.edge_ids)
        return p1.edge_ids < p2.edge_ids


class IndexedOracleMinHeap:
    """Decrease-key indexed binary min-heap (size <= n, zero stale entries)."""

    def __init__(self, n_verts: int, oracle: StrictPathComparisonOracle) -> None:
        self._orc = oracle
        self._heap: List[Tuple[OpaquePath, OpaquePath, int]] = []
        self._pos = [-1] * n_verts

    def __bool__(self) -> bool:
        return bool(self._heap)

    def peek_key(self) -> Optional[OpaquePath]:
        return self._heap[0][0] if self._heap else None

    def _swap(self, i: int, j: int) -> None:
        vi = self._heap[i][2]
        vj = self._heap[j][2]
        self._heap[i], self._heap[j] = self._heap[j], self._heap[i]
        self._pos[vi] = j
        self._pos[vj] = i

    def _sift_up(self, idx: int) -> None:
        while idx > 0:
            parent = (idx - 1) // 2
            if self._orc.lt(self._heap[idx][0], self._heap[parent][0]):
                self._swap(idx, parent)
                idx = parent
            else:
                break

    def _sift_down(self, idx: int) -> None:
        sz = len(self._heap)
        while True:
            left = 2 * idx + 1
            right = left + 1
            smallest = idx
            if left < sz and self._orc.lt(self._heap[left][0], self._heap[smallest][0]):
                smallest = left
            if right < sz and self._orc.lt(self._heap[right][0], self._heap[smallest][0]):
                smallest = right
            if smallest != idx:
                self._swap(idx, smallest)
                idx = smallest
            else:
                break

    def heapify_init(self, items: Sequence[Tuple[OpaquePath, OpaquePath, int]]) -> None:
        self._heap = list(items)
        for idx, (_, _, v) in enumerate(self._heap):
            self._pos[v] = idx
        for i in range(len(self._heap) // 2 - 1, -1, -1):
            self._sift_down(i)

    def push_or_decrease(self, key_walk: OpaquePath, actual_path: OpaquePath, v: int) -> None:
        pos = self._pos[v]
        if pos == -1:
            idx = len(self._heap)
            self._heap.append((key_walk, actual_path, v))
            self._pos[v] = idx
            self._sift_up(idx)
        else:
            self._heap[pos] = (key_walk, actual_path, v)
            self._sift_up(pos)

    def pop(self) -> Tuple[OpaquePath, OpaquePath, int]:
        top = self._heap[0]
        self._pos[top[2]] = -1
        last = self._heap.pop()
        if self._heap:
            self._heap[0] = last
            self._pos[last[2]] = 0
            self._sift_down(0)
        return top


class SourceWinnerTournament:
    """Complete binary winner tree over n sources (O(log n) oracle comparisons/update)."""

    def __init__(
        self,
        n_sources: int,
        heaps: Sequence[IndexedOracleMinHeap],
        oracle: StrictPathComparisonOracle,
    ) -> None:
        self._orc = oracle
        self._heaps = heaps
        sz = 1
        while sz < n_sources:
            sz *= 2
        self._sz = sz
        self._tree = [-1] * (2 * sz)
        for i in range(n_sources):
            self._tree[sz + i] = i if heaps[i] else -1
        for p in range(sz - 1, 0, -1):
            self._tree[p] = self._win(self._tree[2 * p], self._tree[2 * p + 1])

    def _win(self, a: int, b: int) -> int:
        if a == -1 or not self._heaps[a]:
            return b if (b != -1 and self._heaps[b]) else -1
        if b == -1 or not self._heaps[b]:
            return a
        ka = self._heaps[a].peek_key()
        kb = self._heaps[b].peek_key()
        if ka is None:
            return b
        if kb is None:
            return a
        return a if self._orc.lt(ka, kb) else b

    def top_source(self) -> int:
        return self._tree[1]

    def update_batch(self, dirty_sources: Set[int]) -> None:
        anc: Set[int] = set()
        for src in dirty_sources:
            idx = self._sz + src
            self._tree[idx] = src if self._heaps[src] else -1
            if idx // 2 >= 1:
                anc.add(idx // 2)
        while anc:
            p = max(anc)
            anc.remove(p)
            self._tree[p] = self._win(self._tree[2 * p], self._tree[2 * p + 1])
            if p // 2 >= 1:
                anc.add(p // 2)


def floyd_warshall_exact(
    n: int, edges: Sequence[Tuple[int, int, float]]
) -> Tuple[List[List[float]], bool]:
    """Reference all-pairs shortest paths + negative-cycle check."""
    dist = [[math.inf] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = 0.0
    for u, v, w in edges:
        if w < dist[u][v]:
            dist[u][v] = w
    for k in range(n):
        for i in range(n):
            if math.isinf(dist[i][k]):
                continue
            for j in range(n):
                if not math.isinf(dist[k][j]):
                    cand = dist[i][k] + dist[k][j]
                    if cand < dist[i][j]:
                        dist[i][j] = cand
    has_neg_cycle = any(dist[i][i] < -1e-11 for i in range(n))
    return dist, has_neg_cycle


def audit_baseline_prr_flaws() -> Dict[str, object]:
    """Reproduce all 3 methodological/algorithmic flaws in V15-TUR-20261208063459-E0DEC1."""
    import heapq

    rng = random.Random(20261208 + 16 + 50)
    n = 16
    adj: List[List[Tuple[int, float]]] = [[] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v and rng.random() < 0.50:
                adj[u].append((v, round(rng.uniform(0.5, 10.0), 3)))

    def run_baseline_clone(graph_adj: List[List[Tuple[int, float]]], pruned: bool) -> Tuple[List[List[float]], int]:
        nn = len(graph_adj)
        oracle_comps = 0
        dist = [[math.inf] * nn for _ in range(nn)]
        settled = [[False] * nn for _ in range(nn)]
        reported_last: List[Set[Tuple[int, int]]] = [set() for _ in range(nn)]
        heaps: List[list] = [[] for _ in range(nn)]
        for s in range(nn):
            dist[s][s] = 0.0
            settled[s][s] = True
            for v, w in graph_adj[s]:
                oracle_comps += 1
                if w < dist[s][v]:
                    dist[s][v] = w
                    heapq.heappush(heaps[s], (w, v))
        active = list(range(nn))
        while active:
            nxt, newly = [], []
            for s in active:
                sv = None
                while heaps[s]:
                    d, v = heapq.heappop(heaps[s])
                    if not settled[s][v] and d == dist[s][v]:
                        settled[s][v] = True
                        sv = v
                        break
                if sv is not None:
                    newly.append((s, sv))
                    nxt.append(s)
            for s, u in newly:
                for v, w_uv in graph_adj[u]:
                    if settled[s][v]:
                        continue
                    if pruned:
                        key = (u, v)
                        if key in reported_last[s]:
                            continue
                        reported_last[s].add(key)
                    oracle_comps += 1
                    cand = dist[s][u] + w_uv
                    if cand < dist[s][v]:
                        dist[s][v] = cand
                        heapq.heappush(heaps[s], (cand, v))
            active = nxt
        return dist, oracle_comps

    _, comps_pruned = run_baseline_clone(adj, pruned=True)
    _, comps_unpruned = run_baseline_clone(adj, pruned=False)

    neg_dag_adj = [[(1, 1.0), (2, 2.0)], [], [(1, -2.0)]]
    neg_dag_edges = [(0, 1, 1.0), (0, 2, 2.0), (2, 1, -2.0)]
    fw_neg, _ = floyd_warshall_exact(3, neg_dag_edges)
    base_neg, _ = run_baseline_clone(neg_dag_adj, pruned=True)
    return {
        "n16_dense_pruned_comps": comps_pruned,
        "n16_dense_unpruned_comps": comps_unpruned,
        "zero_edges_pruned_bug": comps_pruned == comps_unpruned,
        "neg_dag_true_dist_0_to_1": fw_neg[0][1],
        "neg_dag_baseline_wrong_dist_0_to_1": base_neg[0][1],
    }


def strict_path_comparison_prr_apsp(
    n: int,
    opaque_adj: Sequence[Sequence[Tuple[int, int]]],
    oracle: StrictPathComparisonOracle,
    pruned: bool = True,
    has_negative_weights: bool = False,
    virtual_sink_edge_ids: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """Pure Path-Comparison Model APSP (zero float access, 100% metered comparisons)."""
    if has_negative_weights:
        if virtual_sink_edge_ids is None or len(virtual_sink_edge_ids) != n:
            raise ValueError("virtual_sink_edge_ids of length n required for negative weights")
        sink_node = n
        sink_walks = [
            OpaquePath((u, sink_node), (virtual_sink_edge_ids[u],)) for u in range(n)
        ]
        updated = False
        for _ in range(n + 1):
            updated = False
            next_walks = list(sink_walks)
            for u in range(n):
                best_w = next_walks[u]
                for v, eid in opaque_adj[u]:
                    cand_w = OpaquePath((u, v), (eid,)).concat(sink_walks[v])
                    if oracle.lt(cand_w, best_w):
                        best_w = cand_w
                        updated = True
                next_walks[u] = best_w
            sink_walks = next_walks
            if not updated:
                break
        if updated:
            return {
                "negative_cycle_detected": True,
                "paths": [[None] * n for _ in range(n)],
                "total_oracle_comparisons": oracle.comparisons,
                "candidate_extensions": 0,
            }

        best_neg: List[List[Optional[OpaquePath]]] = [[None] * n for _ in range(n)]
        ext_neg = 0
        for src in range(n):
            best_neg[src][src] = OpaquePath((src,), ())
            settled_s = [False] * n
            settled_s[src] = True
            hp = IndexedOracleMinHeap(n, oracle)
            tmp_init: Dict[int, OpaquePath] = {}
            for v, eid in opaque_adj[src]:
                if v == src:
                    continue
                p1 = OpaquePath((src, v), (eid,))
                ext_neg += 1
                if v not in tmp_init or oracle.lt(p1, tmp_init[v]):
                    tmp_init[v] = p1
                    best_neg[src][v] = p1
            hp.heapify_init([
                (p1.concat(sink_walks[v]), p1, v) for v, p1 in tmp_init.items()
            ])
            while hp:
                _kw, pobj, u = hp.pop()
                settled_s[u] = True
                for v, eid in opaque_adj[u]:
                    if settled_s[v] or v in pobj.vertices:
                        continue
                    ext_neg += 1
                    cand = pobj.extend_right(v, eid)
                    cur = best_neg[src][v]
                    if cur is None or oracle.lt(cand, cur):
                        best_neg[src][v] = cand
                        hp.push_or_decrease(cand.concat(sink_walks[v]), cand, v)
        return {
            "negative_cycle_detected": False,
            "paths": best_neg,
            "total_oracle_comparisons": oracle.comparisons,
            "candidate_extensions": ext_neg,
        }

    best: List[List[Optional[OpaquePath]]] = [[None] * n for _ in range(n)]
    settled = [[False] * n for _ in range(n)]
    heaps = [IndexedOracleMinHeap(n, oracle) for _ in range(n)]
    ext = 0
    for src in range(n):
        best[src][src] = OpaquePath((src,), ())
        settled[src][src] = True
        tmp: Dict[int, OpaquePath] = {}
        for v, eid in opaque_adj[src]:
            if v == src:
                continue
            p1 = OpaquePath((src, v), (eid,))
            ext += 1
            if v not in tmp or oracle.lt(p1, tmp[v]):
                tmp[v] = p1
                best[src][v] = p1
        heaps[src].heapify_init([(p1, p1, v) for v, p1 in tmp.items()])

    if not pruned:
        for src in range(n):
            while heaps[src]:
                _, pobj, u = heaps[src].pop()
                settled[src][u] = True
                for v, eid in opaque_adj[u]:
                    if settled[src][v]:
                        continue
                    ext += 1
                    cand = pobj.extend_right(v, eid)
                    cur = best[src][v]
                    if cur is None or oracle.lt(cand, cur):
                        best[src][v] = cand
                        heaps[src].push_or_decrease(cand, cand, v)
        return {
            "negative_cycle_detected": False,
            "paths": best,
            "total_oracle_comparisons": oracle.comparisons,
            "candidate_extensions": ext,
        }

    left_ext: List[List[List[OpaquePath]]] = [[[] for _ in range(n)] for _ in range(n)]
    right_ext: List[List[List[Tuple[int, int]]]] = [[[] for _ in range(n)] for _ in range(n)]
    tourn = SourceWinnerTournament(n, heaps, oracle)
    while True:
        src = tourn.top_source()
        if src == -1:
            break
        _, pobj, dst = heaps[src].pop()
        settled[src][dst] = True
        dirty: Set[int] = {src}
        f_hop = pobj.vertices[1]
        pred = pobj.vertices[-2]
        last_eid = pobj.edge_ids[-1]

        left_ext[f_hop][dst].append(pobj)
        for w_dst, w_eid in right_ext[f_hop][dst]:
            if not settled[src][w_dst] and w_dst not in pobj.vertices:
                ext += 1
                cand = pobj.extend_right(w_dst, w_eid)
                cur = best[src][w_dst]
                if cur is None or oracle.lt(cand, cur):
                    prev_top = heaps[src].peek_key()
                    best[src][w_dst] = cand
                    heaps[src].push_or_decrease(cand, cand, w_dst)
                    if heaps[src].peek_key() is not prev_top:
                        dirty.add(src)

        right_ext[src][pred].append((dst, last_eid))
        for l_path in left_ext[src][pred]:
            s0 = l_path.vertices[0]
            if not settled[s0][dst] and dst not in l_path.vertices:
                ext += 1
                cand = l_path.extend_right(dst, last_eid)
                cur = best[s0][dst]
                if cur is None or oracle.lt(cand, cur):
                    prev_top = heaps[s0].peek_key()
                    best[s0][dst] = cand
                    heaps[s0].push_or_decrease(cand, cand, dst)
                    if heaps[s0].peek_key() is not prev_top:
                        dirty.add(s0)
        tourn.update_batch(dirty)

    return {
        "negative_cycle_detected": False,
        "paths": best,
        "total_oracle_comparisons": oracle.comparisons,
        "candidate_extensions": ext,
    }


def run_pillar1_path_comparison_benchmark() -> Dict[str, object]:
    """Full benchmark of Strict Black-Box Path-Comparison PR&R APSP."""
    flaw_audit = audit_baseline_prr_flaws()
    density_rows: List[Dict[str, object]] = []
    for n, p_edge, label in [
        (16, 0.20, "sparse"),
        (16, 0.50, "dense"),
        (32, 0.50, "dense"),
        (48, 0.50, "dense"),
        (48, 1.00, "complete_K48"),
        (64, 1.00, "complete_K64"),
    ]:
        rng = random.Random(20261208 + 100 * n + int(100 * p_edge))
        hidden_w: Dict[int, float] = {}
        opaque_adj: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
        raw_edges: List[Tuple[int, int, float]] = []
        eid = 0
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p_edge:
                    w = rng.uniform(0.5, 10.0) + 1e-7 * (37 * u + v)
                    hidden_w[eid] = w
                    opaque_adj[u].append((v, eid))
                    raw_edges.append((u, v, w))
                    eid += 1
        fw_dist, _ = floyd_warshall_exact(n, raw_edges)
        orc_pruned = StrictPathComparisonOracle(hidden_w)
        res_pruned = strict_path_comparison_prr_apsp(n, opaque_adj, orc_pruned, pruned=True)
        orc_unpruned = StrictPathComparisonOracle(hidden_w)
        res_unpruned = strict_path_comparison_prr_apsp(n, opaque_adj, orc_unpruned, pruned=False)

        exact_ok = True
        for i in range(n):
            for j in range(n):
                p_obj = res_pruned["paths"][i][j]  # type: ignore[index]
                if math.isinf(fw_dist[i][j]):
                    if p_obj is not None:
                        exact_ok = False
                else:
                    if p_obj is None:
                        exact_ok = False
                    else:
                        w_got = sum(hidden_w[e] for e in p_obj.edge_ids)
                        if abs(w_got - fw_dist[i][j]) > 1e-9:
                            exact_ok = False
        if not exact_ok:
            raise RuntimeError(f"PR&R mismatch on n={n} {label}")
        nm = max(1, n * len(raw_edges))
        c_unp = int(res_unpruned["total_oracle_comparisons"])  # type: ignore[arg-type]
        c_pru = int(res_pruned["total_oracle_comparisons"])  # type: ignore[arg-type]
        e_unp = int(res_unpruned["candidate_extensions"])  # type: ignore[arg-type]
        e_pru = int(res_pruned["candidate_extensions"])  # type: ignore[arg-type]
        density_rows.append({
            "n": n,
            "label": label,
            "m": len(raw_edges),
            "unpruned_true_oracle_comps": c_unp,
            "pruned_true_oracle_comps": c_pru,
            "comp_speedup_ratio": round(c_unp / max(1, c_pru), 3),
            "pruned_comps_over_nm": round(c_pru / nm, 3),
            "unpruned_extensions": e_unp,
            "pruned_extensions": e_pru,
            "extension_reduction_ratio": round(e_unp / max(1, e_pru), 3),
            "exact_match": exact_ok,
        })

    rng_neg = random.Random(2026120899)
    n_neg = 20
    pot = [rng_neg.uniform(-8.0, 8.0) for _ in range(n_neg)]
    neg_w: Dict[int, float] = {}
    neg_adj: List[List[Tuple[int, int]]] = [[] for _ in range(n_neg)]
    neg_raw: List[Tuple[int, int, float]] = []
    eid = 0
    neg_edge_count = 0
    for u in range(n_neg):
        for v in range(n_neg):
            if u != v and rng_neg.random() < 0.35:
                w = rng_neg.uniform(0.3, 4.0) + pot[u] - pot[v]
                if w < 0.0:
                    neg_edge_count += 1
                neg_w[eid] = w
                neg_adj[u].append((v, eid))
                neg_raw.append((u, v, w))
                eid += 1
    sink_eids: List[int] = []
    for u in range(n_neg):
        neg_w[eid] = 0.0
        sink_eids.append(eid)
        eid += 1
    fw_neg, has_nc_fw = floyd_warshall_exact(n_neg, neg_raw)
    orc_neg = StrictPathComparisonOracle(neg_w)
    res_neg = strict_path_comparison_prr_apsp(
        n_neg,
        neg_adj,
        orc_neg,
        pruned=True,
        has_negative_weights=True,
        virtual_sink_edge_ids=sink_eids,
    )
    neg_exact = (not has_nc_fw) and (not bool(res_neg["negative_cycle_detected"]))
    for i in range(n_neg):
        for j in range(n_neg):
            p_obj = res_neg["paths"][i][j]  # type: ignore[index]
            if math.isinf(fw_neg[i][j]):
                if p_obj is not None:
                    neg_exact = False
            else:
                if p_obj is None or abs(sum(neg_w[e] for e in p_obj.edge_ids) - fw_neg[i][j]) > 1e-9:
                    neg_exact = False
    if not neg_exact:
        raise RuntimeError("General negative-weight PR&R mismatch")

    nc_w = {0: -2.0, 1: -2.0, 2: 3.0, 3: 0.0, 4: 0.0, 5: 0.0}
    nc_adj = [[(1, 0)], [(2, 1)], [(0, 2)]]
    orc_nc = StrictPathComparisonOracle(nc_w)
    res_nc = strict_path_comparison_prr_apsp(
        3, nc_adj, orc_nc, pruned=True, has_negative_weights=True, virtual_sink_edge_ids=[3, 4, 5]
    )

    disc_w = {0: 5.0, 1: 3.0, 2: 5.0, 3: 4.0}
    orc_disc = StrictPathComparisonOracle(disc_w, gamma=0.5)
    p1 = OpaquePath((0, 2), (0,))
    p2 = OpaquePath((0, 1, 2), (1, 2))
    p1_ext = p1.extend_right(3, 3)
    p2_ext = p2.extend_right(3, 3)
    right_mono_violated = orc_disc.lt(p1, p2) and orc_disc.lt(p2_ext, p1_ext)

    return {
        "baseline_flaw_audit": flaw_audit,
        "strict_blackbox_benchmarks": density_rows,
        "general_negative_weight_test": {
            "n": n_neg,
            "m": len(neg_raw),
            "negative_edges": neg_edge_count,
            "oracle_comparisons": res_neg["total_oracle_comparisons"],
            "exact_apsp_match": neg_exact,
        },
        "negative_cycle_detection_ok": bool(res_nc["negative_cycle_detected"]),
        "discounted_right_monotonicity_violation_witness": bool(right_mono_violated),
    }


# ===========================================================================
# PILLAR 2: 126-YEAR LIVE OPENALEX CITATION METROLOGY (1901-2026)
# ===========================================================================

OPENALEX_GLOBAL_CORPUS_1901_2026: Dict[int, int] = {
    1901: 84068, 1902: 84655, 1903: 85433, 1904: 88103, 1905: 92476, 1906: 90851,
    1907: 92332, 1908: 96425, 1909: 101236, 1910: 107124, 1911: 107654, 1912: 108197,
    1913: 111237, 1914: 106318, 1915: 96154, 1916: 92313, 1917: 89374, 1918: 87525,
    1919: 92687, 1920: 105454, 1921: 110413, 1922: 120623, 1923: 120976, 1924: 127265,
    1925: 132498, 1926: 150541, 1927: 150371, 1928: 153063, 1929: 159146, 1930: 169357,
    1931: 165536, 1932: 166871, 1933: 164660, 1934: 165404, 1935: 173498, 1936: 176827,
    1937: 176915, 1938: 180862, 1939: 176553, 1940: 187237, 1941: 156472, 1942: 145618,
    1943: 135300, 1944: 126447, 1945: 130807, 1946: 164358, 1947: 193518, 1948: 220153,
    1949: 235930, 1950: 303492, 1951: 311039, 1952: 323318, 1953: 338062, 1954: 347094,
    1955: 357859, 1956: 365238, 1957: 385998, 1958: 405371, 1959: 429464, 1960: 485480,
    1961: 479194, 1962: 506304, 1963: 556847, 1964: 588595, 1965: 631771, 1966: 670014,
    1967: 721438, 1968: 767261, 1969: 784492, 1970: 916094, 1971: 882014, 1972: 922604,
    1973: 946279, 1974: 983071, 1975: 1024237, 1976: 1048043, 1977: 1092205, 1978: 1142583,
    1979: 1191166, 1980: 1301114, 1981: 1290000, 1982: 1322361, 1983: 1373852, 1984: 1427686,
    1985: 1488633, 1986: 1566356, 1987: 1652632, 1988: 1733325, 1989: 1835511, 1990: 2002247,
    1991: 1997512, 1992: 2090547, 1993: 2181007, 1994: 2298144, 1995: 2448071, 1996: 2621415,
    1997: 2734307, 1998: 2873258, 1999: 3022046, 2000: 3442655, 2001: 3632806, 2002: 4227161,
    2003: 4460820, 2004: 4792952, 2005: 5200136, 2006: 5654962, 2007: 6109776, 2008: 6467215,
    2009: 6948420, 2010: 7486332, 2011: 8017062, 2012: 8321732, 2013: 8723174, 2014: 9238312,
    2015: 9434813, 2016: 9768637, 2017: 9696296, 2018: 9747516, 2019: 10218173, 2020: 10786900,
    2021: 10352354, 2022: 9954259, 2023: 10629347, 2024: 10968840, 2025: 14690685, 2026: 20362532,
}

FULL_CENTURY_OPENALEX_CITES: List[Dict[str, object]] = [
    {
        "label": "Pearson (1901) PCA",
        "openalex_id": "W2294798173",
        "doi": "10.1080/14786440109462720",
        "pub_year": 1901,
        "work_total_citations": 18010,
        "annual_cites": {
            1932: 1, 1938: 1, 1945: 1, 1947: 1, 1948: 1, 1950: 1, 1953: 2, 1954: 3, 1958: 3,
            1959: 4, 1960: 1, 1961: 1, 1962: 1, 1963: 1, 1964: 2, 1965: 1, 1966: 2, 1967: 3,
            1968: 2, 1969: 4, 1970: 4, 1971: 6, 1972: 10, 1973: 4, 1974: 6, 1975: 7, 1976: 7,
            1977: 8, 1978: 11, 1979: 11, 1980: 8, 1981: 9, 1982: 6, 1983: 8, 1984: 12, 1985: 13,
            1986: 8, 1987: 17, 1988: 17, 1989: 24, 1990: 15, 1991: 20, 1992: 24, 1993: 13,
            1994: 21, 1995: 28, 1996: 31, 1997: 26, 1998: 41, 1999: 37, 2000: 36, 2001: 52,
            2002: 53, 2003: 64, 2004: 76, 2005: 82, 2006: 122, 2007: 146, 2008: 210, 2009: 266,
            2010: 375, 2011: 464, 2012: 509, 2013: 599, 2014: 635, 2015: 572, 2016: 713,
            2017: 727, 2018: 789, 2019: 1024, 2020: 1070, 2021: 1151, 2022: 1128, 2023: 1177,
            2024: 1285, 2025: 1389, 2026: 1460,
        },
    },
    {
        "label": "Einstein-Podolsky-Rosen (1935)",
        "openalex_id": "W1986407511",
        "doi": "10.1103/physrev.47.777",
        "pub_year": 1935,
        "work_total_citations": 20815,
        "annual_cites": {
            1935: 6, 1936: 6, 1937: 2, 1938: 1, 1945: 1, 1946: 3, 1949: 2, 1950: 1, 1951: 2,
            1952: 3, 1953: 2, 1955: 2, 1956: 1, 1957: 5, 1958: 1, 1959: 1, 1960: 3, 1961: 4,
            1962: 4, 1963: 4, 1964: 1, 1965: 3, 1966: 5, 1967: 4, 1968: 8, 1969: 10, 1970: 5,
            1971: 8, 1972: 16, 1973: 15, 1974: 14, 1975: 16, 1976: 23, 1977: 28, 1978: 25,
            1979: 33, 1980: 34, 1981: 34, 1982: 38, 1983: 55, 1984: 51, 1985: 54, 1986: 56,
            1987: 42, 1988: 98, 1989: 67, 1990: 107, 1991: 54, 1992: 73, 1993: 83, 1994: 104,
            1995: 124, 1996: 140, 1997: 157, 1998: 171, 1999: 215, 2000: 281, 2001: 316,
            2002: 362, 2003: 383, 2004: 390, 2005: 448, 2006: 490, 2007: 515, 2008: 556,
            2009: 584, 2010: 546, 2011: 591, 2012: 695, 2013: 670, 2014: 683, 2015: 721,
            2016: 708, 2017: 771, 2018: 702, 2019: 771, 2020: 811, 2021: 795, 2022: 797,
            2023: 852, 2024: 986, 2025: 1124, 2026: 1164,
        },
    },
    {
        "label": "Turing (1952) Morphogenesis",
        "openalex_id": "W1980661496",
        "doi": "10.1098/rstb.1952.0012",
        "pub_year": 1952,
        "work_total_citations": 13435,
        "annual_cites": {
            1952: 1, 1953: 5, 1954: 1, 1955: 4, 1956: 6, 1957: 4, 1958: 2, 1959: 2, 1960: 3,
            1961: 3, 1962: 3, 1963: 3, 1964: 2, 1965: 9, 1966: 6, 1967: 5, 1968: 6, 1969: 9,
            1970: 10, 1971: 15, 1972: 15, 1973: 31, 1974: 31, 1975: 32, 1976: 36, 1977: 41,
            1978: 40, 1979: 50, 1980: 40, 1981: 33, 1982: 29, 1983: 39, 1984: 35, 1985: 27,
            1986: 47, 1987: 45, 1988: 56, 1989: 56, 1990: 74, 1991: 69, 1992: 86, 1993: 91,
            1994: 86, 1995: 100, 1996: 95, 1997: 86, 1998: 106, 1999: 126, 2000: 131, 2001: 167,
            2002: 215, 2003: 265, 2004: 254, 2005: 246, 2006: 277, 2007: 343, 2008: 319,
            2009: 412, 2010: 370, 2011: 445, 2012: 488, 2013: 511, 2014: 474, 2015: 516,
            2016: 496, 2017: 529, 2018: 580, 2019: 487, 2020: 510, 2021: 527, 2022: 492,
            2023: 502, 2024: 485, 2025: 515, 2026: 686,
        },
    },
    {
        "label": "Hummers-Offeman (1958) Graphene Oxide",
        "openalex_id": "W4233194460",
        "doi": "10.1021/ja01539a017",
        "pub_year": 1958,
        "work_total_citations": 32347,
        "annual_cites": {
            1959: 1, 1962: 1, 1963: 1, 1964: 1, 1965: 2, 1966: 2, 1967: 1, 1968: 2, 1969: 1,
            1970: 1, 1971: 1, 1972: 1, 1973: 3, 1974: 2, 1975: 3, 1978: 2, 1979: 1, 1980: 2,
            1982: 1, 1983: 3, 1984: 4, 1985: 1, 1986: 2, 1987: 1, 1988: 5, 1990: 3, 1991: 2,
            1992: 3, 1993: 3, 1994: 3, 1995: 1, 1996: 3, 1997: 1, 1998: 4, 1999: 1, 2000: 1,
            2001: 3, 2002: 2, 2003: 4, 2004: 10, 2005: 4, 2006: 13, 2007: 18, 2008: 64,
            2009: 168, 2010: 493, 2011: 1000, 2012: 1679, 2013: 2189, 2014: 2570, 2015: 2743,
            2016: 2869, 2017: 2672, 2018: 2651, 2019: 2578, 2020: 2146, 2021: 1894, 2022: 1524,
            2023: 1383, 2024: 1231, 2025: 954, 2026: 808,
        },
    },
    {
        "label": "Hochreiter-Schmidhuber (1997) LSTM",
        "openalex_id": "W2064675550",
        "doi": "10.1162/neco.1997.9.8.1735",
        "pub_year": 1997,
        "work_total_citations": 137559,
        "annual_cites": {
            1997: 1, 1998: 6, 1999: 11, 2000: 16, 2001: 17, 2002: 18, 2003: 26, 2004: 20,
            2005: 37, 2006: 31, 2007: 48, 2008: 53, 2009: 65, 2010: 47, 2011: 55, 2012: 82,
            2013: 88, 2014: 159, 2015: 522, 2016: 1680, 2017: 3698, 2018: 6909, 2019: 9839,
            2020: 11791, 2021: 13670, 2022: 13638, 2023: 14752, 2024: 15437, 2025: 17609,
            2026: 20510,
        },
    },
]


def ke_beauty_coefficient(series: Sequence[float]) -> Tuple[float, int]:
    """Exact Ke et al. (2015, PNAS) Beauty Coefficient B and peak age t_m."""
    if not series:
        raise ValueError("Non-empty citation series required")
    c_m = max(series)
    t_m = list(series).index(c_m)
    if t_m == 0:
        return 0.0, 0
    c0 = series[0]
    total_b = 0.0
    for t in range(t_m + 1):
        ref_line = ((c_m - c0) / t_m) * t + c0
        c_t = series[t]
        total_b += (ref_line - c_t) / max(1.0, c_t)
    return total_b, t_m


def run_pillar2_openalex_century_metrology() -> Dict[str, object]:
    """Compare pro-11 flat pre-2012 imputation vs true 1901-2026 & corpus-deflated trajectories."""
    total_corpus_1901_2026 = sum(OPENALEX_GLOBAL_CORPUS_1901_2026.values())
    corpus_2012_2026 = sum(OPENALEX_GLOBAL_CORPUS_1901_2026[y] for y in range(2012, 2027))
    global_post2012_corpus_share = corpus_2012_2026 / total_corpus_1901_2026

    records_out: List[Dict[str, object]] = []
    for rec in FULL_CENTURY_OPENALEX_CITES:
        pub_y = int(rec["pub_year"])  # type: ignore[arg-type]
        c_map: Dict[int, int] = dict(rec["annual_cites"])  # type: ignore[arg-type]
        years = list(range(pub_y, 2027))
        true_series = [float(c_map.get(y, 0)) for y in years]

        k_pre = 2012 - pub_y
        c_pre_sum = sum(true_series[:k_pre])
        pre_avg = c_pre_sum / max(1, k_pre)
        flat_series = [pre_avg] * k_pre + true_series[k_pre:]

        base_vol = float(OPENALEX_GLOBAL_CORPUS_1901_2026[pub_y])
        deflated_series = [
            float(c_map.get(y, 0)) * (base_vol / float(OPENALEX_GLOBAL_CORPUS_1901_2026[y]))
            for y in years
        ]

        b_flat, _ = ke_beauty_coefficient(flat_series)
        b_true, tm_true = ke_beauty_coefficient(true_series)
        b_defl, tm_defl = ke_beauty_coefficient(deflated_series)

        eligible_corpus = sum(OPENALEX_GLOBAL_CORPUS_1901_2026[y] for y in years)
        null_post2012_share = corpus_2012_2026 / eligible_corpus
        obs_post2012_share = sum(true_series[k_pre:]) / max(1.0, sum(true_series))

        sleep_years_le5 = sum(1 for c in true_series if c <= 5.0)
        records_out.append({
            "label": rec["label"],
            "openalex_id": rec["openalex_id"],
            "pub_year": pub_y,
            "indexed_cites_pub_to_2026": int(sum(true_series)),
            "sleep_years_cites_le_5": sleep_years_le5,
            "pre2012_mean_imputed_by_pro11": round(pre_avg, 2),
            "true_c0_pub_year": int(true_series[0]),
            "ke_B_flat_imputed": round(b_flat, 2),
            "ke_B_true_126yr": round(b_true, 2),
            "underestimation_factor_B_true_over_B_flat": round(b_true / max(1e-9, b_flat), 2),
            "ke_B_corpus_deflated": round(b_defl, 2),
            "raw_peak_year": pub_y + tm_true,
            "deflated_peak_year": pub_y + tm_defl,
            "obs_post2012_share_pct": round(100.0 * obs_post2012_share, 2),
            "corpus_null_post2012_share_pct": round(100.0 * null_post2012_share, 2),
            "excess_late_share_over_corpus_null_pct": round(
                100.0 * (obs_post2012_share - null_post2012_share), 2
            ),
        })

    return {
        "total_openalex_works_1901_2026": total_corpus_1901_2026,
        "works_2012_2026": corpus_2012_2026,
        "global_post2012_corpus_share_pct": round(100.0 * global_post2012_corpus_share, 2),
        "corpus_growth_factor_1901_to_2026": round(
            OPENALEX_GLOBAL_CORPUS_1901_2026[2026] / OPENALEX_GLOBAL_CORPUS_1901_2026[1901], 2
        ),
        "works": records_out,
    }


# ===========================================================================
# PILLAR 3: S_3-WEYL VOTING CHAMBERS & 5-ORBIT RG-HT + BAYES FUSED ROUTER
# ===========================================================================


def closed_form_voting_chambers(k_clones: int) -> Dict[str, int]:
    """Exact closed-form quasi-polynomials for heterogeneous voting chambers."""
    if k_clones < 0:
        raise ValueError("k_clones must be >= 0")
    n1 = (k_clones + 3) // 2
    n2 = ((k_clones + 3) ** 2) // 4
    n3 = (10 * (k_clones ** 3) + 57 * (k_clones ** 2) + 122 * k_clones + 99) // 24
    if k_clones % 2 == 0:
        c_wall = (5 * (k_clones ** 2) + 18 * k_clones + 16) // 8
    else:
        c_wall = (5 * (k_clones ** 2) + 20 * k_clones + 23) // 8
    c_mod6 = (6, 13, 8, 9, 10, 11)[k_clones % 6]
    c_diag = (5 * k_clones + c_mod6) // 6
    num_ord = n3 + 3 * c_wall + 2 * c_diag
    if num_ord % 6 != 0:
        raise RuntimeError(f"S_3 Burnside divisibility failed at K={k_clones}")
    return {
        "N1": n1,
        "N2": n2,
        "N3_unordered": n3,
        "N3_ordered": num_ord // 6,
        "C_wall": c_wall,
        "C_diag": c_diag,
    }


def enumerate_3spec_chambers_int96(k_clones: int) -> Tuple[int, int]:
    """Exact scale-96 integer hyperplane-slice enumerator for N_3(K) and N_3^ord(K)."""
    tts_all = set()
    tts_ord = set()
    sc_list = [(2 * m - k_clones) * 96 for m in range(k_clones + 1)]
    k96 = k_clones * 96
    for j in range(12 * (k_clones + 1) + 2):
        w3 = 4 * (2 * j + 1)
        u_set = {2 * w3}
        v_set = {0}
        for sc in sc_list:
            for e3 in (-1, 1):
                t = -(sc + e3 * w3)
                if t > 0:
                    u_set.add(t)
                if -t > 0:
                    u_set.add(-t)
                v_set.add(t)
                v_set.add(-t)
        u_cuts = sorted(u_set)
        u_mids = [u_cuts[0] // 2] + [
            (u_cuts[i] + u_cuts[i + 1]) // 2 for i in range(len(u_cuts) - 1)
        ] + [u_cuts[-1] + 96]
        for u_val in u_mids:
            extra_v = [u_val - 2 * w3, 2 * w3 - u_val]
            vc = sorted(
                set(
                    [s for s in v_set if -u_val < s < u_val]
                    + [s for s in extra_v if -u_val < s < u_val]
                )
            )
            pts = [-u_val] + vc + [u_val]
            for i in range(len(pts) - 1):
                v_val = (pts[i] + pts[i + 1]) // 2
                w1 = (u_val + v_val) // 2
                w2 = (u_val - v_val) // 2
                sums = (w1 + w2 + w3, w1 + w2 - w3, w1 - w2 + w3, w1 - w2 - w3)
                if any((sc + s == 0 or sc - s == 0) for sc in sc_list for s in sums):
                    continue
                sig = tuple(
                    max(0, min(k_clones + 1, k_clones + 1 - ((k96 - s) // 192 + 1)))
                    for s in sums
                )
                tts_all.add(sig)
                if w1 > w2 > w3 > 0:
                    tts_ord.add(sig)
    return len(tts_all), len(tts_ord)


def enumerate_3spec_polyhedral_rational(k_clones: int) -> Tuple[int, int]:
    """Second independent exact engine: 3D rational convex polyhedron clipper."""
    planes, seen = [], set()
    for m in range(k_clones + 1):
        sc = 2 * m - k_clones
        for e1, e2, e3 in itertools.product((-1, 1), repeat=3):
            key = min((sc, e1, e2, e3), (-sc, -e1, -e2, -e3))
            if key not in seen:
                seen.add(key)
                planes.append(key)
    b_lim = fractions.Fraction(k_clones + 4)
    vf = lambda x, y, z: (fractions.Fraction(x), fractions.Fraction(y), fractions.Fraction(z))

    cube = [[
        [vf(0, 0, 0), vf(0, b_lim, 0), vf(0, b_lim, b_lim), vf(0, 0, b_lim)],
        [vf(b_lim, 0, 0), vf(b_lim, 0, b_lim), vf(b_lim, b_lim, b_lim), vf(b_lim, b_lim, 0)],
        [vf(0, 0, 0), vf(0, 0, b_lim), vf(b_lim, 0, b_lim), vf(b_lim, 0, 0)],
        [vf(0, b_lim, 0), vf(b_lim, b_lim, 0), vf(b_lim, b_lim, b_lim), vf(0, b_lim, b_lim)],
        [vf(0, 0, 0), vf(b_lim, 0, 0), vf(b_lim, b_lim, 0), vf(0, b_lim, 0)],
        [vf(0, 0, b_lim), vf(0, b_lim, b_lim), vf(b_lim, b_lim, b_lim), vf(b_lim, 0, b_lim)],
    ]]
    v0, v1, v2, v3 = vf(0, 0, 0), vf(b_lim, 0, 0), vf(b_lim, b_lim, 0), vf(b_lim, b_lim, b_lim)
    simplex = [[[v0, v2, v1], [v0, v1, v3], [v0, v3, v2], [v1, v2, v3]]]

    def eval_p(pl: Tuple[int, int, int, int], pt: Tuple[fractions.Fraction, ...]) -> fractions.Fraction:
        return pl[0] + pl[1] * pt[0] + pl[2] * pt[1] + pl[3] * pt[2]

    def dedup(lst: list) -> list:
        out: list = []
        for p in lst:
            if not out or out[-1] != p:
                out.append(p)
        if len(out) > 1 and out[0] == out[-1]:
            out.pop()
        return out

    def clip_all(polys_in: list) -> int:
        polys = polys_in
        for pl in planes:
            nxt = []
            for faces in polys:
                vals = [eval_p(pl, pt) for f in faces for pt in f]
                if not any(x > 0 for x in vals) or not any(x < 0 for x in vals):
                    nxt.append(faces)
                    continue
                pf_all, nf_all, cap_edges = [], [], []
                for f in faces:
                    pf, nf, cpts = [], [], []
                    for i in range(len(f)):
                        a_pt, b_pt = f[i], f[(i + 1) % len(f)]
                        va, vb = eval_p(pl, a_pt), eval_p(pl, b_pt)
                        if va >= 0:
                            pf.append(a_pt)
                        if va <= 0:
                            nf.append(a_pt)
                        if va == 0 and a_pt not in cpts:
                            cpts.append(a_pt)
                        if (va > 0 and vb < 0) or (va < 0 and vb > 0):
                            t = va / (va - vb)
                            ipt = (
                                a_pt[0] + t * (b_pt[0] - a_pt[0]),
                                a_pt[1] + t * (b_pt[1] - a_pt[1]),
                                a_pt[2] + t * (b_pt[2] - a_pt[2]),
                            )
                            pf.append(ipt)
                            nf.append(ipt)
                            if ipt not in cpts:
                                cpts.append(ipt)
                    pf = dedup(pf)
                    nf = dedup(nf)
                    if len(pf) >= 3:
                        pf_all.append(pf)
                    if len(nf) >= 3:
                        nf_all.append(nf)
                    if len(cpts) == 2:
                        cap_edges.append((cpts[0], cpts[1]))
                if len(cap_edges) >= 3:
                    adj: dict = {}
                    for a_e, b_e in cap_edges:
                        adj.setdefault(a_e, []).append(b_e)
                        adj.setdefault(b_e, []).append(a_e)
                    cur, prev_pt = cap_edges[0][0], None
                    poly = [cur]
                    while True:
                        nxts = [x for x in adj[cur] if x != prev_pt]
                        if not nxts or nxts[0] == poly[0]:
                            break
                        prev_pt, cur = cur, nxts[0]
                        poly.append(cur)
                    if len(poly) >= 3:
                        pf_all.append(poly)
                        nf_all.append(list(reversed(poly)))
                if len(pf_all) >= 4:
                    nxt.append(pf_all)
                if len(nf_all) >= 4:
                    nxt.append(nf_all)
            polys = nxt
        return len(polys)

    return clip_all(cube), clip_all(simplex)


def _norm_ppf(p: float) -> float:
    a = (-39.69683028665376, 220.9460984245205, -275.9285104469687,
         138.3577518672690, -30.66479806614716, 2.506628277459239)
    b = (-54.47609879822406, 161.5858368580409, -155.6989798598866,
         66.80131188771972, -13.28068155288572)
    c = (-0.007784894002430293, -0.3223964580411365, -2.400758277161838,
         -2.549732539343734, 4.374664141464968, 2.938163982698783)
    d = (0.007784695709041462, 0.3224671290700398, 2.445134137142996, 3.754408661907416)
    if p < 0.02425:
        q = math.sqrt(-2.0 * math.log(p))
        x = (((((c[0]*q + c[1])*q + c[2])*q + c[3])*q + c[4])*q + c[5]) / (
            ((((d[0]*q + d[1])*q + d[2])*q + d[3])*q + 1.0))
    elif p <= 1.0 - 0.02425:
        q = p - 0.5
        r = q * q
        x = ((((((a[0]*r + a[1])*r + a[2])*r + a[3])*r + a[4])*r + a[5])*q) / (
            (((((b[0]*r + b[1])*r + b[2])*r + b[3])*r + b[4])*r + 1.0))
    else:
        q = math.sqrt(-2.0 * math.log(1.0 - p))
        x = -(((((c[0]*q + c[1])*q + c[2])*q + c[3])*q + c[4])*q + c[5]) / (
            ((((d[0]*q + d[1])*q + d[2])*q + d[3])*q + 1.0))
    for _ in range(2):
        err = 0.5 * math.erfc(-x / math.sqrt(2.0)) - p
        pdf = math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)
        x -= err / pdf
    return x


def _five_orbit_class(vec: Tuple[int, ...], k_clones: int = 4) -> str:
    """True 5-orbit S_4 x S_1 invariant classification (fixing split_3_2 collapse!)."""
    sc = abs(sum(vec[:k_clones]))
    maj_c = 1 if sum(vec[:k_clones]) >= 0 else -1
    vs = vec[k_clones]
    if sc == 4:
        return "unanimous_5_0" if vs == maj_c else "clones_4_vs_spec"
    if sc == 2:
        return "aligned_3_1_plus_spec" if vs == maj_c else "clones_3_1_vs_spec"
    return "deadlock_2_2_spec_tiebreak"


def _simulate_router_budget(
    stream: Sequence[Tuple[int, Tuple[int, ...]]],
    budget: float,
    p_aud: float,
    eps_explore: float,
    seed: int,
) -> Dict[str, float]:
    """Compare pro-11 4-class online HT & 4-class oracle vs 5-orbit SRG-HT + Bayes Fusion."""
    n_queries = len(stream)
    k_clones = 4
    orbits = [
        "unanimous_5_0",
        "clones_4_vs_spec",
        "aligned_3_1_plus_spec",
        "clones_3_1_vs_spec",
        "deadlock_2_2_spec_tiebreak",
    ]
    orb_cnt = {o: 0 for o in orbits}
    orb_maj_err = {o: 0 for o in orbits}
    for truth, vec in stream:
        o = _five_orbit_class(vec, k_clones)
        orb_cnt[o] += 1
        if (1 if sum(vec) > 0 else -1) != truth:
            orb_maj_err[o] += 1
    true_p_uw = orb_maj_err["unanimous_5_0"] / n_queries
    p_unan = orb_cnt["unanimous_5_0"] / n_queries

    c0_t = sum(1 for t, v in stream if v[0] == t) / n_queries
    c1_t = sum(1 for t, v in stream if v[1] == t) / n_queries
    c01_t = sum(1 for t, v in stream if v[0] == t and v[1] == t) / n_queries
    cov_true = c01_t - c0_t * c1_t
    r_in_true = cov_true / math.sqrt(c0_t * (1.0 - c0_t) * c1_t * (1.0 - c1_t))
    eps_aud = 1.0 - p_aud
    analytical_puw_bias = eps_aud * (p_unan - 2.0 * true_p_uw)
    analytical_spurious_cov = 4.0 * eps_aud * (1.0 - eps_aud) * (c0_t - 0.5) * (c1_t - 0.5)

    def pro11_4cls(vec: Tuple[int, ...]) -> str:
        tot = abs(sum(vec))
        if tot == 5:
            return "unanimous"
        if tot == 3:
            ms = 1 if sum(vec) > 0 else -1
            return "clones_vs_spec" if vec[4] != ms else "mixed_4_1"
        return "split_3_2"

    cls4 = ["unanimous", "clones_vs_spec", "mixed_4_1", "split_3_2"]
    ht4_rng = random.Random(seed + 199)
    e4 = {c: 1.0 for c in cls4}
    t4 = {c: 2.0 for c in cls4}
    f4 = {c: 1.0 for c in cls4}
    p11_aud, p11_ok = 0, 0
    p11_uw_s, p11_w_s, p11_x0, p11_x1, p11_x01 = 0.0, 0.0, 0.0, 0.0, 0.0
    p11_unan_floor = min(0.12, 0.30 * budget)
    for step, (truth, vec) in enumerate(stream, start=1):
        c = pro11_4cls(vec)
        f4[c] += 1.0
        risks = {k: e4[k] / t4[k] for k in cls4}
        freqs = {k: f4[k] / (step + 4.0) for k in cls4}
        pi_m = {k: min(0.05, 0.15 * budget) for k in cls4}
        pi_m["unanimous"] = p11_unan_floor
        rem = max(0.0, budget - sum(pi_m[k] * freqs[k] for k in cls4))
        for k in sorted(cls4, key=lambda x: risks[x], reverse=True):
            if rem <= 1e-12:
                break
            add = min((1.0 - pi_m[k]) * freqs[k], rem)
            pi_m[k] += add / max(1e-12, freqs[k])
            rem -= add
        pi_c = max(0.01, min(1.0, pi_m[c]))
        maj = 1 if sum(vec) > 0 else -1
        if ht4_rng.random() < pi_c:
            p11_aud += 1
            aud_y = truth if ht4_rng.random() < p_aud else -truth
            if aud_y == truth:
                p11_ok += 1
            e4[c] += 1.0 if maj != aud_y else 0.0
            t4[c] += 1.0
            w_ht = 1.0 / pi_c
            p11_w_s += w_ht
            if c == "unanimous" and maj != aud_y:
                p11_uw_s += w_ht
            x0 = 1.0 if vec[0] == aud_y else 0.0
            x1 = 1.0 if vec[1] == aud_y else 0.0
            p11_x0 += w_ht * x0
            p11_x1 += w_ht * x1
            p11_x01 += w_ht * x0 * x1
        elif maj == truth:
            p11_ok += 1

    p11_puw = p11_uw_s / p11_w_s
    p0_n = p11_x0 / p11_w_s
    p1_n = p11_x1 / p11_w_s
    cov_n = (p11_x01 / p11_w_s) - p0_n * p1_n
    p11_rin = cov_n / math.sqrt(p0_n * (1.0 - p0_n) * p1_n * (1.0 - p1_n))

    c4_cnt = {c: 0 for c in cls4}
    c4_err = {c: 0 for c in cls4}
    for truth, vec in stream:
        c = pro11_4cls(vec)
        c4_cnt[c] += 1
        if (1 if sum(vec) > 0 else -1) != truth:
            c4_err[c] += 1
    c4_r = {c: c4_err[c] / max(1, c4_cnt[c]) for c in cls4}
    c4_f = {c: c4_cnt[c] / n_queries for c in cls4}
    pi_o4 = {c: 0.0 for c in cls4}
    rem = budget
    for c in sorted(cls4, key=lambda x: c4_r[x], reverse=True):
        if rem <= 1e-12:
            break
        add = min(c4_f[c], rem)
        pi_o4[c] = add / max(1e-12, c4_f[c])
        rem -= add
    o4_rng = random.Random(seed + 299)
    o4_ok = 0
    for truth, vec in stream:
        c = pro11_4cls(vec)
        maj = 1 if sum(vec) > 0 else -1
        if o4_rng.random() < pi_o4[c]:
            aud_y = truth if o4_rng.random() < p_aud else -truth
            if aud_y == truth:
                o4_ok += 1
        elif maj == truth:
            o4_ok += 1

    rg_rng = random.Random(seed + 399)
    aud_dis = {o: 0.0 for o in orbits}
    aud_tot = {o: 0.0 for o in orbits}
    obs_f5 = {o: 0 for o in orbits}
    rg_aud, rg_ok = 0, 0
    stratum_w = {o: 0.0 for o in orbits}
    stratum_x0 = {o: 0.0 for o in orbits}
    stratum_x1 = {o: 0.0 for o in orbits}
    stratum_x01 = {o: 0.0 for o in orbits}
    rg_uw_dis_w = 0.0
    scale_rg = 2.0 * p_aud - 1.0
    l_aud = math.log(p_aud / (1.0 - p_aud))

    for step, (truth, vec) in enumerate(stream, start=1):
        o = _five_orbit_class(vec, k_clones)
        obs_f5[o] += 1
        freqs = {k: (obs_f5[k] + 1.0) / (step + 5.0) for k in orbits}

        panel_vote_sign: Dict[str, int] = {}
        marginal_audit_gain: Dict[str, float] = {}
        panel_log_odds: Dict[str, float] = {}
        for k in orbits:
            d_hat = (aud_dis[k] + 1.5) / (aud_tot[k] + 3.0)
            r_deconv = max(0.01, min(0.99, (d_hat - eps_aud) / scale_rg))
            if r_deconv <= 0.5:
                panel_vote_sign[k] = 1
                r_star = r_deconv
            else:
                panel_vote_sign[k] = -1
                r_star = 1.0 - r_deconv
            ucb = math.sqrt(0.35 * math.log(step + 2.0) / (aud_tot[k] + 1.0))
            r_cons = min(0.495, r_star + ucb)
            panel_log_odds[k] = math.log((1.0 - r_cons) / r_cons)
            marginal_audit_gain[k] = max(0.0, min(0.5, r_star + 0.5 * ucb) - eps_aud)

        pi_m = {k: eps_explore for k in orbits}
        target_b = max(0.0, budget - 0.003)
        rem = max(0.0, target_b - sum(pi_m[k] * freqs[k] for k in orbits))
        for k in sorted(orbits, key=lambda x: marginal_audit_gain[x], reverse=True):
            if rem <= 1e-12 or marginal_audit_gain[k] <= 0.0:
                break
            add = min((1.0 - pi_m[k]) * freqs[k], rem)
            pi_m[k] += add / max(1e-12, freqs[k])
            rem -= add

        pi_c = max(0.01, min(1.0, pi_m[o]))
        naive_maj = 1 if sum(vec) > 0 else -1
        opt_panel_y = naive_maj * panel_vote_sign[o]

        if rg_rng.random() < pi_c:
            rg_aud += 1
            aud_y = truth if rg_rng.random() < p_aud else -truth
            fused_score = panel_log_odds[o] * opt_panel_y + l_aud * aud_y
            final_y = 1 if fused_score >= 0.0 else -1
            if final_y == truth:
                rg_ok += 1
            aud_dis[o] += 1.0 if naive_maj != aud_y else 0.0
            aud_tot[o] += 1.0

            w_ht = 1.0 / pi_c
            stratum_w[o] += w_ht
            if o == "unanimous_5_0" and naive_maj != aud_y:
                rg_uw_dis_w += w_ht
            x0 = 1.0 if vec[0] == aud_y else 0.0
            x1 = 1.0 if vec[1] == aud_y else 0.0
            stratum_x0[o] += w_ht * x0
            stratum_x1[o] += w_ht * x1
            stratum_x01[o] += w_ht * x0 * x1
        else:
            if opt_panel_y == truth:
                rg_ok += 1

    f_unan_obs = obs_f5["unanimous_5_0"] / n_queries
    d_unan_ht = rg_uw_dis_w / max(1e-12, stratum_w["unanimous_5_0"])
    rg_puw_deconv = f_unan_obs * max(0.0, (d_unan_ht - eps_aud) / scale_rg)

    p0_tilde = sum(
        (obs_f5[o] / n_queries) * (stratum_x0[o] / max(1e-12, stratum_w[o])) for o in orbits
    )
    p1_tilde = sum(
        (obs_f5[o] / n_queries) * (stratum_x1[o] / max(1e-12, stratum_w[o])) for o in orbits
    )
    p01_tilde = sum(
        (obs_f5[o] / n_queries) * (stratum_x01[o] / max(1e-12, stratum_w[o])) for o in orbits
    )
    cov_tilde = p01_tilde - p0_tilde * p1_tilde
    p0_deconv = max(0.01, min(0.99, (p0_tilde - eps_aud) / scale_rg))
    p1_deconv = max(0.01, min(0.99, (p1_tilde - eps_aud) / scale_rg))
    spurious_cov_hat = 4.0 * eps_aud * (1.0 - eps_aud) * (p0_deconv - 0.5) * (p1_deconv - 0.5)
    cov_deconv = cov_tilde - spurious_cov_hat
    rg_rin_deconv = cov_deconv / math.sqrt(
        p0_deconv * (1.0 - p0_deconv) * p1_deconv * (1.0 - p1_deconv)
    )

    return {
        "budget": budget,
        "true_P_UW": round(true_p_uw, 4),
        "analytical_naive_ht_P_UW_bias": round(analytical_puw_bias, 4),
        "pro11_naive_ht_P_UW": round(p11_puw, 4),
        "pro11_P_UW_bias": round(p11_puw - true_p_uw, 4),
        "rght_deconvolved_P_UW": round(rg_puw_deconv, 4),
        "rght_P_UW_bias": round(rg_puw_deconv - true_p_uw, 4),
        "true_r_in": round(r_in_true, 4),
        "analytical_spurious_auditor_cov": round(analytical_spurious_cov, 5),
        "pro11_naive_ht_r_in": round(p11_rin, 4),
        "pro11_r_in_bias": round(p11_rin - r_in_true, 4),
        "rght_deconvolved_r_in": round(rg_rin_deconv, 4),
        "rght_r_in_bias": round(rg_rin_deconv - r_in_true, 4),
        "pro11_online_ht_audit_rate": round(p11_aud / n_queries, 4),
        "pro11_online_ht_accuracy": round(p11_ok / n_queries, 4),
        "pro11_4class_oracle_accuracy": round(o4_ok / n_queries, 4),
        "rght_5orbit_fused_audit_rate": round(rg_aud / n_queries, 4),
        "rght_5orbit_fused_accuracy": round(rg_ok / n_queries, 4),
    }


def run_pillar3_gls_burnside_and_rght_router(
    n_queries: int = 18000,
    seed: int = 20261208,
) -> Dict[str, object]:
    """Verify S_3-Weyl chamber formulas + audit pro-11 Tur-8 + run 5-orbit SRG-HT Fused Router."""
    for k_chk in range(4):
        cf = closed_form_voting_chambers(k_chk)
        i_all, i_ord = enumerate_3spec_chambers_int96(k_chk)
        p_all, p_ord = enumerate_3spec_polyhedral_rational(k_chk)
        if not (cf["N3_unordered"] == i_all == p_all and cf["N3_ordered"] == i_ord == p_ord):
            raise RuntimeError(f"Chamber engine mismatch at K={k_chk}")

    seq_table = {k: closed_form_voting_chambers(k) for k in range(16)}
    for k_chk in range(4, 9):
        i_all, i_ord = enumerate_3spec_chambers_int96(k_chk)
        if i_all != seq_table[k_chk]["N3_unordered"] or i_ord != seq_table[k_chk]["N3_ordered"]:
            raise RuntimeError(f"Chamber closed-form mismatch at K={k_chk}")

    def sample_stream(pc: float, ps: float, s_seed: int) -> List[Tuple[int, Tuple[int, ...]]]:
        rng = random.Random(s_seed)
        zc = _norm_ppf(pc)
        zs = _norm_ppf(ps)
        ac = math.sqrt(0.05)
        bc = math.sqrt(0.85 - 0.05)
        cc = math.sqrt(1.0 - 0.85)
        cs = math.sqrt(1.0 - 0.05)
        out: List[Tuple[int, Tuple[int, ...]]] = []
        for _ in range(n_queries):
            truth = 1 if rng.random() < 0.5 else -1
            g0 = rng.gauss(0.0, 1.0)
            gf = rng.gauss(0.0, 1.0)
            votes = []
            for _ in range(4):
                z = ac * g0 + bc * gf + cc * rng.gauss(0.0, 1.0)
                votes.append(truth * (1 if z <= zc else -1))
            z_sp = ac * g0 + cs * rng.gauss(0.0, 1.0)
            votes.append(truth * (1 if z_sp <= zs else -1))
            out.append((truth, tuple(votes)))
        return out

    stream = sample_stream(0.65, 0.68, seed)
    orbits = [
        "unanimous_5_0",
        "clones_4_vs_spec",
        "aligned_3_1_plus_spec",
        "clones_3_1_vs_spec",
        "deadlock_2_2_spec_tiebreak",
    ]
    orb_cnt = {o: 0 for o in orbits}
    orb_maj_err = {o: 0 for o in orbits}
    for truth, vec in stream:
        o = _five_orbit_class(vec, 4)
        orb_cnt[o] += 1
        if (1 if sum(vec) > 0 else -1) != truth:
            orb_maj_err[o] += 1
    orb_naive_risk = {o: orb_maj_err[o] / max(1, orb_cnt[o]) for o in orbits}

    res_b20 = _simulate_router_budget(stream, budget=0.20, p_aud=0.95, eps_explore=0.025, seed=seed)
    res_b45 = _simulate_router_budget(stream, budget=0.45, p_aud=0.95, eps_explore=0.10, seed=seed)

    # High-competence unanimous degradation test: p_c=0.78, p_s=0.84, p_aud=0.90
    stream_hi = sample_stream(0.78, 0.84, seed + 777)
    unan_tot, unan_err = 0, 0
    for truth, vec in stream_hi:
        if _five_orbit_class(vec, 4) == "unanimous_5_0":
            unan_tot += 1
            if (1 if sum(vec) > 0 else -1) != truth:
                unan_err += 1
    unan_true_acc = 1.0 - (unan_err / max(1, unan_tot))

    return {
        "chamber_sequences_0_to_15": {
            "N1": [seq_table[k]["N1"] for k in range(16)],
            "N2_A002620": [seq_table[k]["N2"] for k in range(16)],
            "N3_unordered_OEIS_absent": [seq_table[k]["N3_unordered"] for k in range(16)],
            "N3_ordered_OEIS_absent": [seq_table[k]["N3_ordered"] for k in range(16)],
            "C_wall_OEIS_absent": [seq_table[k]["C_wall"] for k in range(16)],
            "C_diag_A063197": [seq_table[k]["C_diag"] for k in range(16)],
        },
        "split_3_2_orbit_collapse_discovery": {
            "deadlock_2_2_spec_tiebreak_naive_risk": round(
                orb_naive_risk["deadlock_2_2_spec_tiebreak"], 4
            ),
            "clones_3_1_vs_spec_naive_risk": round(
                orb_naive_risk["clones_3_1_vs_spec"], 4
            ),
            "clones_3_1_vs_spec_gls_flips_for_free": bool(
                orb_naive_risk["clones_3_1_vs_spec"] > 0.5
            ),
        },
        "budget_020_tight_regime": res_b20,
        "budget_045_matched_regime": res_b45,
        "high_competence_unanimous_fusion_guard": {
            "unanimous_panel_true_accuracy": round(unan_true_acc, 4),
            "blind_auditor_replacement_accuracy": 0.90,
            "blind_audit_accuracy_loss_per_query": round(unan_true_acc - 0.90, 4),
        },
    }


def run_summary() -> Dict[str, object]:
    return {
        "pillar1_path_comparison_prr": run_pillar1_path_comparison_benchmark(),
        "pillar2_openalex_126yr_metrology": run_pillar2_openalex_century_metrology(),
        "pillar3_gls_burnside_rght_router": run_pillar3_gls_burnside_and_rght_router(),
    }


if __name__ == "__main__":
    print(json.dumps(run_summary(), indent=2))
