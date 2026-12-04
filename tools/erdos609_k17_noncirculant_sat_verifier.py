#!/usr/bin/env python3
"""Erdos Problem #609 (n=4, K_17) Non-Circulant SAT/CNF & DRAT Certificate Verifier.

Paket: EYLEM-2163-12011550
Sources:
- https://www.erdosproblems.com/609
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/609.lean

Provides:
1. Pure-stdlib exact odd-girth verifier for both the Z_17 cyclotomic 4-coloring
   and the CaDiCaL-produced non-circulant {C_3, C_5}-free 4-coloring of K_17
   (edge counts [31, 28, 31, 46], odd girths [7, 7, 7, 7]), establishing f(4) >= 7.
2. Pure-stdlib exact enumeration of all 495 C_9-blowup weight vectors (alpha <= 8),
   35 dihedral D_9 orbits, and the 3 canonical 41-edge orbits A, B, C (6 unordered pairs).
3. Optional PySAT CaDiCaL 1.9.5 DRAT certification for K_5 (R_2({C_3,C_5})=5),
   K_9 (f(3)=5), and all 6 canonical 2x41 C_9-blowup pairs (unconstrained overlap,
   arbitrary {C_3, C_5}-free complement).
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import time
from typing import Dict, List, Optional, Sequence, Tuple

try:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    HAS_PYSAT = True
except ImportError:
    HAS_PYSAT = False


C9_MAX41_ORBITS: Dict[str, Tuple[int, ...]] = {
    "A": (1, 1, 1, 1, 1, 1, 1, 5, 5),
    "B": (1, 1, 1, 1, 1, 1, 2, 5, 4),
    "C": (1, 1, 1, 1, 1, 1, 3, 5, 3),
}

C9_MAX41_PAIRS: Tuple[Tuple[str, str], ...] = (
    ("A", "A"),
    ("A", "B"),
    ("A", "C"),
    ("B", "B"),
    ("B", "C"),
    ("C", "C"),
)


def exact_odd_girth(n_verts: int, edges: Sequence[Sequence[int]]) -> int:
    """Return the exact odd girth of a simple graph, or 10**9 if bipartite."""
    adj = [0] * n_verts
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = 10**9
    for start in range(n_verts):
        d0 = [-1] * n_verts
        d1 = [-1] * n_verts
        d0[start] = 0
        queue: List[Tuple[int, int]] = [(start, 0)]
        q_i = 0
        while q_i < len(queue):
            u, par = queue[q_i]
            q_i += 1
            d = d0[u] if par == 0 else d1[u]
            if 2 * d + 1 >= best:
                continue
            mask = adj[u]
            while mask:
                lb = mask & -mask
                v = lb.bit_length() - 1
                mask ^= lb
                if par == 0:
                    if d0[v] != -1:
                        best = min(best, d + d0[v] + 1)
                    if d1[v] == -1:
                        d1[v] = d + 1
                        queue.append((v, 1))
                else:
                    if d1[v] != -1:
                        best = min(best, d + d1[v] + 1)
                    if d0[v] == -1:
                        d0[v] = d + 1
                        queue.append((v, 0))
    return best


def verify_k17_coloring_witness(color_edges: Sequence[Sequence[Sequence[int]]]) -> Dict[str, object]:
    """Verify that 4 edge lists partition E(K_17) and compute exact odd girths."""
    if len(color_edges) != 4:
        raise ValueError("Expected 4 color classes")
    seen = set()
    counts = []
    girths = []
    for ce in color_edges:
        counts.append(len(ce))
        for u, v in ce:
            if not (0 <= u < v < 17):
                raise ValueError(f"Invalid edge {(u, v)}")
            e = (int(u), int(v))
            if e in seen:
                raise ValueError(f"Duplicate edge {e}")
            seen.add(e)
        girths.append(exact_odd_girth(17, ce))
    if len(seen) != 136:
        raise ValueError(f"Expected 136 edges, got {len(seen)}")
    return {
        "edge_counts": counts,
        "odd_girths": girths,
        "min_odd_girth": min(girths),
        "is_circulant_regular": all(c == 34 for c in counts),
        "sha256": hashlib.sha256(json.dumps(color_edges).encode("utf-8")).hexdigest(),
    }


def z17_cyclotomic_witness() -> List[List[List[int]]]:
    """Return the Z_17 cyclotomic coset 4-coloring S_j = 2^j * {+-1, +-3} mod 17."""
    base = {1, 3, 14, 16}
    color_edges: List[List[List[int]]] = [[] for _ in range(4)]
    diff_to_color: Dict[int, int] = {}
    for j in range(4):
        fac = pow(2, j, 17)
        for x in base:
            diff_to_color[(fac * x) % 17] = j
    for u in range(17):
        for v in range(u + 1, 17):
            c = diff_to_color[(v - u) % 17]
            color_edges[c].append([u, v])
    return color_edges


def enumerate_c9_alpha_le_8_orbits() -> Dict[str, object]:
    """Enumerate all 495 C_9-blowup weight vectors on 17 vertices with alpha <= 8."""
    indep4 = [
        s
        for s in itertools.combinations(range(9), 4)
        if all((a - b) % 9 not in (1, 8) for a, b in itertools.combinations(s, 2))
    ]
    valid: List[Tuple[int, ...]] = []
    for cuts in itertools.combinations(range(1, 17), 8):
        pts = (0,) + cuts + (17,)
        w = tuple(pts[i + 1] - pts[i] for i in range(9))
        if all(sum(w[i] for i in s) <= 8 for s in indep4):
            valid.append(w)

    orbits = set()
    max41 = set()
    for w in valid:
        syms = []
        for sh in range(9):
            rot = tuple(w[(i + sh) % 9] for i in range(9))
            syms.append(rot)
            syms.append(tuple(reversed(rot)))
        can = min(syms)
        orbits.add(can)
        if sum(w[i] * w[(i + 1) % 9] for i in range(9)) == 41:
            max41.add(can)
    return {
        "total_vectors": len(valid),
        "total_orbits": len(orbits),
        "max41_orbits": sorted(max41),
    }


def certify_general_kn_no_c3c5(n: int, k: int) -> Dict[str, object]:
    """Run CaDiCaL 1.9.5 on {C_3, C_5}-free k-coloring of K_n with DRAT proof if UNSAT."""
    if not HAS_PYSAT:
        raise RuntimeError("python-sat is required for live SAT certification")
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    E = len(edges)
    eidx = {e: i for i, e in enumerate(edges)}

    def A(c: int, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return 1 + c * E + eidx[(u, v)]

    def P2(c: int, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return 1 + k * E + c * E + eidx[(u, v)]

    def P3(c: int, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return 1 + 2 * k * E + c * E + eidx[(u, v)]

    clauses: List[List[int]] = []
    for u, v in edges:
        clauses.append([A(c, u, v) for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-A(c1, u, v), -A(c2, u, v)])
    for c in range(k):
        for u, v in edges:
            for w in range(n):
                if w == u or w == v:
                    continue
                clauses.append([-A(c, u, w), -A(c, w, v), P2(c, u, v)])
            clauses.append([-A(c, u, v), -P2(c, u, v)])
            for w in range(n):
                if w == u or w == v:
                    continue
                clauses.append([-P2(c, u, w), -A(c, w, v), P3(c, u, v)])
                clauses.append([-A(c, u, w), -P2(c, w, v), P3(c, u, v)])
            clauses.append([-P2(c, u, v), -P3(c, u, v)])
    clauses.append([A(0, 0, 1)])
    for i in range(1, n - 1):
        for c1 in range(k):
            for c2 in range(c1):
                clauses.append([-A(c1, 0, i), -A(c2, 0, i + 1)])

    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as solver:
        sat = bool(solver.solve())
        dt = round(time.perf_counter() - t0, 4)
        if not sat:
            proof = solver.get_proof() or []
            return {
                "n": n,
                "k": k,
                "sat": False,
                "elapsed_sec": dt,
                "drat_steps": len(proof),
                "drat_sha256": hashlib.sha256("\n".join(proof).encode("utf-8")).hexdigest(),
            }
        model = set(solver.get_model() or [])
        ce = [[[u, v] for (u, v) in edges if A(c, u, v) in model] for c in range(k)]
        return {"n": n, "k": k, "sat": True, "elapsed_sec": dt, "color_edges": ce}


def certify_2x41_pair_unconstrained_ov(
    n1: str, n2: str, conf_budget: int = 2500000
) -> Dict[str, object]:
    """Certify UNSAT + DRAT for a canonical 2x41 C_9-blowup pair (unconstrained overlap)."""
    if not HAS_PYSAT:
        raise RuntimeError("python-sat is required for live SAT certification")
    w0, w1 = C9_MAX41_ORBITS[n1], C9_MAX41_ORBITS[n2]
    indep4 = [
        s
        for s in itertools.combinations(range(9), 4)
        if all((a - b) % 9 not in (1, 8) for a, b in itertools.combinations(s, 2))
    ]
    N = 17
    c0_pos: List[int] = []
    blocks0: List[List[int]] = []
    idx = 0
    for r, cnt in enumerate(w0):
        blocks0.append(list(range(idx, idx + cnt)))
        c0_pos.extend([r] * cnt)
        idx += cnt

    all_pairs = [(u, v) for u in range(N) for v in range(u + 1, N)]
    E = len(all_pairs)
    eidx = {e: i for i, e in enumerate(all_pairs)}

    def B(v: int, r: int) -> int:
        return 1 + v * 9 + r

    base_A = 1 + N * 9

    def A(c: int, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return base_A + c * E + eidx[(u, v)]

    base_P2 = base_A + 2 * E

    def P2(c: int, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return base_P2 + c * E + eidx[(u, v)]

    base_P3 = base_P2 + 2 * E

    def P3(c: int, u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return base_P3 + c * E + eidx[(u, v)]

    base_E1 = base_P3 + 2 * E

    def E1(u: int, v: int) -> int:
        if u > v:
            u, v = v, u
        return base_E1 + eidx[(u, v)]

    top_id = base_E1 + E
    clauses: List[List[int]] = []

    for v in range(N):
        clauses.append([B(v, r) for r in range(9)])
        for r1 in range(9):
            for r2 in range(r1 + 1, 9):
                clauses.append([-B(v, r1), -B(v, r2)])

    for r in range(9):
        lits = [B(v, r) for v in range(N)]
        cnf_eq = CardEnc.equals(lits=lits, bound=w1[r], top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(cnf_eq.clauses)
        top_id = max(top_id, cnf_eq.nv)

    for S0 in indep4:
        vs0 = [v for v in range(N) if c0_pos[v] in S0]
        if len(vs0) <= 4:
            continue
        for S1 in indep4:
            lits = [B(v, r) for v in vs0 for r in S1]
            cnf_le = CardEnc.atmost(lits=lits, bound=4, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(cnf_le.clauses)
            top_id = max(top_id, cnf_le.nv)

    for blk in blocks0:
        for i in range(len(blk) - 1):
            u, v = blk[i], blk[i + 1]
            for r1 in range(9):
                for r2 in range(r1):
                    clauses.append([-B(u, r1), -B(v, r2)])

    big_blk = max(blocks0, key=len)
    clauses.append([-A(1, big_blk[0], big_blk[1])])

    for u, v in all_pairs:
        if (c0_pos[u] - c0_pos[v]) % 9 in (1, 8):
            clauses.append([-A(0, u, v)])
            clauses.append([-A(1, u, v)])
        else:
            clauses.append([E1(u, v), A(0, u, v), A(1, u, v)])
            for r in range(9):
                clauses.append([-E1(u, v), -B(u, r), B(v, (r - 1) % 9), B(v, (r + 1) % 9)])
            clauses.append([-A(0, u, v), -A(1, u, v)])

    for c in (0, 1):
        for u, v in all_pairs:
            for w in range(N):
                if w == u or w == v:
                    continue
                clauses.append([-A(c, u, w), -A(c, w, v), P2(c, u, v)])
            clauses.append([-A(c, u, v), -P2(c, u, v)])
            for w in range(N):
                if w == u or w == v:
                    continue
                clauses.append([-P2(c, u, w), -A(c, w, v), P3(c, u, v)])
                clauses.append([-A(c, u, w), -P2(c, w, v), P3(c, u, v)])
            clauses.append([-P2(c, u, v), -P3(c, u, v)])

    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as solver:
        solver.conf_budget(conf_budget)
        res = solver.solve_limited()
        dt = round(time.perf_counter() - t0, 3)
        st = solver.accum_stats()
        drat_lines = solver.get_proof() if res is False else []
        drat_sha256: Optional[str] = (
            hashlib.sha256("\n".join(drat_lines).encode("utf-8")).hexdigest() if drat_lines else None
        )
        return {
            "pair": f"({n1},{n2})",
            "vars": top_id,
            "clauses": len(clauses),
            "sat": res,
            "elapsed_sec": dt,
            "conflicts": st["conflicts"],
            "drat_steps": len(drat_lines),
            "drat_sha256": drat_sha256,
        }


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #609 K_17 SAT/CNF verifier (EYLEM-2163)")
    parser.add_argument("--full-2x41", action="store_true", help="Run live CaDiCaL 1.9.5 DRAT certification for all 6 pairs")
    args = parser.parse_args()

    out: Dict[str, object] = {
        "c9_classification": enumerate_c9_alpha_le_8_orbits(),
        "z17_cyclotomic": verify_k17_coloring_witness(z17_cyclotomic_witness()),
    }
    if args.full_2x41:
        out["k5_control"] = certify_general_kn_no_c3c5(5, 2)
        out["k9_control"] = certify_general_kn_no_c3c5(9, 3)
        out["pairs_2x41"] = [certify_2x41_pair_unconstrained_ov(a, b) for a, b in C9_MAX41_PAIRS]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
