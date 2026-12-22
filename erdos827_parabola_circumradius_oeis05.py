#!/usr/bin/env python3
"""Dual-engine exact solver and verifier for Erdos Problem 827 on the integer parabola.

Studies the canonical nonnegative integer parabola
    P_m = {(k, k^2) : 0 <= k < m}  (m >= 1),
whose points are unconditionally in planar general position (no 3 collinear by
Vandermonde determinant, no 4 concyclic by Schur-Vandermonde determinant).

Computes and cross-verifies four truncation-free integer sequences via two
independent geometric/combinatorial pipelines (stdlib-only, zero bare assertions):
  1. C_par(m) [offset 1]: Number of subsets S of P_m such that all C(|S|, 3)
     triples in S determine circles of pairwise different radii.
     - Method C1: Component-factorized broken-circuit edge inclusion-exclusion.
     - Method C2: Component-factorized vertex-conditioning Shannon recursion.
  2. M_par(m) [offset 1]: Maximum size of a subset S of P_m whose triples
     determine circles of pairwise different radii.
     - Method M1: Fixed-point vertex-dominance + unit-clause propagation BnB.
     - Method M2: Monotone-budget edge-pivot iterative-deepening hitting set.
  3. J_par(d) [offset 1]: Smallest m >= 1 such that m - M_par(m) >= d
     (revealing the 45-term cube-root law m + 1 - floor(m^(1/3)) and its exact
     refutation at m = 46 via (3, 9, 18) ~ (1, 2, 45), 4*R^2 = 46785700).
  4. R_par(m) [offset 3]: Number of distinct circumradii among the C(m, 3)
     triangles determined by P_m.
     - Method R1: Planar perpendicular-bisector exact rational circumcenter R^2.
     - Method R2: Vandermonde-cancelled integer invariant
       parC(a,b,c) = (1 + (a+b)^2) * (1 + (a+c)^2) * (1 + (b+c)^2) = 4 * R^2.

Author: Alp Albayrak (Istanbul, Turkiye)
Package: OMI-GI-IS-ERDOS-OEIS-05 (IS-ERDOS-OEIS-05)
"""

from __future__ import annotations

import argparse
import json
import math
import time
from collections import defaultdict
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple


Point2D = Tuple[int, int]
Triple = Tuple[int, int, int]


def parabola_point(k: int) -> Point2D:
    """Return the integer parabola point (k, k^2)."""
    return (k, k * k)


def cross2d(p1: Point2D, p2: Point2D, p3: Point2D) -> int:
    """Twice the signed area of triangle (p1, p2, p3)."""
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])


def concyclic_det(p1: Point2D, p2: Point2D, p3: Point2D, p4: Point2D) -> int:
    """Lifted paraboloid 3x3 determinant testing concyclicity of four 2D points."""
    z1 = p1[0] * p1[0] + p1[1] * p1[1]
    a1, b1, c1 = p2[0] - p1[0], p2[1] - p1[1], p2[0] * p2[0] + p2[1] * p2[1] - z1
    a2, b2, c2 = p3[0] - p1[0], p3[1] - p1[1], p3[0] * p3[0] + p3[1] * p3[1] - z1
    a3, b3, c3 = p4[0] - p1[0], p4[1] - p1[1], p4[0] * p4[0] + p4[1] * p4[1] - z1
    return (
        a1 * (b2 * c3 - b3 * c2)
        - b1 * (a2 * c3 - a3 * c2)
        + c1 * (a2 * b3 - a3 * b2)
    )


def verify_planar_general_position(m_max: int) -> Tuple[int, int]:
    """Exhaustively check non-collinearity and non-concyclicity on P_{m_max}."""
    pts = [parabola_point(k) for k in range(m_max)]
    triples_checked = 0
    quads_checked = 0
    for c in range(2, m_max):
        for b in range(1, c):
            for a in range(b):
                cr = cross2d(pts[a], pts[b], pts[c])
                expected_cr = (b - a) * (c - a) * (c - b)
                if cr <= 0 or cr != expected_cr:
                    raise RuntimeError(
                        f"Collinearity or Vandermonde mismatch at {(a, b, c)}: {cr}"
                    )
                triples_checked += 1
    for d in range(3, m_max):
        for c in range(2, d):
            for b in range(1, c):
                for a in range(b):
                    cd = concyclic_det(pts[a], pts[b], pts[c], pts[d])
                    expected_cd = (
                        (b - a)
                        * (c - a)
                        * (d - a)
                        * (c - b)
                        * (d - b)
                        * (d - c)
                        * (a + b + c + d)
                    )
                    if cd <= 0 or cd != expected_cd:
                        raise RuntimeError(
                            f"Concyclicity or Schur mismatch at {(a, b, c, d)}: {cd}"
                        )
                    quads_checked += 1
    return triples_checked, quads_checked


def circumradius_sq_bisector_rational(a: int, b: int, c: int) -> Tuple[int, int]:
    """Method R1: Exact reduced rational R^2 from 2D perpendicular bisectors."""
    xa, ya = a, a * a
    xb, yb = b, b * b
    xc, yc = c, c * c
    dx2, dy2 = xb - xa, yb - ya
    dx3, dy3 = xc - xa, yc - ya
    det = 2 * (dx2 * dy3 - dy2 * dx3)
    if det == 0:
        raise RuntimeError(f"Degenerate collinear triple {(a, b, c)}")
    z2 = dx2 * (xa + xb) + dy2 * (ya + yb)
    z3 = dx3 * (xa + xc) + dy3 * (ya + yc)
    dux = z2 * dy3 - z3 * dy2
    duy = dx2 * z3 - dx3 * z2
    rx = dux - det * xa
    ry = duy - det * ya
    num = rx * rx + ry * ry
    den = det * det
    g = math.gcd(num, den)
    return (num // g, den // g)


def par_c_invariant(a: int, b: int, c: int) -> int:
    """Method R2: Vandermonde-cancelled integer invariant 4 * R^2 on y = x^2."""
    sab = a + b
    sac = a + c
    sbc = b + c
    return (1 + sab * sab) * (1 + sac * sac) * (1 + sbc * sbc)


def build_bisector_hypergraph(
    m_max: int,
) -> Tuple[Dict[int, int], Dict[Tuple[int, int], List[Triple]]]:
    """Build distinct-radius counts R_par(3..m_max) and collisions via Method R1."""
    freq: Dict[Tuple[int, int], int] = defaultdict(int)
    for c in range(2, m_max):
        for b in range(1, c):
            for a in range(b):
                freq[circumradius_sq_bisector_rational(a, b, c)] += 1

    r_by_m: Dict[int, int] = {}
    seen: Set[Tuple[int, int]] = set()
    collisions: Dict[Tuple[int, int], List[Triple]] = defaultdict(list)
    for c in range(2, m_max):
        for b in range(1, c):
            for a in range(b):
                key = circumradius_sq_bisector_rational(a, b, c)
                seen.add(key)
                if freq[key] > 1:
                    collisions[key].append((a, b, c))
        r_by_m[c + 1] = len(seen)
    return r_by_m, collisions


def build_parc_hypergraph(
    m_max: int,
) -> Tuple[Dict[int, int], Dict[int, List[Triple]]]:
    """Build distinct-radius counts R_par(3..m_max) and collisions via Method R2."""
    sq1 = [1 + s * s for s in range(2 * m_max)]
    freq: Dict[int, int] = defaultdict(int)
    for c in range(2, m_max):
        for b in range(1, c):
            fbc = sq1[b + c]
            for a in range(b):
                freq[sq1[a + b] * sq1[a + c] * fbc] += 1

    r_by_m: Dict[int, int] = {}
    seen: Set[int] = set()
    collisions: Dict[int, List[Triple]] = defaultdict(list)
    for c in range(2, m_max):
        for b in range(1, c):
            fbc = sq1[b + c]
            for a in range(b):
                val = sq1[a + b] * sq1[a + c] * fbc
                seen.add(val)
                if freq[val] > 1:
                    collisions[val].append((a, b, c))
        r_by_m[c + 1] = len(seen)
    return r_by_m, collisions


def extract_minimal_forbidden_edges(
    collisions_values: Sequence[Sequence[Triple]],
) -> List[FrozenSet[int]]:
    """Extract inclusion-minimal forbidden vertex unions from colliding triples."""
    raw_unions: Set[FrozenSet[int]] = set()
    for tris in collisions_values:
        n_t = len(tris)
        for i in range(n_t):
            s_i = frozenset(tris[i])
            for j in range(i + 1, n_t):
                union_ij = s_i | frozenset(tris[j])
                if len(union_ij) < 5:
                    raise RuntimeError(
                        f"4-point collision violates strict chain theorem: {union_ij}"
                    )
                raw_unions.add(union_ij)

    ordered = sorted(raw_unions, key=lambda e: (len(e), sorted(e)))
    minimal: List[FrozenSet[int]] = []
    for edge in ordered:
        if not any(prev.issubset(edge) for prev in minimal):
            minimal.append(edge)
    return minimal


def split_active_components(
    edges: Sequence[FrozenSet[int]],
) -> Tuple[Set[int], List[Tuple[int, List[int]]]]:
    """Partition a hypergraph into connected components encoded as integer bitmasks."""
    if not edges:
        return set(), []
    adj: Dict[int, Set[int]] = defaultdict(set)
    active: Set[int] = set()
    for edge in edges:
        active.update(edge)
        for u in edge:
            adj[u].update(edge)

    visited: Set[int] = set()
    components: List[Tuple[int, List[int]]] = []
    for start in sorted(active):
        if start not in visited:
            visited.add(start)
            queue = [start]
            comp_verts = []
            while queue:
                cur = queue.pop()
                comp_verts.append(cur)
                for nxt in adj[cur]:
                    if nxt not in visited:
                        visited.add(nxt)
                        queue.append(nxt)
            comp_set = set(comp_verts)
            comp_edges = [e for e in edges if next(iter(e)) in comp_set]
            vmap = {u: idx for idx, u in enumerate(sorted(comp_verts))}
            masks = [sum(1 << vmap[u] for u in e) for e in comp_edges]
            components.append((len(comp_verts), masks))
    return active, components


def count_independent_sets_ie(n_verts: int, edge_masks: Sequence[int]) -> int:
    """Method C1: Broken-circuit / dominated-edge inclusion-exclusion."""
    ordered = sorted(edge_masks, key=lambda x: x.bit_count())
    num_edges = len(ordered)
    pow2 = [1 << i for i in range(n_verts + 1)]

    def dfs(idx: int, union_mask: int) -> int:
        for j in range(idx, num_edges):
            if (ordered[j] & union_mask) == ordered[j]:
                return 0
        if idx == num_edges:
            return pow2[n_verts - union_mask.bit_count()]
        return dfs(idx + 1, union_mask) - dfs(idx + 1, union_mask | ordered[idx])

    return dfs(0, 0)


def count_independent_sets_shannon(n_verts: int, edge_masks: Sequence[int]) -> int:
    """Method C2: Vertex-conditioning Shannon recursion with minimal-antichain pruning."""
    memo: Dict[Tuple[int, Tuple[int, ...]], int] = {}

    def solve(rem_v_mask: int, edges_tuple: Tuple[int, ...]) -> int:
        if not edges_tuple:
            return 1 << rem_v_mask.bit_count()
        state = (rem_v_mask, edges_tuple)
        if state in memo:
            return memo[state]

        best_v = -1
        best_deg = -1
        tmp = rem_v_mask
        while tmp:
            lsb = tmp & -tmp
            deg = sum(1 for e in edges_tuple if (e & lsb))
            if deg > best_deg:
                best_deg = deg
                best_v = lsb
            tmp ^= lsb

        if best_deg <= 0:
            res = 1 << rem_v_mask.bit_count()
            memo[state] = res
            return res

        new_rem = rem_v_mask ^ best_v
        e_exclude = tuple(sorted(e for e in edges_tuple if not (e & best_v)))
        total = solve(new_rem, e_exclude)

        shrunk: List[int] = []
        feasible = True
        for e in edges_tuple:
            ne = e & ~best_v
            if ne == 0:
                feasible = False
                break
            shrunk.append(ne)
        if feasible:
            uniq = sorted(set(shrunk), key=lambda x: (x.bit_count(), x))
            minimal: List[int] = []
            for e in uniq:
                if not any((prev & e) == prev for prev in minimal):
                    minimal.append(e)
            total += solve(new_rem, tuple(minimal))

        memo[state] = total
        return total

    return solve((1 << n_verts) - 1, tuple(sorted(edge_masks)))


def compute_c_par_dual(min_edges: Sequence[FrozenSet[int]], m_max: int) -> List[int]:
    """Compute C_par(1..m_max) with both Method C1 and Method C2 and cross-verify."""
    c_seq: List[int] = []
    cached_edge_count = -1
    cached_active_count = 0
    cached_ie_factor = 1
    cached_sh_factor = 1

    for m in range(1, m_max + 1):
        em = [e for e in min_edges if max(e) < m]
        if len(em) != cached_edge_count:
            active, comps = split_active_components(em)
            cached_active_count = len(active)
            f_ie = 1
            f_sh = 1
            for nv, masks in comps:
                f_ie *= count_independent_sets_ie(nv, masks)
                f_sh *= count_independent_sets_shannon(nv, masks)
            cached_ie_factor = f_ie
            cached_sh_factor = f_sh
            cached_edge_count = len(em)

        free_vertices = m - cached_active_count
        val_ie = cached_ie_factor << free_vertices
        val_sh = cached_sh_factor << free_vertices
        if val_ie != val_sh:
            raise RuntimeError(
                f"C_par dual mismatch at m={m}: IE={val_ie} vs Shannon={val_sh}"
            )
        c_seq.append(val_ie)
    return c_seq


def hitting_number_dominance_up(edges: Sequence[FrozenSet[int]]) -> int:
    """Method M1: Fixed-point vertex-dominance + unit propagation + binary branch."""
    init_clauses = [frozenset(e) for e in edges]

    def reduce_and_solve(clauses: List[FrozenSet[int]], ub: int) -> int:
        cost = 0
        cls = clauses
        while cls:
            if cost >= ub:
                return ub
            cls_sorted = sorted(set(cls), key=len)
            if not cls_sorted[0]:
                return ub
            min_cls: List[FrozenSet[int]] = []
            for c in cls_sorted:
                if not any(prev.issubset(c) for prev in min_cls):
                    min_cls.append(c)
            cls = min_cls

            units = {next(iter(c)) for c in cls if len(c) == 1}
            if units:
                cost += len(units)
                if cost >= ub:
                    return ub
                cls = [c for c in cls if not (c & units)]
                continue

            v_inc: Dict[int, int] = defaultdict(int)
            for idx, c in enumerate(cls):
                bit = 1 << idx
                for v in c:
                    v_inc[v] |= bit
            verts = sorted(
                v_inc.keys(), key=lambda v: (v_inc[v].bit_count(), v), reverse=True
            )
            kept: List[int] = []
            dropped: Set[int] = set()
            for v in verts:
                mv = v_inc[v]
                if any((mv & v_inc[u]) == mv for u in kept):
                    dropped.add(v)
                else:
                    kept.append(v)
            if dropped:
                cls = [c - dropped for c in cls]
                continue
            break

        if not cls:
            return cost

        disj = 0
        used: Set[int] = set()
        for c in cls:
            if not (c & used):
                disj += 1
                used |= c
        if cost + disj >= ub:
            return ub

        v_deg: Dict[int, int] = defaultdict(int)
        for c in cls:
            for v in c:
                v_deg[v] += 1
        piv = max(v_deg.keys(), key=lambda v: v_deg[v])

        res_in = reduce_and_solve([c for c in cls if piv not in c], ub - cost - 1)
        best = min(ub, cost + 1 + res_in)
        if cost + 1 < best:
            shrunk = [c - {piv} for c in cls]
            if all(shrunk):
                res_out = reduce_and_solve(shrunk, best - cost)
                best = min(best, cost + res_out)
        return best

    return reduce_and_solve(init_clauses, len(init_clauses) + 1)


def hitting_number_edge_id(edges: Sequence[FrozenSet[int]], start_budget: int) -> int:
    """Method M2: Pure edge-pivot iterative deepening without vertex dominance."""
    if not edges:
        return 0
    verts = sorted(set().union(*edges))
    vmap = {v: 1 << idx for idx, v in enumerate(verts)}
    emasks = sorted(
        [sum(vmap[v] for v in e) for e in edges], key=lambda x: x.bit_count()
    )

    def can_hit(uncovered: List[int], budget: int) -> bool:
        if not uncovered:
            return True
        if budget <= 0:
            return False
        disj = 0
        used = 0
        for e in uncovered:
            if (e & used) == 0:
                disj += 1
                used |= e
                if disj > budget:
                    return False

        piv_e = min(uncovered, key=lambda e: e.bit_count())
        cands: List[Tuple[int, int]] = []
        tmp = piv_e
        while tmp:
            lsb = tmp & -tmp
            freq_v = sum(1 for e in uncovered if (e & lsb))
            cands.append((freq_v, lsb))
            tmp ^= lsb
        cands.sort(reverse=True)

        need = len(uncovered)
        for freq_v, vbit in cands:
            if freq_v * budget < need:
                break
            nxt = [e for e in uncovered if not (e & vbit)]
            if can_hit(nxt, budget - 1):
                return True
        return False

    budget = max(0, start_budget)
    while not can_hit(emasks, budget):
        budget += 1
    return budget


def compute_m_par_dual(min_edges: Sequence[FrozenSet[int]], m_max: int) -> List[int]:
    """Compute M_par(1..m_max) with both Method M1 and Method M2 and cross-verify."""
    m_seq: List[int] = []
    prev_edge_count = -1
    tau_m1 = 0
    tau_m2 = 0

    for m in range(1, m_max + 1):
        em = [e for e in min_edges if max(e) < m]
        if len(em) != prev_edge_count:
            tau_m1 = hitting_number_dominance_up(em)
            tau_m2 = hitting_number_edge_id(em, tau_m2)
            if tau_m1 != tau_m2:
                raise RuntimeError(
                    f"M_par hitting-number mismatch at m={m}: M1={tau_m1} vs M2={tau_m2}"
                )
            prev_edge_count = len(em)
        m_seq.append(m - tau_m1)
    return m_seq


def compute_deficit_jumps(m_par_seq: Sequence[int]) -> List[int]:
    """Extract J_par(d): smallest m >= 1 where deficit m - M_par(m) >= d."""
    max_def = len(m_par_seq) - m_par_seq[-1]
    jumps: List[int] = []
    for target_d in range(1, max_def + 1):
        for idx, val in enumerate(m_par_seq):
            m = idx + 1
            if m - val >= target_d:
                jumps.append(m)
                break
    return jumps


def integer_cube_root_floor(n: int) -> int:
    """Exact integer floor(n^(1/3)) for n >= 0 without floating-point error."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def audit_origin_pinning_and_family(
    collisions_by_parc: Dict[int, List[Triple]], m_max: int
) -> Dict[str, int]:
    """Verify Origin-Pinning Theorem (Theorem 9) and infinite family (Theorem 7)."""
    shared_sum_pairs = 0
    origin_pinned_pairs = 0
    disjoint_zerofree_pairs = 0

    for tris in collisions_by_parc.values():
        n_t = len(tris)
        for i in range(n_t):
            a1, b1, c1 = tris[i]
            sums1 = {a1 + b1, a1 + c1, b1 + c1}
            for j in range(i + 1, n_t):
                a2, b2, c2 = tris[j]
                sums2 = {a2 + b2, a2 + c2, b2 + c2}
                if sums1 & sums2:
                    shared_sum_pairs += 1
                    if a1 == 0 and a2 == 0:
                        origin_pinned_pairs += 1
                    else:
                        raise RuntimeError(
                            f"Origin-Pinning violated by {(a1,b1,c1)} and {(a2,b2,c2)}"
                        )
                elif a1 > 0 and a2 > 0:
                    disjoint_zerofree_pairs += 1

    family_checked = 0
    for t in range(1, 51):
        p_left = par_c_invariant(0, t + 3, t * t + 3 * t + 3)
        p_right = par_c_invariant(0, t + 1, t * t + 4 * t + 6)
        if p_left != p_right:
            raise RuntimeError(f"Parametric family failed at t={t}")
        family_checked += 1

    return {
        "m_max": m_max,
        "collision_radii_count": len(collisions_by_parc),
        "shared_sum_pairs": shared_sum_pairs,
        "origin_pinned_pairs": origin_pinned_pairs,
        "disjoint_zerofree_pairs": disjoint_zerofree_pairs,
        "parametric_family_verified_t_max": family_checked,
    }


def run_full_audit(
    m_max_parc: int = 160,
    m_max_bisector: int = 65,
    m_max_cpar: int = 45,
    m_max_gp_check: int = 20,
) -> Dict[str, object]:
    """Run complete dual-method verification and return reproducible results."""
    t0 = time.perf_counter()
    triples_gp, quads_gp = verify_planar_general_position(m_max_gp_check)

    r_bis, coll_bis = build_bisector_hypergraph(m_max_bisector)
    r_parc, coll_parc = build_parc_hypergraph(m_max_parc)

    for m in range(3, m_max_bisector + 1):
        if r_bis[m] != r_parc[m]:
            raise RuntimeError(
                f"R_par dual mismatch at m={m}: bisector={r_bis[m]} vs parC={r_parc[m]}"
            )

    min_edges_bis = extract_minimal_forbidden_edges(list(coll_bis.values()))
    min_edges_parc = extract_minimal_forbidden_edges(list(coll_parc.values()))
    truncated_parc_edges = [e for e in min_edges_parc if max(e) < m_max_bisector]
    if min_edges_bis != truncated_parc_edges:
        raise RuntimeError("Minimal forbidden hyperedges differ between R1 and R2")

    c_par = compute_c_par_dual(min_edges_parc, m_max_cpar)
    m_par = compute_m_par_dual(min_edges_parc, m_max_parc)
    j_par = compute_deficit_jumps(m_par)

    cube_law_break_m = -1
    for m in range(1, m_max_parc + 1):
        cube_pred = m + 1 - integer_cube_root_floor(m)
        if m_par[m - 1] != cube_pred:
            cube_law_break_m = m
            break

    pin_stats = audit_origin_pinning_and_family(coll_parc, m_max_parc)
    pin_stats["first_cube_law_break_m"] = cube_law_break_m

    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "problem": 827,
        "elapsed_seconds": elapsed,
        "general_position_verified": {
            "m_max": m_max_gp_check,
            "triples": triples_gp,
            "quadruples": quads_gp,
        },
        "hypergraph_summary": {
            "m_max_parc": m_max_parc,
            "m_max_bisector_cross_check": m_max_bisector,
            "total_triples_m_max": m_max_parc * (m_max_parc - 1) * (m_max_parc - 2) // 6,
            "minimal_forbidden_edges": len(min_edges_parc),
            "size_5_edges": sum(1 for e in min_edges_parc if len(e) == 5),
            "size_6_edges": sum(1 for e in min_edges_parc if len(e) == 6),
        },
        "structural_theorems_audit": pin_stats,
        "C_par_1_to_45": c_par,
        "M_par_1_to_60": m_par[:60],
        "M_par_160": m_par[m_max_parc - 1],
        "J_par_deficit_jumps": j_par,
        "R_par_3_to_40": [r_parc[m] for m in range(3, min(41, m_max_parc + 1))],
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Dual-engine exact verifier for Erdos Problem 827 integer parabola."
    )
    parser.add_argument("--m-max", type=int, default=160)
    parser.add_argument("--bisector-max", type=int, default=65)
    parser.add_argument("--cpar-max", type=int, default=45)
    args = parser.parse_args()

    result = run_full_audit(
        m_max_parc=args.m_max,
        m_max_bisector=args.bisector_max,
        m_max_cpar=args.cpar_max,
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
