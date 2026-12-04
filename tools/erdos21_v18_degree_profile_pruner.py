#!/usr/bin/env python3
"""Erdos Problem #21 (f(5) = 13, |F| = 12) — |V| = 18 Degree-Profile Pruner.

Analyzes degree profiles for hypothetical 12-edge, 5-uniform Erdos-Lovasz families
on 15 <= |V| <= 18 after the complete UNSAT elimination of |V| = 19 (n4 in {6, 7, 8}):
  1. General degree-sum partitions (n1 + n2 + ... + n12 = |V|, sum d * n_d = 60)
     reduced via universal degree bounds (2 <= deg(v) <= 4, n2 <= 6, n4 >= 5)
     and pairwise intersection double counting (sum d(d-1) >= 132).
  2. Closed-form Quadratic Mantel Barrier (n4 * (n4 - 1) <= 12 * n4 - 24) from
     dual-star co-occurrence dichotomy (1 <= c(x, y) <= 2 when f_free < 3) and
     triple-avoidance (|C_x union C_y union C_z| <= 9), eliminating n4 = 12 and n4 = 11
     at |V| = 18 with zero search.
  3. Edge-intersection triangle inequalities (|A cap B| + |A cap C| - 5 <= |B cap C|),
     per-edge local excess laws, and OR-Tools CP-SAT intersection-matrix feasibility.
  4. Stabilizer-seeded CaDiCaL SAT+CEGAR and S_6 x S_12 canonical V4-orbit + V3 SAT
     verification eliminating n4 = 10 and n4 = 6 at |V| = 18, narrowing |V| = 18 from
     7 Diophantine profiles down to 3 interior profiles (n4 in {7, 8, 9}).

Currency/symbol hygiene: USD only, zero ASCII-36 characters.
"""

from __future__ import annotations

import argparse
import dataclasses
import functools
import itertools
import json
import math
import os
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = None  # type: ignore[assignment]

try:
    from pysat.card import CardEnc
    from pysat.solvers import Solver
except ImportError:  # pragma: no cover
    CardEnc = None  # type: ignore[assignment]
    Solver = None  # type: ignore[assignment]


def _load_cp_model() -> Any:
    """Lazy-load OR-Tools CP-SAT only when invoked."""
    try:
        from ortools.sat.python import cp_model

        return cp_model
    except ImportError:  # pragma: no cover
        return None


@dataclasses.dataclass(frozen=True)
class DegreeProfile:
    """Degree multiplicity profile (n2, n3, n4) for |F| = 12, k = 5."""

    vertex_count: int
    n2: int
    n3: int
    n4: int

    @property
    def degree_sum(self) -> int:
        return 2 * self.n2 + 3 * self.n3 + 4 * self.n4

    @property
    def dual_star_edges(self) -> int:
        return 2 * self.n2

    @property
    def v2_free_edges(self) -> int:
        return 12 - 2 * self.n2

    @property
    def pair_incidence_v(self) -> int:
        return self.n2 * 1 + self.n3 * 3 + self.n4 * 6

    @property
    def unordered_pair_excess(self) -> int:
        return self.pair_incidence_v - 66

    @property
    def ordered_pair_excess(self) -> int:
        return (2 * self.n2 + 6 * self.n3 + 12 * self.n4) - 132

    @property
    def triple_incidence_v(self) -> int:
        return self.n3 * 1 + self.n4 * 4

    @property
    def quad_incidence_v(self) -> int:
        return self.n4

    @property
    def valid_v4_columns(self) -> int:
        return valid_columns_count(self.n2, 4)

    @property
    def valid_v3_columns(self) -> int:
        return valid_columns_count(self.n2, 3)


def valid_columns_count(n2: int, r: int) -> int:
    """Count 12-edge bitmasks of weight r hitting at most one edge per dual-star pair."""
    f_free = 12 - 2 * n2
    total = 0
    for t in range(r + 1):
        rem = r - t
        if 0 <= t <= f_free and 0 <= rem <= n2:
            total += math.comb(f_free, t) * math.comb(n2, rem) * (1 << rem)
    return total


def mantel_g2_lower(k4: int) -> int:
    """Minimum number of c >= 2 pairs inside an edge with k4 degree-4 vertices."""
    if k4 <= 2:
        return 0
    return ((k4 - 1) * (k4 - 1)) // 4


def count_general_degree_partitions(
    vertex_count: int = 18,
    edge_sum: int = 60,
    max_deg: int = 12,
) -> Dict[str, int]:
    """Count nonnegative solutions (n_1..n_{max_deg}) to sum n_d = V and sum d * n_d = edge_sum."""

    @functools.lru_cache(maxsize=None)
    def ways_from(d: int, rem_v: int, rem_s: int) -> int:
        if rem_v == 0:
            return 1 if rem_s == 0 else 0
        if d > max_deg or rem_s < d * rem_v or rem_s > max_deg * rem_v:
            return 0
        if d == max_deg:
            return 1 if rem_s == max_deg * rem_v else 0
        ans = 0
        for cnt in range(min(rem_v, rem_s // d) + 1):
            ans += ways_from(d + 1, rem_v - cnt, rem_s - d * cnt)
        return ans

    total = 0
    no_deg1 = 0
    in_234 = 0
    in_234_pair_ok = 0

    for n1 in range(min(vertex_count, edge_sum) + 1):
        rv1 = vertex_count - n1
        rs1 = edge_sum - n1
        for n2 in range(min(rv1, rs1 // 2) + 1):
            rv2 = rv1 - n2
            rs2 = rs1 - 2 * n2
            for n3 in range(min(rv2, rs2 // 3) + 1):
                rv3 = rv2 - n3
                rs3 = rs2 - 3 * n3
                for n4 in range(min(rv3, rs3 // 4) + 1):
                    rv4 = rv3 - n4
                    rs4 = rs3 - 4 * n4
                    w = ways_from(5, rv4, rs4)
                    if w == 0:
                        continue
                    total += w
                    if n1 == 0:
                        no_deg1 += w
                        if rv4 == 0:
                            in_234 += w
                            if 2 * n2 + 6 * n3 + 12 * n4 >= 132:
                                in_234_pair_ok += w

    return {
        "vertex_count": vertex_count,
        "raw_partitions_d1_to_d12": total,
        "after_deg_ge_2": no_deg1,
        "after_deg_le_4": in_234,
        "after_pair_double_count": in_234_pair_ok,
    }


def enumerate_diophantine_profiles(
    v_min: int = 15,
    v_max: int = 21,
    enforce_structural: bool = True,
) -> List[DegreeProfile]:
    """Enumerate Diophantine (n2, n3, n4) profiles for 12-edge 5-uniform families."""
    profiles: List[DegreeProfile] = []
    for v in range(v_min, v_max + 1):
        for n2 in range(0, v + 1):
            for n3 in range(0, v - n2 + 1):
                n4 = v - n2 - n3
                if 2 * n2 + 3 * n3 + 4 * n4 != 60:
                    continue
                if 2 * n2 + 6 * n3 + 12 * n4 < 132:
                    continue
                if enforce_structural and (n2 > 6 or n4 < 5):
                    continue
                profiles.append(DegreeProfile(vertex_count=v, n2=n2, n3=n3, n4=n4))
    return profiles


def quadratic_mantel_barrier_holds(n4: int) -> bool:
    """Closed-form necessary condition n4 * (n4 - 1) <= 12 * n4 - 24."""
    return n4 * (n4 - 1) <= 12 * n4 - 24


@functools.lru_cache(maxsize=4096)
def _cached_triangle_cpsat(
    n2: int,
    n4: int,
    dual_sig: Tuple[Tuple[int, int], ...],
    free_sig: Tuple[int, ...],
) -> bool:
    """Memoized OR-Tools CP-SAT solver on canonical dual-pair & free-edge excess signatures."""
    f_dual = 2 * n2
    exc: List[int] = []
    for a, b in dual_sig:
        exc.extend([a, b])
    exc.extend(free_sig)

    def is_dual_sibling(a: int, b: int) -> bool:
        return a < f_dual and b < f_dual and (a // 2 == b // 2)

    active = [a for a in range(12) if exc[a] > 0]
    for a in active:
        cap_a = sum(min(3, exc[b]) for b in active if b != a and not is_dual_sibling(a, b))
        if exc[a] > cap_a:
            return False

    cp_model = _load_cp_model()
    if cp_model is None:
        return True

    model = cp_model.CpModel()
    e_var: Dict[Tuple[int, int], Any] = {}
    for a, b in itertools.combinations(active, 2):
        if is_dual_sibling(a, b):
            e_var[(a, b)] = model.new_constant(0)
        else:
            ub = min(3, exc[a], exc[b])
            e_var[(a, b)] = model.new_int_var(0, ub, f"e_{a}_{b}")

    def get_e(a: int, b: int) -> Any:
        return e_var[(a, b)] if a < b else e_var[(b, a)]

    for a in active:
        model.add(sum(get_e(a, b) for b in active if b != a) == exc[a])

    model.add(sum(e_var[(a, b)] for a, b in itertools.combinations(active, 2)) == n4)

    for a, b, c in itertools.combinations(active, 3):
        eab, eac, ebc = get_e(a, b), get_e(a, c), get_e(b, c)
        model.add(eab + eac - 4 <= ebc)
        model.add(eab + ebc - 4 <= eac)
        model.add(eac + ebc - 4 <= eab)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 0.1
    status = solver.solve(model)
    return status in (cp_model.OPTIMAL, cp_model.FEASIBLE)


def check_edge_intersection_triangle_cpsat(
    n2: int,
    n4: int,
    dual_k4: Sequence[int],
    free_k4: Sequence[int],
) -> bool:
    """Check whether an edge k4-distribution admits a symmetric 12x12 intersection matrix
    satisfying 1 <= m_{a,b} <= 4, m_{2i,2i+1} = 1, exact local excess
    sum_{b != a} (m_{a,b} - 1) = k4(a) - k2(a) - 1, and all intersection triangle
    inequalities m_{a,b} + m_{a,c} - 5 <= m_{b,c}.
    """
    f_dual = 2 * n2
    k4_all = list(dual_k4) + list(free_k4)
    if len(k4_all) != 12:
        raise ValueError(f"Expected 12 edges, got {len(k4_all)}")

    exc = [k4_all[a] - (1 if a < f_dual else 0) - 1 for a in range(12)]
    if any(x < 0 for x in exc) or sum(exc) != 2 * n4:
        return False

    dual_sig = tuple(
        sorted((min(exc[2 * i], exc[2 * i + 1]), max(exc[2 * i], exc[2 * i + 1])) for i in range(n2))
    )
    free_sig = tuple(sorted(exc[f_dual:]))
    return _cached_triangle_cpsat(n2, n4, dual_sig, free_sig)


def prune_v18_k4_multisets(n4: int, run_triangle_cpsat: bool = True) -> Dict[str, object]:
    """Enumerate and prune edge-level (k4_dual, k4_free) multisets for a |V| = 18 profile."""
    if not (6 <= n4 <= 12):
        raise ValueError(f"Expected 6 <= n4 <= 12 for |V| = 18, got {n4}")
    n2 = n4 - 6
    n3 = 24 - 2 * n4
    f_dual = 2 * n2
    f_free = 12 - f_dual
    v4_pairs = math.comb(n4, 2)

    dual_opts = list(itertools.combinations_with_replacement([2, 3, 4], f_dual)) if f_dual > 0 else [()]
    free_opts = list(itertools.combinations_with_replacement([1, 2, 3, 4, 5], f_free)) if f_free > 0 else [()]

    arith_count = 0
    pairing_survivors: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    mantel_survivors: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    triangle_survivors: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []

    for dc in dual_opts:
        for fc in free_opts:
            if sum(dc) + sum(fc) != 4 * n4:
                continue
            if any(k > n4 for k in dc + fc):
                continue
            sum_binom = sum(math.comb(k, 2) for k in dc + fc)
            if sum_binom < v4_pairs:
                continue
            arith_count += 1
            s_dc = sorted(dc)
            if not all(s_dc[j] + s_dc[2 * n2 - 1 - j] <= n4 for j in range(n2)):
                continue
            pairing_survivors.append((dc, fc))

            excess_v4 = sum_binom - v4_pairs
            mantel_demand = sum(mantel_g2_lower(k) for k in dc + fc)
            if 2 * excess_v4 < mantel_demand:
                continue
            mantel_survivors.append((dc, fc))

            if run_triangle_cpsat:
                paired_dc: List[int] = []
                for j in range(n2):
                    paired_dc.extend([s_dc[2 * n2 - 1 - j], s_dc[j]])
                if check_edge_intersection_triangle_cpsat(n2, n4, paired_dc, fc):
                    triangle_survivors.append((dc, fc))
            else:
                triangle_survivors.append((dc, fc))

    return {
        "n4": n4,
        "n2": n2,
        "n3": n3,
        "f_dual": f_dual,
        "f_free": f_free,
        "quadratic_mantel_barrier_ok": quadratic_mantel_barrier_holds(n4),
        "arith_k4_multisets": arith_count,
        "dual_pairing_survivors": len(pairing_survivors),
        "universal_mantel_survivors": len(mantel_survivors),
        "triangle_cpsat_survivors": len(triangle_survivors),
    }


def enumerate_n4_six_canonical_v4_orbits() -> List[Tuple[int, ...]]:
    """Enumerate all 107 canonical 6x12 V4 column-mask orbits under S_6 x S_12 at |V|=18, n4=6."""
    if np is None:
        raise RuntimeError("numpy is required for vectorized n4=6 orbit canonicalization")

    masks = sorted([sum(1 << (11 - e) for e in c) for c in itertools.combinations(range(12), 4)], reverse=True)
    idx_of = {m: i for i, m in enumerate(masks)}
    r0 = (1 << 11) | (1 << 10) | (1 << 9) | (1 << 8)

    def split_blocks(blocks: Sequence[Sequence[int]], rm: int) -> List[List[int]]:
        out: List[List[int]] = []
        for b in blocks:
            ones = [bit for bit in b if (rm >> bit) & 1]
            zeros = [bit for bit in b if not ((rm >> bit) & 1)]
            if len(ones) > 1:
                out.append(ones)
            if len(zeros) > 1:
                out.append(zeros)
        return out

    def block_sorted(rm: int, blocks: Sequence[Sequence[int]]) -> bool:
        for b in blocks:
            for k in range(len(b) - 1):
                if ((rm >> b[k]) & 1) < ((rm >> b[k + 1]) & 1):
                    return False
        return True

    s12_set = set()
    for s in (4, 3, 2, 1):
        r1 = sum(1 << (11 - i) for i in range(s)) | sum(1 << (7 - j) for j in range(4 - s))
        i1 = idx_of[r1]
        u01 = r0 | r1
        blocks2 = [
            b
            for b in [
                [11 - i for i in range(s)],
                [11 - i for i in range(s, 4)],
                [7 - j for j in range(4 - s)],
                list(range(3 + s, -1, -1)),
            ]
            if len(b) > 1
        ]
        sub = [
            m
            for m in masks[i1:]
            if 1 <= (m & r0).bit_count() <= s
            and 1 <= (m & r1).bit_count() <= s
            and (m | u01).bit_count() <= 9
        ]
        for idx2, r2 in enumerate(sub):
            if not block_sorted(r2, blocks2):
                continue
            blocks3 = split_blocks(blocks2, r2)
            u02 = r0 | r2
            u12 = r1 | r2
            u012 = u01 | r2
            sub3 = [
                m
                for m in sub[idx2:]
                if 1 <= (m & r2).bit_count() <= s
                and (m | u02).bit_count() <= 9
                and (m | u12).bit_count() <= 9
                and (m | u012) != 4095
            ]
            for idx3, r3 in enumerate(sub3):
                if not block_sorted(r3, blocks3):
                    continue
                u0123 = u012 | r3
                if u0123.bit_count() < 4:
                    continue
                blocks4 = split_blocks(blocks3, r3)
                u03 = r0 | r3
                u13 = r1 | r3
                u23 = r2 | r3
                u013 = u01 | r3
                u023 = u02 | r3
                u123 = u12 | r3
                sub4 = [
                    m
                    for m in sub3[idx3:]
                    if 1 <= (m & r3).bit_count() <= s
                    and (m | u0123).bit_count() >= 8
                    and (m | u03).bit_count() <= 9
                    and (m | u13).bit_count() <= 9
                    and (m | u23).bit_count() <= 9
                    and (m | u013) != 4095
                    and (m | u023) != 4095
                    and (m | u123) != 4095
                ]
                for idx4, r4 in enumerate(sub4):
                    if not block_sorted(r4, blocks4):
                        continue
                    blocks5 = split_blocks(blocks4, r4)
                    u_all4 = u0123 | r4
                    need = 4095 ^ u_all4
                    and04 = r0 & r1 & r2 & r3 & r4
                    u04 = r0 | r4
                    u14 = r1 | r4
                    u24 = r2 | r4
                    u34 = r3 | r4
                    u014 = u01 | r4
                    u024 = u02 | r4
                    u034 = u03 | r4
                    u124 = u12 | r4
                    u134 = u13 | r4
                    u234 = u23 | r4
                    for r5 in sub4[idx4:]:
                        if (r5 & need) != need or not (1 <= (r5 & r4).bit_count() <= s) or (r5 & and04) != 0:
                            continue
                        if not block_sorted(r5, blocks5):
                            continue
                        if (
                            (r5 | u04).bit_count() > 9
                            or (r5 | u14).bit_count() > 9
                            or (r5 | u24).bit_count() > 9
                            or (r5 | u34).bit_count() > 9
                        ):
                            continue
                        if (
                            (r5 | u014) == 4095
                            or (r5 | u024) == 4095
                            or (r5 | u034) == 4095
                            or (r5 | u124) == 4095
                            or (r5 | u134) == 4095
                            or (r5 | u234) == 4095
                        ):
                            continue
                        cm = [
                            ((r0 >> eb) & 1)
                            | (((r1 >> eb) & 1) << 1)
                            | (((r2 >> eb) & 1) << 2)
                            | (((r3 >> eb) & 1) << 3)
                            | (((r4 >> eb) & 1) << 4)
                            | (((r5 >> eb) & 1) << 5)
                            for eb in range(12)
                        ]
                        k4s = [c.bit_count() for c in cm]
                        ex_lb = 0
                        ok = True
                        for e1 in range(12):
                            k1 = k4s[e1]
                            c1 = cm[e1]
                            for e2 in range(e1 + 1, 12):
                                k2 = k4s[e2]
                                iv = (c1 & cm[e2]).bit_count()
                                if (k1 == 5 or k2 == 5) and iv == 0:
                                    ok = False
                                    break
                                if iv > 1:
                                    if k1 == 1 or k2 == 1:
                                        ok = False
                                        break
                                    ex_lb += iv - 1
                            if not ok or ex_lb > 6:
                                ok = False
                                break
                        if ok:
                            cm.sort(reverse=True)
                            s12_set.add(tuple(cm))

    if not s12_set:
        return []

    perms6 = list(itertools.permutations(range(6)))
    ptab6_np = np.array(
        [[sum(((m >> r) & 1) << p[r] for r in range(6)) for m in range(64)] for p in perms6],
        dtype=np.uint8,
    )
    arr = np.array(sorted(s12_set), dtype=np.uint8)
    mapped = np.sort(ptab6_np[:, arr], axis=2)[:, :, ::-1]
    w_hi = np.zeros((720, len(arr)), dtype=np.uint64)
    w_lo = np.zeros((720, len(arr)), dtype=np.uint64)
    for k in range(6):
        w_hi |= mapped[:, :, k].astype(np.uint64) << np.uint64(6 * (5 - k))
        w_lo |= mapped[:, :, 6 + k].astype(np.uint64) << np.uint64(6 * (5 - k))
    best_p = np.lexsort((w_lo, w_hi), axis=0)[0]
    best_rows = mapped[best_p, np.arange(len(arr))]
    canon = {tuple(int(x) for x in row) for row in best_rows}
    return sorted(canon)


def solve_n4_six_v3_completion(orbits: Optional[Sequence[Tuple[int, ...]]] = None) -> Dict[str, object]:
    """Verify via local-excess bounds + CaDiCaL SAT+CEGAR that every canonical V4 orbit
    at |V|=18, n4=6 has 0 V3 completions."""
    if Solver is None or CardEnc is None:
        raise RuntimeError("pysat is required for SAT+CEGAR verification")
    t0 = time.time()
    if orbits is None:
        orbits = enumerate_n4_six_canonical_v4_orbits()

    unsat_count = 0
    local_excess_pruned = 0
    for col_masks in orbits:
        k4 = [cm.bit_count() for cm in col_masks]
        need_v3 = [5 - k for k in k4]
        cv4_mat = [[(col_masks[a] & col_masks[b]).bit_count() for b in range(12)] for a in range(12)]
        ex_v4 = [sum(max(0, cv4_mat[a][b] - 1) for b in range(12) if b != a) for a in range(12)]
        rem_ex = [k4[a] - 1 - ex_v4[a] for a in range(12)]
        if any(r < 0 for r in rem_ex):
            unsat_count += 1
            local_excess_pruned += 1
            continue

        def var(v: int, e: int) -> int:
            return v * 12 + e + 1

        top = 12 * 12
        cls: List[List[int]] = []
        for v in range(12):
            cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=3, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
        for e in range(12):
            cnf = CardEnc.equals([var(v, e) for v in range(12)], bound=need_v3[e], top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)

        for e1, e2 in itertools.combinations(range(12), 2):
            cv4 = cv4_mat[e1][e2]
            max_extra = min(rem_ex[e1], rem_ex[e2], 4 - max(1, cv4))
            min_iv3 = 1 if cv4 == 0 else 0
            max_iv3 = min(need_v3[e1], need_v3[e2], min_iv3 + max_extra)
            if max_iv3 == 0:
                for v in range(12):
                    cls.append([-var(v, e1), -var(v, e2)])
            else:
                ivs = []
                for v in range(12):
                    top += 1
                    iv = top
                    cls.extend([[-iv, var(v, e1)], [-iv, var(v, e2)], [iv, -var(v, e1), -var(v, e2)]])
                    ivs.append(iv)
                if min_iv3 == 1:
                    cls.append(ivs)
                if max_iv3 < min(need_v3[e1], need_v3[e2]):
                    cnf_ub = CardEnc.atmost(ivs, bound=max_iv3, top_id=top)
                    top = cnf_ub.nv
                    cls.extend(cnf_ub.clauses)

        v4_rmask = [sum(((col_masks[e] >> r) & 1) << e for e in range(12)) for r in range(6)]
        for v in range(12):
            for r1, r2 in itertools.combinations(range(6), 2):
                u2 = v4_rmask[r1] | v4_rmask[r2]
                rem_e = [e for e in range(12) if not ((u2 >> e) & 1)]
                max_hit = len(rem_e) - 3
                if max_hit < 3:
                    cnf_c = CardEnc.atmost([var(v, e) for e in rem_e], bound=max_hit, top_id=top)
                    top = cnf_c.nv
                    cls.extend(cnf_c.clauses)
            for r1, r2, r3 in itertools.combinations(range(6), 3):
                u3 = v4_rmask[r1] | v4_rmask[r2] | v4_rmask[r3]
                rem_e = [e for e in range(12) if not ((u3 >> e) & 1)]
                if len(rem_e) <= 3:
                    cls.append([-var(v, e) for e in rem_e])

        def add_lex(a: Sequence[int], b: Sequence[int]) -> None:
            nonlocal top
            pref: Optional[int] = None
            for k in range(len(a)):
                top += 1
                eq = top
                cls.extend([[-eq, -a[k], b[k]], [-eq, a[k], -b[k]], [eq, a[k], b[k]], [eq, -a[k], -b[k]]])
                if pref is None:
                    cls.append([-a[k], b[k]])
                    pref = eq
                else:
                    cls.append([-pref, -a[k], b[k]])
                    if k + 1 < len(a):
                        top += 1
                        nxt = top
                        cls.extend([[-nxt, pref], [-nxt, eq], [nxt, -pref, -eq]])
                        pref = nxt

        for v in range(11):
            add_lex([var(v, e) for e in range(12)], [var(v + 1, e) for e in range(12)])

        with Solver(name="cadical153", bootstrap_with=cls) as slv:
            while True:
                sat = slv.solve()
                if not sat:
                    unsat_count += 1
                    break
                ms = {lit for lit in slv.get_model() if lit > 0}
                vmask = [sum((1 << e) for e in range(12) if var(v, e) in ms) for v in range(12)] + v4_rmask
                added = 0
                for a, b, c in itertools.combinations(range(18), 3):
                    if (vmask[a] | vmask[b] | vmask[c]).bit_count() > 9:
                        rem_v = [u for u in (a, b, c) if u < 12]
                        fixed_m = 0
                        for u in (a, b, c):
                            if u >= 12:
                                fixed_m |= vmask[u]
                        rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                        avs = []
                        for e in rem_e:
                            top += 1
                            av = top
                            for u in rem_v:
                                slv.add_clause([-av, -var(u, e)])
                            slv.add_clause([av] + [var(u, e) for u in rem_v])
                            avs.append(av)
                        cnf_av = CardEnc.atleast(avs, bound=3, top_id=top)
                        top = cnf_av.nv
                        for cl in cnf_av.clauses:
                            slv.add_clause(cl)
                        added += 1
                if added == 0:
                    for a, b, c, d in itertools.combinations(range(18), 4):
                        if (vmask[a] | vmask[b] | vmask[c] | vmask[d]) == 4095:
                            rem_v = [u for u in (a, b, c, d) if u < 12]
                            fixed_m = 0
                            for u in (a, b, c, d):
                                if u >= 12:
                                    fixed_m |= vmask[u]
                            rem_e = [e for e in range(12) if not ((fixed_m >> e) & 1)]
                            mvars = []
                            for e in rem_e:
                                top += 1
                                mv = top
                                for u in rem_v:
                                    slv.add_clause([-mv, -var(u, e)])
                                slv.add_clause([mv] + [var(u, e) for u in rem_v])
                                mvars.append(mv)
                            slv.add_clause(mvars)
                            added += 1
                if added == 0:
                    return {
                        "n4": 6,
                        "orbits_tested": len(orbits),
                        "local_excess_pruned": local_excess_pruned,
                        "unsat_orbits": unsat_count,
                        "unsat": False,
                        "sec": round(time.time() - t0, 3),
                    }

    return {
        "n4": 6,
        "orbits_tested": len(orbits),
        "local_excess_pruned": local_excess_pruned,
        "unsat_orbits": unsat_count,
        "unsat": unsat_count == len(orbits),
        "sec": round(time.time() - t0, 3),
    }


def solve_seeded_v18_sat(n4: int, conflict_budget_per_orbit: int = 300000) -> Dict[str, object]:
    """Verify |V|=18 profile n4 in {10, 11, 12} via stabilizer-seeded CaDiCaL SAT+CEGAR."""
    if Solver is None or CardEnc is None:
        raise RuntimeError("pysat is required for SAT+CEGAR verification")
    t0 = time.time()
    v_tot = 18
    n2 = n4 - 6
    n3 = 24 - 2 * n4
    f_dual = 2 * n2
    f_free = 12 - f_dual

    reps: List[List[int]] = []
    for t in range(0, min(4, n2) + 1):
        if 4 - t <= f_free:
            reps.append([2 * i for i in range(t)] + [f_dual + j for j in range(4 - t)])

    all_unsat = True
    orbit_reports: List[Dict[str, object]] = []

    for rep_edges in reps:
        t_max = sum(1 for e in rep_edges if e < f_dual)
        if n4 * t_max < 2 * f_dual:
            orbit_reports.append({"t_max": t_max, "status": "PRUNED_AVG_DUAL", "rounds": 0, "sec": 0.0})
            continue

        def var(v: int, e: int) -> int:
            return v * 12 + e + 1

        top = v_tot * 12
        cls: List[List[int]] = []
        for i in range(n2):
            for e in range(12):
                cls.append([var(i, e)] if e in (2 * i, 2 * i + 1) else [-var(i, e)])
            for v in range(n2, v_tot):
                cls.append([-var(v, 2 * i), -var(v, 2 * i + 1)])

        v0 = n2 + n3
        for e in range(12):
            cls.append([var(v0, e)] if e in rep_edges else [-var(v0, e)])
        for v in range(v0 + 1, v_tot):
            if t_max < 4 and f_dual > t_max:
                cnf_d = CardEnc.atmost([var(v, e) for e in range(f_dual)], bound=t_max, top_id=top)
                top = cnf_d.nv
                cls.extend(cnf_d.clauses)

        for v in range(n2, n2 + n3):
            cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=3, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
        for v in range(v0 + 1, v_tot):
            cnf = CardEnc.equals([var(v, e) for e in range(12)], bound=4, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)

        for e in range(12):
            need = 4 if e < f_dual else 5
            cnf = CardEnc.equals([var(v, e) for v in range(n2, v_tot)], bound=need, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
            lo_k4 = 2 if e < f_dual else 1
            cnf2 = CardEnc.atleast([var(v, e) for v in range(n2 + n3, v_tot)], bound=lo_k4, top_id=top)
            top = cnf2.nv
            cls.extend(cnf2.clauses)

        ge2_pair: Dict[Tuple[int, int], int] = {}
        for e1, e2 in itertools.combinations(range(12), 2):
            if e1 < f_dual and (e1 // 2 == e2 // 2):
                continue
            ivs = []
            for v in range(n2, v_tot):
                top += 1
                iv = top
                cls.extend([[-iv, var(v, e1)], [-iv, var(v, e2)], [iv, -var(v, e1), -var(v, e2)]])
                ivs.append(iv)
            cls.append(ivs)
            cnf = CardEnc.atmost(ivs, bound=4, top_id=top)
            top = cnf.nv
            cls.extend(cnf.clauses)
            top += 1
            g2 = top
            cnf_ge2 = CardEnc.atleast(ivs, bound=2, top_id=top)
            top = cnf_ge2.nv
            for cl in cnf_ge2.clauses:
                cls.append([-g2] + cl)
            cnf_le1 = CardEnc.atmost(ivs, bound=1, top_id=top)
            top = cnf_le1.nv
            for cl in cnf_le1.clauses:
                cls.append([g2] + cl)
            ge2_pair[(e1, e2)] = g2
            ge2_pair[(e2, e1)] = g2

        for e_a in range(f_dual):
            non_sib = [c_edge for c_edge in range(12) if not (c_edge < f_dual and (c_edge // 2 == e_a // 2))]
            for v in range(n2, n2 + n3):
                for c_edge in non_sib:
                    cls.append([-var(v, e_a), -var(v, c_edge), -ge2_pair[(e_a, c_edge)]])
            for v in range(n2 + n3, v_tot):
                mc_list = []
                for c_edge in non_sib:
                    top += 1
                    mc = top
                    cls.append([mc, -var(v, e_a), -var(v, c_edge), -ge2_pair[(e_a, c_edge)]])
                    mc_list.append(mc)
                cnf = CardEnc.atmost(mc_list, bound=1, top_id=top)
                top = cnf.nv
                cls.extend(cnf.clauses)

        for u, v in itertools.combinations(range(n2 + n3, v_tot), 2):
            co = []
            for e in range(12):
                top += 1
                cv = top
                cls.extend([[-cv, var(u, e)], [-cv, var(v, e)], [cv, -var(u, e), -var(v, e)]])
                co.append(cv)
            cls.append(co)
            if f_dual > 0:
                cnf_le2 = CardEnc.atmost(co, bound=2, top_id=top)
                top = cnf_le2.nv
                if f_free < 3:
                    cls.extend(cnf_le2.clauses)
                else:
                    top += 1
                    any_dual = top
                    for e in range(f_dual):
                        cls.append([any_dual, -co[e]])
                    for c_cl in cnf_le2.clauses:
                        cls.append([-any_dual] + c_cl)

        def add_lex(a: Sequence[int], b: Sequence[int]) -> None:
            nonlocal top
            pref: Optional[int] = None
            for k in range(len(a)):
                top += 1
                eq = top
                cls.extend([[-eq, -a[k], b[k]], [-eq, a[k], -b[k]], [eq, a[k], b[k]], [eq, -a[k], -b[k]]])
                if pref is None:
                    cls.append([-a[k], b[k]])
                    pref = eq
                else:
                    cls.append([-pref, -a[k], b[k]])
                    if k + 1 < len(a):
                        top += 1
                        nxt = top
                        cls.extend([[-nxt, pref], [-nxt, eq], [nxt, -pref, -eq]])
                        pref = nxt

        for v in range(n2, n2 + n3 - 1):
            add_lex([var(v, e) for e in range(12)], [var(v + 1, e) for e in range(12)])
        for v in range(v0 + 1, v_tot - 1):
            add_lex([var(v, e) for e in range(12)], [var(v + 1, e) for e in range(12)])
        for i in range(t_max - 1):
            col_a = [var(v, 2 * i) for v in range(n2, v_tot)] + [var(v, 2 * i + 1) for v in range(n2, v_tot)]
            col_b = [var(v, 2 * (i + 1)) for v in range(n2, v_tot)] + [var(v, 2 * (i + 1) + 1) for v in range(n2, v_tot)]
            add_lex(col_a, col_b)
        for i in range(t_max, n2):
            add_lex([var(v, 2 * i) for v in range(n2, v_tot)], [var(v, 2 * i + 1) for v in range(n2, v_tot)])
        for i in range(t_max, n2 - 1):
            add_lex([var(v, 2 * i) for v in range(n2, v_tot)], [var(v, 2 * (i + 1)) for v in range(n2, v_tot)])
        f_in = 4 - t_max
        for e in range(f_dual, f_dual + f_in - 1):
            add_lex([var(v, e) for v in range(n2, v_tot)], [var(v, e + 1) for v in range(n2, v_tot)])
        for e in range(f_dual + f_in, 11):
            add_lex([var(v, e) for v in range(n2, v_tot)], [var(v, e + 1) for v in range(n2, v_tot)])

        t_rep = time.time()
        rounds = 0
        st_str = "UNKNOWN"
        with Solver(name="cadical153", bootstrap_with=cls) as slv:
            while True:
                slv.conf_budget(conflict_budget_per_orbit)
                sat = slv.solve_limited()
                if sat is False:
                    st_str = "UNSAT"
                    break
                if sat is None:
                    st_str = "CONF_BUDGET"
                    all_unsat = False
                    break
                rounds += 1
                ms = {lit for lit in slv.get_model() if lit > 0}
                vmask = [sum((1 << e) for e in range(12) if var(v, e) in ms) for v in range(v_tot)]
                added = 0
                for a, b, c in itertools.combinations(range(v_tot), 3):
                    if (vmask[a] | vmask[b] | vmask[c]).bit_count() > 9:
                        avs = []
                        for e in range(12):
                            top += 1
                            av = top
                            slv.add_clause([-av, -var(a, e)])
                            slv.add_clause([-av, -var(b, e)])
                            slv.add_clause([-av, -var(c, e)])
                            slv.add_clause([av, var(a, e), var(b, e), var(c, e)])
                            avs.append(av)
                        cnf_av = CardEnc.atleast(avs, bound=3, top_id=top)
                        top = cnf_av.nv
                        for cl in cnf_av.clauses:
                            slv.add_clause(cl)
                        added += 1
                if added == 0:
                    for a, b, c, d in itertools.combinations(range(v_tot), 4):
                        if (vmask[a] | vmask[b] | vmask[c] | vmask[d]) == 4095:
                            mvars = []
                            for e in range(12):
                                top += 1
                                mv = top
                                for u in (a, b, c, d):
                                    slv.add_clause([-mv, -var(u, e)])
                                slv.add_clause([mv, var(a, e), var(b, e), var(c, e), var(d, e)])
                                mvars.append(mv)
                            slv.add_clause(mvars)
                            added += 1
                if added == 0:
                    st_str = "SAT_WITNESS"
                    all_unsat = False
                    break
        orbit_reports.append({
            "t_max": t_max,
            "status": st_str,
            "rounds": rounds,
            "sec": round(time.time() - t_rep, 3),
        })

    return {
        "n4": n4,
        "n2": n2,
        "n3": n3,
        "unsat": all_unsat,
        "orbits": orbit_reports,
        "sec": round(time.time() - t0, 3),
    }


def build_v18_summary_report(
    verify_sat: bool = False,
    run_triangle_cpsat: bool = False,
) -> Dict[str, object]:
    """Run full Diophantine, Mantel, optional triangle CP-SAT, and optional SAT narrowing."""
    part_stats = count_general_degree_partitions(18, 60, 12)
    all_15_21 = enumerate_diophantine_profiles(15, 21, enforce_structural=False)
    surv_15_18 = enumerate_diophantine_profiles(15, 18, enforce_structural=True)
    v18_profiles = enumerate_diophantine_profiles(18, 18, enforce_structural=True)

    profile_summaries = []
    eliminated_n4: List[int] = []
    open_n4: List[int] = []

    for prof in v18_profiles:
        m_res = prune_v18_k4_multisets(prof.n4, run_triangle_cpsat=run_triangle_cpsat)
        closed_form_unsat = m_res["universal_mantel_survivors"] == 0
        sat_res: Optional[Dict[str, object]] = None
        if verify_sat:
            if prof.n4 in (10, 11, 12):
                sat_res = solve_seeded_v18_sat(prof.n4)
            elif prof.n4 == 6:
                sat_res = solve_n4_six_v3_completion()
        is_eliminated = closed_form_unsat or bool(sat_res and sat_res.get("unsat"))
        if is_eliminated:
            eliminated_n4.append(prof.n4)
        else:
            open_n4.append(prof.n4)

        profile_summaries.append({
            "vertex_count": prof.vertex_count,
            "n2": prof.n2,
            "n3": prof.n3,
            "n4": prof.n4,
            "f_dual": prof.dual_star_edges,
            "f_free": prof.v2_free_edges,
            "P_V": prof.pair_incidence_v,
            "E2": prof.unordered_pair_excess,
            "T_V": prof.triple_incidence_v,
            "Q_V": prof.quad_incidence_v,
            "v4_cols": prof.valid_v4_columns,
            "v3_cols": prof.valid_v3_columns,
            "multiset_pruning": m_res,
            "closed_form_mantel_eliminated": closed_form_unsat,
            "sat_verification": sat_res,
            "status": "ELIMINATED_UNSAT" if is_eliminated else "SURVIVING_CANDIDATE",
        })

    return {
        "problem": "Erdos #21 (f(5) = 13, |F| = 12, k = 5)",
        "v18_general_partition_reduction": part_stats,
        "total_diophantine_profiles_15_to_21": len(all_15_21),
        "profiles_15_to_18_after_v19_unsat": len(surv_15_18),
        "v18_initial_profiles": len(v18_profiles),
        "v18_eliminated_n4": eliminated_n4,
        "v18_surviving_n4": open_n4,
        "remaining_profiles_15_to_18": (len(surv_15_18) - len(eliminated_n4)),
        "v18_profiles": profile_summaries,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Erdos #21 |V|=18 degree-profile pruner")
    parser.add_argument(
        "--verify-sat",
        action="store_true",
        help="Run exact CaDiCaL SAT+CEGAR verification on n4 in {6, 10, 11, 12}",
    )
    parser.add_argument(
        "--verify-triangle-cpsat",
        action="store_true",
        help="Run OR-Tools CP-SAT intersection-matrix triangle checks on surviving multisets",
    )
    parser.add_argument("--json-out", type=str, default="", help="Optional output JSON path")
    args = parser.parse_args(argv)

    report = build_v18_summary_report(
        verify_sat=args.verify_sat,
        run_triangle_cpsat=args.verify_triangle_cpsat,
    )
    rendered = json.dumps(report, indent=2)
    if chr(36) in rendered:
        raise AssertionError("Currency symbol hygiene violation detected")
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as handle:
            handle.write(rendered + "\n")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
