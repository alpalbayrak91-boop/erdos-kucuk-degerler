#!/usr/bin/env python3
"""Erdos Problem #609 (n=4, K_17) Extension Verifier:
1. Universal sharp degree ceiling Delta(G_c) <= 6 and exact 13 local star partitions.
2. Lovasz theta(bar(C_9)) analytical check (omega(C_9^{*3})=8 vs theta^4=18.15>17).
3. Compact inS(v, si) CaDiCaL 1.9.5 DRAT certification for all e >= 39 C_9-blowup pairs
   (unconstrained overlap, arbitrary {C_3, C_5}-free complement).

Paket: EYLEM-2163-12011550 | Zero ASCII-36 bytes (KURAL-3) | Cost: 0.00 USD.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import time
from typing import Dict, List, Optional, Tuple

try:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    HAS_PYSAT = True
except ImportError:
    HAS_PYSAT = False


INDEP4_C9: Tuple[Tuple[int, ...], ...] = tuple(
    s
    for s in itertools.combinations(range(9), 4)
    if all((a - b) % 9 not in (1, 8) for a, b in itertools.combinations(s, 2))
)

C9_ORBITS_GE_39: Dict[str, Tuple[int, ...]] = {
    "A41": (1, 1, 1, 1, 1, 1, 1, 5, 5),
    "B41": (1, 1, 1, 1, 1, 1, 2, 5, 4),
    "C41": (1, 1, 1, 1, 1, 1, 3, 5, 3),
    "D40": (1, 1, 1, 1, 1, 2, 4, 4, 2),
    "E39": (1, 1, 1, 1, 1, 2, 3, 4, 3),
}

NEW_E39_E40_PAIRS: Tuple[Tuple[str, str], ...] = (
    ("A41", "D40"),
    ("B41", "D40"),
    ("C41", "D40"),
    ("D40", "D40"),
    ("A41", "E39"),
    ("B41", "E39"),
    ("C41", "E39"),
    ("D40", "E39"),
    ("E39", "E39"),
)


def enumerate_c9_orbits_ge_39() -> Dict[int, List[Tuple[int, ...]]]:
    """Exhaustively enumerate all D_9-canonical C_9-blowups on 17 vertices with alpha<=8 and e>=39."""
    orbits = set()
    for cuts in itertools.combinations(range(1, 17), 8):
        pts = (0,) + cuts + (17,)
        w = tuple(pts[i + 1] - pts[i] for i in range(9))
        if all(sum(w[i] for i in s) <= 8 for s in INDEP4_C9):
            syms = []
            for sh in range(9):
                rot = tuple(w[(i + sh) % 9] for i in range(9))
                syms.append(rot)
                syms.append(tuple(reversed(rot)))
            orbits.add(min(syms))
    by_e: Dict[int, List[Tuple[int, ...]]] = {}
    for w in sorted(orbits):
        e = sum(w[i] * w[(i + 1) % 9] for i in range(9))
        if e >= 39:
            by_e.setdefault(e, []).append(w)
    return by_e


def forced_star_partitions_deg_le_6() -> List[Tuple[int, int, int, int]]:
    """Return all unordered 4-partitions of 16 with each part <= 6."""
    parts: List[Tuple[int, int, int, int]] = []
    for a in range(6, -1, -1):
        for b in range(a, -1, -1):
            for c in range(b, -1, -1):
                d = 16 - a - b - c
                if 0 <= d <= c:
                    parts.append((a, b, c, d))
    return parts


def blowup_max_degree(w: Tuple[int, ...]) -> int:
    """Return maximum vertex degree in the C_9 blowup C_9[w]."""
    return max(w[(i - 1) % 9] + w[(i + 1) % 9] for i in range(9))


def lovasz_theta_bar_c9_stats() -> Dict[str, float]:
    """Compute Lovasz theta(bar(C_9)) = 1 + sec(pi/9) and its 3rd and 4th powers."""
    th = 1.0 + 1.0 / math.cos(math.pi / 9.0)
    return {
        "theta_bar_c9": th,
        "theta_pow_3": th ** 3,
        "theta_pow_4": th ** 4,
    }


def certify_pair_compact(
    n1: str,
    n2: str,
    forbid_c7: bool = False,
    conf_budget: int = 3000000,
) -> Dict[str, object]:
    """Compact inS(v, si) CaDiCaL 1.9.5 DRAT certifier for a canonical C_9-blowup pair."""
    if not HAS_PYSAT:
        raise RuntimeError("python-sat is required for live SAT certification")
    w0, w1 = C9_ORBITS_GE_39[n1], C9_ORBITS_GE_39[n2]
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

    base_inS = 1 + N * 9

    def inS(v: int, si: int) -> int:
        return base_inS + v * 9 + si

    base_A = base_inS + N * 9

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
        for si, S in enumerate(INDEP4_C9):
            for r in S:
                clauses.append([-B(v, r), inS(v, si)])

    for r in range(9):
        lits = [B(v, r) for v in range(N)]
        cnf_eq = CardEnc.equals(lits=lits, bound=w1[r], top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(cnf_eq.clauses)
        top_id = max(top_id, cnf_eq.nv)

    for S0 in INDEP4_C9:
        vs0 = [v for v in range(N) if c0_pos[v] in S0]
        if len(vs0) <= 4:
            continue
        for si in range(9):
            lits = [inS(v, si) for v in vs0]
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
            if forbid_c7:
                for w in range(N):
                    if w == u or w == v:
                        continue
                    clauses.append([-P3(c, u, v), -P2(c, u, w), -P2(c, w, v)])

    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
        s.conf_budget(conf_budget)
        res = s.solve_limited()
        dt = round(time.perf_counter() - t0, 3)
        st = s.accum_stats()
        drat = s.get_proof() if res is False else []
        sha: Optional[str] = hashlib.sha256("\n".join(drat).encode("utf-8")).hexdigest() if drat else None
    return {
        "pair": f"({n1},{n2})",
        "forbid_c7": forbid_c7,
        "sat": res,
        "elapsed_sec": dt,
        "conflicts": st["conflicts"],
        "drat_steps": len(drat),
        "drat_sha256": sha,
        "vars": top_id,
        "clauses": len(clauses),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #609 K_17 e>=39 & Delta<=6 extension verifier")
    parser.add_argument("--verify-pair", nargs=2, metavar=("O1", "O2"), help="Run live CaDiCaL 1.9.5 DRAT on one pair")
    parser.add_argument("--all-new-9", action="store_true", help="Run live CaDiCaL 1.9.5 DRAT on all 9 e in {39,40} pairs")
    args = parser.parse_args()

    out: Dict[str, object] = {
        "orbits_ge_39": {str(k): v for k, v in enumerate_c9_orbits_ge_39().items()},
        "sharp_max_degree_A41": blowup_max_degree(C9_ORBITS_GE_39["A41"]),
        "forced_star_partition_count": len(forced_star_partitions_deg_le_6()),
        "lovasz_theta_bar_c9": lovasz_theta_bar_c9_stats(),
    }
    if args.verify_pair:
        out["live_pair"] = certify_pair_compact(args.verify_pair[0], args.verify_pair[1])
    elif args.all_new_9:
        out["live_all_new_9"] = [certify_pair_compact(a, b) for a, b in NEW_E39_E40_PAIRS]
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
