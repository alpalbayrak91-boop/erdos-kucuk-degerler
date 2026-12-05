#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent zero-dependency LRAT verifier, 2-bootstrap grid simulator, and CNF builder.

Paket: STRAT-B8ED553457 | Konu: KONU-4-ONCU-ARGE-VITRIN | Hesap: taylanyaylan78
Author: Alp Albayrak (Independent researcher, ORCID 0009-0008-9737-4477)
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib
from typing import Any, Dict, List, Optional, Sequence, Tuple


PACKAGE_CODE = "STRAT-B8ED553457"


def grid_neighbors(rows: int, cols: int) -> Tuple[int, List[List[int]]]:
    nv = rows * cols
    nbrs: List[List[int]] = [[] for _ in range(nv)]
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols:
                    nbrs[u].append(nr * cols + nc)
    return nv, nbrs


def sim_bitmask(rows: int, cols: int, seeds: Sequence[Sequence[int]]) -> Tuple[Optional[int], int]:
    nv, nbrs = grid_neighbors(rows, cols)
    adj = [0] * nv
    for u, ns in enumerate(nbrs):
        m = 0
        for w in ns:
            m |= 1 << w
        adj[u] = m
    full = (1 << nv) - 1
    mask = 0
    t = 0
    idx = 0
    while mask != full and t < 5 * (rows + cols):
        t += 1
        nm = mask
        for v in range(nv):
            if not (mask & (1 << v)):
                if (mask & adj[v]).bit_count() >= 2:
                    nm |= 1 << v
        mask = nm
        if mask == full:
            return t, idx
        while idx < len(seeds):
            r, c = int(seeds[idx][0]), int(seeds[idx][1])
            idx += 1
            bit = 1 << (r * cols + c)
            if not (mask & bit):
                mask |= bit
                break
        if mask == full:
            return t, idx
    return (t if mask == full else None), idx


def sim_2d_array(rows: int, cols: int, seeds: Sequence[Sequence[int]]) -> Tuple[Optional[int], int]:
    burned = [[False] * cols for _ in range(rows)]
    total = rows * cols
    cnt = 0
    t = 0
    idx = 0
    while cnt < total and t < 5 * (rows + cols):
        t += 1
        to_burn: List[Tuple[int, int]] = []
        for r in range(rows):
            for c in range(cols):
                if not burned[r][c]:
                    nb = (
                        (r > 0 and burned[r - 1][c])
                        + (r + 1 < rows and burned[r + 1][c])
                        + (c > 0 and burned[r][c - 1])
                        + (c + 1 < cols and burned[r][c + 1])
                    )
                    if nb >= 2:
                        to_burn.append((r, c))
        for r, c in to_burn:
            burned[r][c] = True
            cnt += 1
        if cnt == total:
            return t, idx
        while idx < len(seeds):
            sr, sc = int(seeds[idx][0]), int(seeds[idx][1])
            idx += 1
            if not burned[sr][sc]:
                burned[sr][sc] = True
                cnt += 1
                break
        if cnt == total:
            return t, idx
    return (t if cnt == total else None), idx


def build_b2_cnf(rows: int, cols: int, T: int, sym_break: bool = True) -> Tuple[int, List[List[int]]]:
    nv, nbrs = grid_neighbors(rows, cols)

    def bvar(t: int, v: int) -> int:
        return t * nv + v + 1

    def xvar(t: int, v: int) -> int:
        return (T + 1) * nv + (t - 1) * nv + v + 1

    clauses: List[List[int]] = []
    for v in range(nv):
        clauses.append([-bvar(0, v)])

    for t in range(1, T + 1):
        for u in range(nv):
            xu = xvar(t, u)
            for w in range(u + 1, nv):
                clauses.append([-xu, -xvar(t, w)])
        for v in range(nv):
            btv = bvar(t, v)
            bprev = bvar(t - 1, v)
            xtv = xvar(t, v)
            clauses.append([-bprev, btv])
            clauses.append([-xtv, btv])
            ns = nbrs[v]
            for u, w in itertools.combinations(ns, 2):
                clauses.append([-bvar(t - 1, u), -bvar(t - 1, w), btv])
            d = len(ns)
            if d < 2:
                clauses.append([-btv, bprev, xtv])
            else:
                for sub in itertools.combinations(ns, d - 1):
                    clauses.append([-btv, bprev, xtv] + [bvar(t - 1, u) for u in sub])

    for v in range(nv):
        clauses.append([bvar(T, v)])

    if sym_break:
        hr = (rows - 1) // 2
        hc = (cols - 1) // 2
        if rows == cols:
            allowed = {r * cols + c for r in range(hr + 1) for c in range(r, hc + 1)}
        else:
            allowed = {r * cols + c for r in range(hr + 1) for c in range(hc + 1)}
        for v in range(nv):
            if v not in allowed:
                clauses.append([-xvar(1, v)])

    num_vars = (T + 1) * nv + T * nv
    return num_vars, clauses


def cnf_to_dimacs_bytes(num_vars: int, clauses: Sequence[Sequence[int]]) -> bytes:
    lines = [f"p cnf {num_vars} {len(clauses)}\n"]
    for cl in clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0\n")
    return "".join(lines).encode("utf-8")


def verify_lrat_file(cnf_path: pathlib.Path, lrat_path: pathlib.Path) -> Dict[str, Any]:
    db: Dict[int, List[int]] = {}
    cid = 0
    with cnf_path.open("r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s[0] in ("c", "p"):
                continue
            lits = [int(x) for x in s.split() if int(x) != 0]
            cid += 1
            db[cid] = lits
    orig_clauses = cid
    derived_steps = 0
    derived_empty = False

    with lrat_path.open("r", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s or s[0] == "c":
                continue
            toks = s.split()
            step_id = int(toks[0])
            if toks[1] == "d":
                for x in toks[2:]:
                    v = int(x)
                    if v == 0:
                        break
                    db.pop(v, None)
                continue
            idx = 1
            cl: List[int] = []
            while int(toks[idx]) != 0:
                cl.append(int(toks[idx]))
                idx += 1
            idx += 1
            hints: List[int] = []
            while int(toks[idx]) != 0:
                hints.append(int(toks[idx]))
                idx += 1

            assigned = {-lit for lit in cl}
            conflict = False
            for h in hints:
                if h < 0:
                    raise ValueError(f"Unexpected negative RAT hint {h} at line {lineno}")
                hc = db[h]
                unass: List[int] = []
                sat = False
                for lit in hc:
                    if lit in assigned:
                        sat = True
                        break
                    if -lit not in assigned:
                        unass.append(lit)
                if sat:
                    continue
                if len(unass) == 0:
                    conflict = True
                    break
                if len(unass) == 1:
                    assigned.add(unass[0])
                else:
                    raise ValueError(f"Hint {h} not unit at step {step_id} (unassigned={unass})")
            if not conflict:
                raise ValueError(f"Step {step_id} did not reach conflict")
            db[step_id] = cl
            derived_steps += 1
            if len(cl) == 0:
                derived_empty = True
                break

    if not derived_empty:
        raise ValueError("LRAT proof did not derive the empty clause")

    return {
        "verified": True,
        "orig_clauses": orig_clauses,
        "derived_steps": derived_steps,
        "cnf_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
        "lrat_sha256": hashlib.sha256(lrat_path.read_bytes()).hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Independent pure-Python LRAT verifier for b_2 grid proofs")
    parser.add_argument("--cnf", type=pathlib.Path, required=True)
    parser.add_argument("--lrat", type=pathlib.Path, required=True)
    args = parser.parse_args()
    res = verify_lrat_file(args.cnf, args.lrat)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
