#!/usr/bin/env python3
"""AlpLab KONU-4-ONCU-ARGE-VITRIN | GOREV-O4-EXACT-B2-CLOSE-20261212 | Parent: BLG-FD9E1D97
S_9-symmetry-broken DIMACS CNF generator and CaDiCaL + drat-trim Pure-RUP LRAT (RAT=0) builder
for 2-neighbor bootstrap burning on O_4 = KG(9, 4).
Hygiene: stdlib-only, zero ast.Assert (python3 -O safe), zero ASCII-36 bytes.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import subprocess
import time
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

BASE_DIR = Path("/home/alp/agent-hub/projects/b2_o4_20261211")
CERT_DIR = BASE_DIR / "certs"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def build_o4_graph() -> Tuple[List[Tuple[int, int, int, int]], List[int], List[List[int]]]:
    verts = list(itertools.combinations(range(9), 4))
    masks = [sum(1 << x for x in v) for v in verts]
    nv = len(verts)
    nbrs = [[j for j in range(nv) if (masks[i] & masks[j]) == 0] for i in range(nv)]
    return verts, masks, nbrs


def stab_orbits(verts: Sequence[Tuple[int, int, int, int]], part_groups: Sequence[Set[int]]) -> Set[int]:
    seen: Dict[Tuple[int, ...], int] = {}
    for vid, v in enumerate(verts):
        sig = tuple(sum(1 for x in v if x in g) for g in part_groups)
        if sig not in seen:
            seen[sig] = vid
    return set(seen.values())


def add_sinz_amo(clauses: List[List[int]], lits: Sequence[int], next_var: int) -> int:
    m = len(lits)
    s = [next_var + i for i in range(m - 1)]
    next_var += m - 1
    clauses.append([-lits[0], s[0]])
    for i in range(1, m - 1):
        clauses.append([-lits[i], s[i]])
        clauses.append([-s[i - 1], s[i]])
        clauses.append([-lits[i], -s[i - 1]])
    clauses.append([-lits[m - 1], -s[m - 2]])
    return next_var


def build_o4_s9_cnf(T: int) -> Tuple[int, List[List[int]]]:
    verts, _, nbrs = build_o4_graph()
    nv = len(verts)
    r3_map = {
        0: stab_orbits(verts, [{0, 1, 2, 3}, {4, 5, 6, 7, 8}]),
        1: stab_orbits(verts, [{0, 1, 2}, {3}, {4}, {5, 6, 7, 8}]),
        15: stab_orbits(verts, [{0, 1}, {2, 3}, {4, 5}, {6, 7, 8}]),
        55: stab_orbits(verts, [{0}, {1, 2, 3}, {4, 5, 6}, {7, 8}]),
        121: stab_orbits(verts, [{0, 1, 2, 3}, {4, 5, 6, 7}, {8}]),
    }

    def bvar(t: int, v: int) -> int:
        return t * nv + v + 1

    def xvar(t: int, v: int) -> int:
        return (T + 1) * nv + (t - 1) * nv + v + 1

    nxt = (2 * T + 1) * nv + 1
    clauses: List[List[int]] = []
    for v in range(nv):
        clauses.append([-bvar(0, v)])
    for t in range(1, T + 1):
        clauses.append([xvar(t, v) for v in range(nv)])
        nxt = add_sinz_amo(clauses, [xvar(t, v) for v in range(nv)], nxt)
        for v in range(nv):
            btv, bprev, xtv = bvar(t, v), bvar(t - 1, v), xvar(t, v)
            clauses.append([-bprev, btv])
            clauses.append([-xtv, btv])
            ns = nbrs[v]
            for u, w in itertools.combinations(ns, 2):
                clauses.append([-bvar(t - 1, u), -bvar(t - 1, w), btv])
            for sub in itertools.combinations(ns, 4):
                clauses.append([-btv, bprev, xtv] + [bvar(t - 1, u) for u in sub])
    for v in range(nv):
        clauses.append([bvar(T, v)])
    clauses.append([xvar(1, 0)])
    for v in range(1, nv):
        clauses.append([-xvar(1, v)])
    if T >= 2:
        for v in range(nv):
            if v not in r3_map:
                clauses.append([-xvar(2, v)])
    if T >= 3:
        for r2_v, allowed3 in sorted(r3_map.items()):
            for v in range(nv):
                if v not in allowed3:
                    clauses.append([-xvar(2, r2_v), -xvar(3, v)])
    return nxt - 1, clauses


def generate_lrat_suite() -> List[Dict[str, object]]:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    records: List[Dict[str, object]] = []
    for T in (4, 5, 6):
        tag = f"o4_t{T}_s9_monolithic"
        cnf_path = CERT_DIR / f"{tag}.cnf"
        lrat_path = CERT_DIR / f"{tag}.lrat"
        drat_path = Path(f"/tmp/{tag}_gen.drat")
        nvars, clauses = build_o4_s9_cnf(T)
        lines = [f"p cnf {nvars} {len(clauses)}\n"] + [" ".join(map(str, cl)) + " 0\n" for cl in clauses]
        cnf_path.write_text("".join(lines), encoding="utf-8")
        t0 = time.time()
        r1 = subprocess.run(["cadical", "--plain", "--no-binary", str(cnf_path), str(drat_path)], capture_output=True, text=True)
        _require(r1.returncode == 20, f"{tag}: expected UNSAT rc=20, got {r1.returncode}")
        r2 = subprocess.run(["/home/alp/.local/bin/drat-trim", str(cnf_path), str(drat_path), "-L", str(lrat_path)], capture_output=True, text=True)
        drat_path.unlink(missing_ok=True)
        _require(r2.returncode == 0, f"{tag}: drat-trim failed rc={r2.returncode}")
        dt = round(time.time() - t0, 4)
        cnf_sha = hashlib.sha256(cnf_path.read_bytes()).hexdigest()
        lrat_sha = hashlib.sha256(lrat_path.read_bytes()).hexdigest()
        records.append({
            "tag": tag,
            "T_unsat": T,
            "vars": nvars,
            "clauses": len(clauses),
            "solve_sec": dt,
            "cnf_sha256": cnf_sha,
            "lrat_sha256": lrat_sha,
        })
    return records


if __name__ == "__main__":
    recs = generate_lrat_suite()
    print(json.dumps(recs, indent=2))
