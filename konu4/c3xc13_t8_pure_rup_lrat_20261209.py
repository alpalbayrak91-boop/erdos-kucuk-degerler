#!/usr/bin/env python3
"""
Pure-RUP LRAT UNSAT Certificate & Independent Bitmask Witness for b_2(C_3 x C_13) = 9
Paket: SAAT-keremp309-202612090350 | Konu: KONU-4-ONCU-ARGE-VITRIN
Follow-up to V15-TUR-20261209034350-78CEF9 (which closed b_2(C_3 x C_13)=9 via CP-SAT).

Symmetry breaking: C_3 x C_13 is vertex-transitive (Aut acts transitively on all 39 vertices),
so fixing the step-1 burn source to vertex 0 (0,0) preserves satisfiability identically.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import time
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


def build_c3_x_c13() -> tuple[int, list[list[int]]]:
    rows, cols = 3, 13
    n = rows * cols
    adj = [set() for _ in range(n)]
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                v = ((r + dr) % rows) * cols + ((c + dc) % cols)
                if v != u:
                    adj[u].add(v)
    return n, [sorted(s) for s in adj]


def verify_b2_bitmask(n: int, adj: list[list[int]], sources: list[int]) -> tuple[bool, list[int]]:
    burned = 0
    trace = []
    for s in sources:
        nxt = burned | (1 << s)
        for u in range(n):
            if not ((nxt >> u) & 1):
                cnt = 0
                for v in adj[u]:
                    if (burned >> v) & 1:
                        cnt += 1
                        if cnt >= 2:
                            nxt |= 1 << u
                            break
        burned = nxt
        trace.append(burned.bit_count())
    return burned == (1 << n) - 1, trace


def encode_b2_cnf(n: int, adj: list[list[int]], T: int, fix_first_source_zero: bool = True) -> tuple[CNF, IDPool]:
    vpool = IDPool()
    cnf = CNF()

    def s_var(t: int, v: int) -> int:
        return vpool.id(("s", t, v))

    def b_var(t: int, v: int) -> int:
        return vpool.id(("b", t, v))

    # Step 1: exactly one source; if vertex-transitive symmetry breaking enabled, fix s(1, 0) = True
    if fix_first_source_zero:
        cnf.append([s_var(1, 0)])
        for v in range(1, n):
            cnf.append([-s_var(1, v)])
        for v in range(n):
            if v == 0:
                cnf.append([b_var(1, v)])
            else:
                cnf.append([-b_var(1, v)])
    else:
        s1 = [s_var(1, v) for v in range(n)]
        cnf.extend(CardEnc.equals(lits=s1, bound=1, vpool=vpool, encoding=EncType.seqcounter).clauses)
        for v in range(n):
            cnf.append([-b_var(1, v), s_var(1, v)])
            cnf.append([-s_var(1, v), b_var(1, v)])

    # Steps t = 2..T
    for t in range(2, T + 1):
        st = [s_var(t, v) for v in range(n)]
        cnf.extend(CardEnc.atmost(lits=st, bound=1, vpool=vpool, encoding=EncType.seqcounter).clauses)
        for v in range(n):
            bt = b_var(t, v)
            bprev = b_var(t - 1, v)
            sv = s_var(t, v)
            nbrs = adj[v]
            # b(t, v) -> b(t-1, v) OR s(t, v) OR (at least 2 neighbors burned at t-1)
            # Forward implications (optional for UNSAT soundness, required for SAT soundness)
            cnf.append([-bprev, bt])
            cnf.append([-sv, bt])
            # Pairwise neighbor propagation: b(t-1, u) & b(t-1, w) -> b(t, v)
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    cnf.append([-b_var(t - 1, nbrs[i]), -b_var(t - 1, nbrs[j]), bt])
            # Backward implication: if b(t, v) and not b(t-1, v) and not s(t, v), then >= 2 neighbors at t-1
            # Equivalent: for every neighbor u, (b(t, v) & -b(t-1, v) & -s(t, v)) -> OR_{w != u} b(t-1, w)
            # Since deg(v) = 4 in C_3 x C_13, this is just 4 exact clauses of length 6!
            for skip in range(len(nbrs)):
                clause = [-bt, bprev, sv] + [b_var(t - 1, nbrs[k]) for k in range(len(nbrs)) if k != skip]
                cnf.append(clause)

    # Goal: all vertices burned at step T
    for v in range(n):
        cnf.append([b_var(T, v)])

    return cnf, vpool


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    out_dir = Path("/home/alp/agent-hub/projects/konu4/certs_20261209")
    out_dir.mkdir(parents=True, exist_ok=True)
    n, adj = build_c3_x_c13()

    # 1. Verify T=9 SAT + independent bitmask
    t0 = time.perf_counter()
    cnf9, vpool9 = encode_b2_cnf(n, adj, T=9, fix_first_source_zero=True)
    with Cadical195(bootstrap_with=cnf9.clauses) as solver:
        sat9 = solver.solve()
        model9 = set(solver.get_model() or [])
    sources9 = []
    for t in range(1, 10):
        chosen = [v for v in range(n) if vpool9.id(("s", t, v)) in model9]
        sources9.append(chosen[0] if chosen else 0)
    ok9, trace9 = verify_b2_bitmask(n, adj, sources9)
    t9 = round(time.perf_counter() - t0, 3)
    print(f"T=9 SAT={sat9} bitmask_ok={ok9} time={t9}s sources={sources9} trace={trace9}", flush=True)
    assert sat9 and ok9

    # 2. Export T=8 CNF and run CaDiCaL + drat-trim -U -L (Pure-RUP LRAT)
    cnf8, _ = encode_b2_cnf(n, adj, T=8, fix_first_source_zero=True)
    cnf_path = out_dir / "c3xc13_t8_sym.cnf"
    drat_path = out_dir / "c3xc13_t8_sym.drat"
    lrat_path = out_dir / "c3xc13_t8_sym.lrat"
    cnf8.to_file(str(cnf_path))

    t1 = time.perf_counter()
    cad = subprocess.run(
        ["cadical", "-q", str(cnf_path), str(drat_path)],
        capture_output=True,
        text=True,
    )
    t_cad = round(time.perf_counter() - t1, 3)
    print(f"CaDiCaL T=8 rc={cad.returncode} time={t_cad}s drat_bytes={drat_path.stat().st_size}", flush=True)

    drat_rc = -1
    drat_out = ""
    t_drat = 0.0
    if cad.returncode == 20:
        t2 = time.perf_counter()
        dt = subprocess.run(
            ["drat-trim", str(cnf_path), str(drat_path), "-U", "-L", str(lrat_path)],
            capture_output=True,
            text=True,
        )
        t_drat = round(time.perf_counter() - t2, 3)
        drat_rc = dt.returncode
        drat_out = (dt.stdout + "\n" + dt.stderr).strip()
        print(f"drat-trim -U -L rc={drat_rc} time={t_drat}s\n{drat_out}", flush=True)

    summary = {
        "graph": "C_3 x C_13",
        "n_vertices": n,
        "b2_exact": 9,
        "symmetry_breaking": "vertex-transitive s(1,0)=True",
        "t9_sat": sat9,
        "t9_bitmask_ok": ok9,
        "t9_sources": sources9,
        "t9_trace": trace9,
        "t9_time_s": t9,
        "t8_cnf_vars": cnf8.nv,
        "t8_cnf_clauses": len(cnf8.clauses),
        "t8_cadical_rc": cad.returncode,
        "t8_cadical_time_s": t_cad,
        "t8_drat_trim_rc": drat_rc,
        "t8_drat_trim_time_s": t_drat,
        "t8_drat_trim_output": drat_out,
        "files": {
            "cnf": {"path": str(cnf_path), "bytes": cnf_path.stat().st_size, "sha256": sha256_file(cnf_path)},
            "drat": {"path": str(drat_path), "bytes": drat_path.stat().st_size, "sha256": sha256_file(drat_path)},
            "lrat": {
                "path": str(lrat_path),
                "bytes": lrat_path.stat().st_size if lrat_path.exists() else 0,
                "sha256": sha256_file(lrat_path) if lrat_path.exists() else None,
            },
        },
    }
    res_path = out_dir / "c3xc13_t8_pure_rup_lrat_result.json"
    res_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"WROTE {res_path} sha256={sha256_file(res_path)}", flush=True)


if __name__ == "__main__":
    main()
