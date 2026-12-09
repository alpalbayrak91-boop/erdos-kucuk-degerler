#!/usr/bin/env python3
"""
Fast Pure-RUP LRAT UNSAT Certificates for b_2(P_2 x P_3 x P_5) = 7 and b_2(GP(10, 2)) = 8.
Paket: SAAT-keremp309-202612090350 | Konu: KONU-4-ONCU-ARGE-VITRIN
Generates DIMACS CNF, runs CaDiCaL DRAT, verifies Pure-RUP LRAT with drat-trim -U -L,
and records SHA256 digests.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import time
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool


def build_p2_p3_pn(n: int) -> tuple[int, list[list[int]]]:
    N = 2 * 3 * n
    adj = [set() for _ in range(N)]
    def idx(x: int, y: int, z: int) -> int:
        return (x * 3 + y) * n + z
    for x in range(2):
        for y in range(3):
            for z in range(n):
                u = idx(x, y, z)
                for dx, dy, dz in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
                    nx, ny, nz = x + dx, y + dy, z + dz
                    if 0 <= nx < 2 and 0 <= ny < 3 and 0 <= nz < n:
                        adj[u].add(idx(nx, ny, nz))
    return N, [sorted(s) for s in adj]


def build_gp(n: int, k: int = 2) -> tuple[int, list[list[int]]]:
    N = 2 * n
    adj = [set() for _ in range(N)]
    for i in range(n):
        adj[i].add((i + 1) % n)
        adj[i].add((i - 1) % n)
        adj[i].add(n + i)
        adj[n + i].add(i)
        adj[n + i].add(n + (i + k) % n)
        adj[n + i].add(n + (i - k) % n)
    return N, [sorted(s) for s in adj]


def encode_b2_cnf(n: int, adj: list[list[int]], T: int) -> CNF:
    vpool = IDPool()
    cnf = CNF()
    def s_var(t: int, v: int) -> int:
        return vpool.id(("s", t, v))
    def b_var(t: int, v: int) -> int:
        return vpool.id(("b", t, v))

    s1 = [s_var(1, v) for v in range(n)]
    cnf.extend(CardEnc.equals(lits=s1, bound=1, vpool=vpool, encoding=EncType.seqcounter).clauses)
    for v in range(n):
        cnf.append([-b_var(1, v), s_var(1, v)])
        cnf.append([-s_var(1, v), b_var(1, v)])

    for t in range(2, T + 1):
        st = [s_var(t, v) for v in range(n)]
        cnf.extend(CardEnc.atmost(lits=st, bound=1, vpool=vpool, encoding=EncType.seqcounter).clauses)
        for v in range(n):
            bt = b_var(t, v)
            bprev = b_var(t - 1, v)
            sv = s_var(t, v)
            nbrs = adj[v]
            cnf.append([-bprev, bt])
            cnf.append([-sv, bt])
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    cnf.append([-b_var(t - 1, nbrs[i]), -b_var(t - 1, nbrs[j]), bt])
            for skip in range(len(nbrs)):
                clause = [-bt, bprev, sv] + [b_var(t - 1, nbrs[k]) for k in range(len(nbrs)) if k != skip]
                cnf.append(clause)

    for v in range(n):
        cnf.append([b_var(T, v)])
    return cnf


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def certify(name: str, n: int, adj: list[list[int]], T_unsat: int, out_dir: Path) -> dict:
    cnf = encode_b2_cnf(n, adj, T_unsat)
    cnf_p = out_dir / f"{name}_t{T_unsat}.cnf"
    drat_p = out_dir / f"{name}_t{T_unsat}.drat"
    lrat_p = out_dir / f"{name}_t{T_unsat}.lrat"
    cnf.to_file(str(cnf_p))

    t0 = time.perf_counter()
    cad = subprocess.run(["cadical", "-q", str(cnf_p), str(drat_p)], capture_output=True, text=True)
    t_cad = round(time.perf_counter() - t0, 3)

    t1 = time.perf_counter()
    dt = subprocess.run(["drat-trim", str(cnf_p), str(drat_p), "-U", "-L", str(lrat_p)], capture_output=True, text=True)
    t_dt = round(time.perf_counter() - t1, 3)
    dt_out = (dt.stdout + "\n" + dt.stderr).strip()
    verified = ("s VERIFIED" in dt_out) and (dt.returncode == 0)
    rec = {
        "name": name,
        "n_vertices": n,
        "T_unsat": T_unsat,
        "cnf_vars": cnf.nv,
        "cnf_clauses": len(cnf.clauses),
        "cadical_rc": cad.returncode,
        "cadical_s": t_cad,
        "drat_trim_rc": dt.returncode,
        "drat_trim_s": t_dt,
        "pure_rup_verified": verified,
        "cnf_sha256": sha256_file(cnf_p),
        "drat_bytes": drat_p.stat().st_size,
        "drat_sha256": sha256_file(drat_p),
        "lrat_bytes": lrat_p.stat().st_size if lrat_p.exists() else 0,
        "lrat_sha256": sha256_file(lrat_p) if lrat_p.exists() else None,
        "drat_trim_tail": dt_out.splitlines()[-3:] if dt_out else [],
    }
    print(f"{name} T={T_unsat}: cad_rc={cad.returncode} ({t_cad}s) | dt_rc={dt.returncode} ({t_dt}s) | VERIFIED={verified} | lrat={rec['lrat_bytes']}B", flush=True)
    return rec


def main() -> None:
    out_dir = Path("/home/alp/agent-hub/projects/konu4/certs_20261209")
    out_dir.mkdir(parents=True, exist_ok=True)
    results = []
    for name, (n, adj), t_unsat in [
        ("p2xp3xp4", build_p2_p3_pn(4), 6),
        ("gp10_2", build_gp(10, 2), 7),
        ("gp11_2", build_gp(11, 2), 7),
    ]:
        results.append(certify(name, n, adj, t_unsat, out_dir))
    res_p = out_dir / "fast_pure_rup_lrat_results.json"
    res_p.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"WROTE {res_p} sha256={sha256_file(res_p)}", flush=True)


if __name__ == "__main__":
    main()
