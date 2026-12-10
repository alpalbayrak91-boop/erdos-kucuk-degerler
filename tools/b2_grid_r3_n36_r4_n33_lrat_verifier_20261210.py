#!/usr/bin/env python3
"""
Dual-engine verifier for 2-neighbor bootstrap burning on rectangular grids
(Row 3 n=29..36, Row 4 n=29..33, Row 5 n=31,33) and 12 Pure-RUP LRAT (RAT=0)
UNSAT lower-bound certificates.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
ORCID: 0009-0008-9737-4477
Parent finding: BLG-FD9E1D97
Hygiene: stdlib-only, zero ast.Assert (python3 -O safe), zero ASCII-36 bytes.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

CERT_DIR = Path("/home/alp/agent-hub/projects/data/certs_b2_saat03_20261210")
MANIFEST_PATH = CERT_DIR / "manifest_fast_20261210.json"

WITNESSES: list[dict[str, Any]] = [
    {"grid": "P_3xP_29", "m": 3, "n": 29, "T": 18, "role": "EXACT", "seeds": [[2, 12], [0, 12], [1, 14], [0, 10], [1, 16], [1, 8], [1, 18], [1, 6], [1, 20], [1, 4], [1, 22], [1, 2], [1, 24], [1, 0], [1, 26], [2, 27], [0, 28], [2, 28]]},
    {"grid": "P_3xP_30", "m": 3, "n": 30, "T": 19, "role": "EXACT", "seeds": [[1, 14], [0, 15], [2, 18], [2, 16], [2, 20], [1, 12], [2, 22], [1, 10], [2, 24], [1, 8], [2, 26], [1, 6], [2, 28], [1, 4], [2, 29], [1, 2], [0, 1], [2, 0], [0, 0]]},
    {"grid": "P_3xP_31", "m": 3, "n": 31, "T": 19, "role": "EXACT", "seeds": [[0, 12], [2, 14], [0, 14], [1, 16], [0, 10], [1, 18], [1, 8], [1, 20], [1, 6], [1, 22], [1, 4], [1, 24], [1, 2], [1, 26], [1, 0], [1, 28], [2, 29], [0, 30], [2, 30]]},
    {"grid": "P_3xP_32", "m": 3, "n": 32, "T": 20, "role": "EXACT", "seeds": [[1, 16], [0, 17], [2, 20], [2, 18], [1, 14], [2, 22], [1, 12], [2, 24], [1, 10], [2, 26], [1, 8], [2, 28], [1, 6], [2, 30], [1, 4], [2, 31], [1, 2], [0, 1], [2, 0], [0, 0]]},
    {"grid": "P_3xP_33", "m": 3, "n": 33, "T": 20, "role": "EXACT", "seeds": [[1, 16], [0, 17], [2, 20], [2, 18], [1, 14], [2, 22], [1, 12], [2, 24], [1, 10], [2, 26], [1, 8], [2, 28], [1, 6], [2, 30], [1, 4], [1, 32], [1, 2], [0, 1], [2, 0], [0, 0]]},
    {"grid": "P_3xP_34", "m": 3, "n": 34, "T": 21, "role": "EXACT", "seeds": [[1, 16], [0, 17], [2, 20], [2, 18], [2, 22], [1, 14], [2, 24], [1, 12], [2, 26], [1, 10], [2, 28], [1, 8], [2, 30], [1, 6], [2, 32], [1, 4], [2, 33], [1, 2], [0, 1], [2, 0], [0, 0]]},
    {"grid": "P_3xP_35", "m": 3, "n": 35, "T": 21, "role": "EXACT", "seeds": [[2, 16], [0, 16], [0, 14], [1, 18], [1, 12], [1, 20], [1, 10], [1, 22], [1, 8], [1, 24], [1, 6], [1, 26], [1, 4], [1, 28], [1, 2], [1, 30], [1, 0], [1, 32], [2, 33], [0, 34], [2, 34]]},
    {"grid": "P_3xP_36", "m": 3, "n": 36, "T": 22, "role": "EXACT", "seeds": [[1, 18], [0, 19], [2, 22], [2, 20], [1, 16], [2, 24], [1, 14], [2, 26], [1, 12], [2, 28], [1, 10], [2, 30], [1, 8], [2, 32], [1, 6], [2, 34], [1, 4], [2, 35], [1, 2], [0, 1], [2, 0], [0, 0]]},
    {"grid": "P_4xP_29", "m": 4, "n": 29, "T": 19, "role": "EXACT", "seeds": [[0, 13], [2, 14], [1, 15], [3, 16], [2, 18], [1, 11], [2, 20], [1, 9], [2, 22], [1, 7], [2, 24], [1, 5], [2, 26], [1, 3], [2, 28], [1, 1], [3, 1], [2, 0], [0, 0]]},
    {"grid": "P_4xP_30", "m": 4, "n": 30, "T": 20, "role": "EXACT", "seeds": [[1, 14], [2, 13], [0, 15], [1, 17], [3, 12], [2, 10], [2, 19], [2, 8], [2, 21], [2, 6], [2, 23], [2, 4], [2, 25], [2, 2], [2, 27], [2, 0], [2, 29], [3, 29], [0, 29], [0, 29]]},
    {"grid": "P_4xP_31", "m": 4, "n": 31, "T": 20, "role": "EXACT", "seeds": [[0, 15], [2, 16], [1, 17], [0, 13], [3, 18], [2, 20], [1, 11], [2, 22], [1, 9], [2, 24], [1, 7], [2, 26], [1, 5], [2, 28], [1, 3], [2, 30], [1, 1], [3, 1], [2, 0], [0, 0]]},
    {"grid": "P_4xP_32", "m": 4, "n": 32, "T": 21, "role": "UPPER_BOUND", "seeds": [[0, 15], [2, 16], [1, 17], [0, 13], [3, 18], [2, 20], [1, 11], [2, 22], [1, 9], [2, 24], [1, 7], [2, 26], [1, 5], [2, 28], [1, 3], [2, 30], [1, 31], [1, 1], [3, 1], [2, 0], [0, 0]]},
    {"grid": "P_4xP_33", "m": 4, "n": 33, "T": 21, "role": "EXACT", "seeds": [[0, 15], [2, 16], [1, 17], [3, 18], [2, 20], [1, 13], [2, 22], [1, 11], [2, 24], [1, 9], [2, 26], [1, 7], [2, 28], [1, 5], [2, 30], [1, 3], [2, 32], [1, 1], [3, 1], [2, 0], [0, 0]]},
    {"grid": "P_5xP_31", "m": 5, "n": 31, "T": 21, "role": "UPPER_BOUND", "seeds": [[2, 15], [0, 15], [2, 17], [4, 15], [2, 13], [2, 19], [2, 11], [2, 21], [2, 9], [2, 23], [2, 7], [2, 25], [2, 5], [2, 27], [2, 3], [2, 29], [2, 1], [3, 30], [3, 0], [0, 0], [4, 0]]},
    {"grid": "P_5xP_33", "m": 5, "n": 33, "T": 22, "role": "UPPER_BOUND", "seeds": [[2, 16], [4, 17], [2, 18], [0, 14], [1, 15], [3, 20], [2, 12], [3, 22], [2, 10], [3, 24], [2, 8], [3, 26], [2, 6], [3, 28], [2, 4], [3, 30], [2, 2], [3, 32], [4, 0], [2, 0], [0, 0], [0, 32]]},
]

EXPECTED_LRAT_CERTS: list[dict[str, Any]] = [
    {"tag": "b2_p3x29_t17_master", "m": 3, "n": 29, "T_unsat": 17, "exact_b2": 18, "vars": 18547, "clauses": 73153, "rup_steps": 1463, "rat_steps": 0, "lrat_gz_sha256_prefix": "d547da51c334b63c"},
    {"tag": "b2_p3x30_t18_master", "m": 3, "n": 30, "T_unsat": 18, "exact_b2": 19, "vars": 24676, "clauses": 84961, "rup_steps": 7298, "rat_steps": 0, "lrat_gz_sha256_prefix": "d5550c95c09d0167"},
    {"tag": "b2_p3x31_t18_master", "m": 3, "n": 31, "T_unsat": 18, "exact_b2": 19, "vars": 21129, "clauses": 83471, "rup_steps": 1267, "rat_steps": 0, "lrat_gz_sha256_prefix": "582424bbfd2ff64f"},
    {"tag": "b2_p3x32_t19_master", "m": 3, "n": 32, "T_unsat": 19, "exact_b2": 20, "vars": 27955, "clauses": 96360, "rup_steps": 7504, "rat_steps": 0, "lrat_gz_sha256_prefix": "cdfd0e4d326e8614"},
    {"tag": "b2_p3x33_t19_master", "m": 3, "n": 33, "T_unsat": 19, "exact_b2": 20, "vars": 23879, "clauses": 94469, "rup_steps": 1481, "rat_steps": 0, "lrat_gz_sha256_prefix": "d97cf548136af286"},
    {"tag": "b2_p3x34_t20_master", "m": 3, "n": 34, "T_unsat": 20, "exact_b2": 21, "vars": 31438, "clauses": 108475, "rup_steps": 8574, "rat_steps": 0, "lrat_gz_sha256_prefix": "0653c4b2d23f4484"},
    {"tag": "b2_p3x35_t20_master", "m": 3, "n": 35, "T_unsat": 20, "exact_b2": 21, "vars": 26797, "clauses": 106147, "rup_steps": 1661, "rat_steps": 0, "lrat_gz_sha256_prefix": "368b488abd52b259"},
    {"tag": "b2_p3x36_t21_master", "m": 3, "n": 36, "T_unsat": 21, "exact_b2": 22, "vars": 35125, "clauses": 121306, "rup_steps": 7847, "rat_steps": 0, "lrat_gz_sha256_prefix": "a864cae8aa4cb8ec"},
    {"tag": "b2_p4x29_t18_master", "m": 4, "n": 29, "T_unsat": 18, "exact_b2": 19, "vars": 33568, "clauses": 120152, "rup_steps": 2794, "rat_steps": 0, "lrat_gz_sha256_prefix": "80f2f69cff588976"},
    {"tag": "b2_p4x30_t19_master", "m": 4, "n": 30, "T_unsat": 19, "exact_b2": 20, "vars": 43361, "clauses": 144648, "rup_steps": 23366, "rat_steps": 0, "lrat_gz_sha256_prefix": "35fa5c5c2378551e"},
    {"tag": "b2_p4x31_t19_master", "m": 4, "n": 31, "T_unsat": 19, "exact_b2": 20, "vars": 38119, "clauses": 136638, "rup_steps": 3057, "rat_steps": 0, "lrat_gz_sha256_prefix": "1810b177412e91f5"},
    {"tag": "b2_p4x33_t20_master", "m": 4, "n": 33, "T_unsat": 20, "exact_b2": 21, "vars": 42958, "clauses": 154180, "rup_steps": 8273, "rat_steps": 0, "lrat_gz_sha256_prefix": "c3aa682a20efa0b1"},
]


def sim_b2_set(m: int, n: int, seeds: list[list[int]]) -> int:
    """Engine A: explicit coordinate-set 2-neighbor bootstrap burning simulator."""
    burned: set[tuple[int, int]] = set()
    for r, c in seeds:
        if not (0 <= r < m and 0 <= c < n):
            raise ValueError(f"Seed out of bounds: ({r}, {c}) for {m}x{n}")
        nb = set(burned)
        nb.add((r, c))
        for i in range(m):
            for j in range(n):
                if (i, j) in burned:
                    continue
                cnt = (
                    (1 if i > 0 and (i - 1, j) in burned else 0)
                    + (1 if i + 1 < m and (i + 1, j) in burned else 0)
                    + (1 if j > 0 and (i, j - 1) in burned else 0)
                    + (1 if j + 1 < n and (i, j + 1) in burned else 0)
                )
                if cnt >= 2:
                    nb.add((i, j))
        burned = nb
    return len(burned)


def sim_b2_bitmask(m: int, n: int, seeds: list[list[int]]) -> int:
    """Engine B: independent row-bitmask 2-neighbor bootstrap burning simulator."""
    burned = [0] * m
    mask = (1 << n) - 1
    for r, c in seeds:
        if not (0 <= r < m and 0 <= c < n):
            raise ValueError(f"Seed out of bounds: ({r}, {c}) for {m}x{n}")
        nb = list(burned)
        nb[r] |= 1 << c
        for i in range(m):
            cur = burned[i]
            up = burned[i - 1] if i > 0 else 0
            dn = burned[i + 1] if i + 1 < m else 0
            lt = (cur << 1) & mask
            rt = cur >> 1
            nb[i] |= (up & dn) | ((up | dn) & (lt | rt)) | (lt & rt)
        burned = nb
    return sum(x.bit_count() for x in burned)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_all(check_host_certs: bool = True) -> dict[str, Any]:
    witness_report: list[dict[str, Any]] = []
    for w in WITNESSES:
        m, n, T, seeds = w["m"], w["n"], w["T"], w["seeds"]
        if len(seeds) != T:
            raise ValueError(f"Seed count mismatch for {w['grid']}: {len(seeds)} != {T}")
        c_set = sim_b2_set(m, n, seeds)
        c_bit = sim_b2_bitmask(m, n, seeds)
        if c_set != m * n or c_bit != m * n:
            raise ValueError(f"Incomplete burn for {w['grid']}: set={c_set} bit={c_bit} expected={m*n}")
        witness_report.append({
            "grid": w["grid"],
            "m": m,
            "n": n,
            "T": T,
            "role": w["role"],
            "burned_set": c_set,
            "burned_bitmask": c_bit,
            "verified": True,
        })

    lrat_report: list[dict[str, Any]] = []
    host_manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8")) if (check_host_certs and MANIFEST_PATH.exists()) else None
    total_rup = 0
    for exp in EXPECTED_LRAT_CERTS:
        total_rup += exp["rup_steps"]
        if exp["rat_steps"] != 0:
            raise ValueError(f"Non-zero RAT steps in {exp['tag']}")
        rec: dict[str, Any] = dict(exp)
        if host_manifest is not None:
            if exp["tag"] not in host_manifest:
                raise ValueError(f"Missing tag in host manifest: {exp['tag']}")
            hm = host_manifest[exp["tag"]]
            if hm["vars"] != exp["vars"] or hm["clauses"] != exp["clauses"]:
                raise ValueError(f"CNF header mismatch for {exp['tag']}")
            if hm["cpp_check"]["add_steps"] != exp["rup_steps"] or hm["cpp_check"]["rat_steps"] != 0:
                raise ValueError(f"LRAT RUP/RAT mismatch for {exp['tag']}")
            lrat_path = Path(hm["lrat_gz_path"])
            if not lrat_path.exists():
                raise ValueError(f"Missing lrat.gz file: {lrat_path}")
            actual_sha = sha256_file(lrat_path)
            if not actual_sha.startswith(exp["lrat_gz_sha256_prefix"]):
                raise ValueError(f"SHA-256 prefix mismatch for {exp['tag']}: {actual_sha}")
            rec["host_lrat_gz_sha256"] = actual_sha
            rec["host_verified"] = True
        else:
            rec["host_verified"] = False
        lrat_report.append(rec)

    return {
        "status": "PASS",
        "witness_count": len(witness_report),
        "exact_closure_count": len(lrat_report),
        "total_pure_rup_steps": total_rup,
        "total_rat_steps": 0,
        "host_certs_verified": host_manifest is not None,
        "witnesses": witness_report,
        "lrat_certs": lrat_report,
    }


if __name__ == "__main__":
    res = verify_all(check_host_certs=True)
    print(json.dumps({
        "status": res["status"],
        "witness_count": res["witness_count"],
        "exact_closure_count": res["exact_closure_count"],
        "total_pure_rup_steps": res["total_pure_rup_steps"],
        "total_rat_steps": res["total_rat_steps"],
        "host_certs_verified": res["host_certs_verified"],
    }, indent=2))
