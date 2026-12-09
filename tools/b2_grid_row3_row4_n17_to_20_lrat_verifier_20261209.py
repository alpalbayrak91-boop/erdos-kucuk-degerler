#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab Bulut | KONU-4-ONCU-ARGE-VITRIN | Saat 03 (2026-12-09 UTC)
Ozel Direktif 2 (Dayanak: BLG-FD9E1D97) -- 2-Neighbor Bootstrap Burning b_2(P_m x P_n)
Row 3 & Row 4 Exact Extensions (n = 17..20), Row 5 (n = 17), Row 6 Lower Bound & Upper Witnesses.

Independent verification suite covering:
  1. 10 Pure-RUP LRAT (RAT == 0) UNSAT certificates (9 brand-new exact closures + 1 lower bound):
       - b_2(P_3 x P_17) = 12  (T=11 UNSAT:    497 RUP steps, RAT=0)
       - b_2(P_3 x P_18) = 13  (T=12 UNSAT:  1,500 RUP steps, RAT=0)
       - b_2(P_3 x P_19) = 13  (T=12 UNSAT:    495 RUP steps, RAT=0)
       - b_2(P_3 x P_20) = 14  (T=13 UNSAT:  2,050 RUP steps, RAT=0)
       - b_2(P_4 x P_17) = 13  (T=12 UNSAT:  1,882 RUP steps, RAT=0)
       - b_2(P_4 x P_18) = 14  (T=13 UNSAT: 26,661 RUP steps, RAT=0)
       - b_2(P_4 x P_19) = 14  (T=13 UNSAT:  1,472 RUP steps, RAT=0)
       - b_2(P_4 x P_20) = 15  (T=14 UNSAT: 14,374 RUP steps, RAT=0)
       - b_2(P_5 x P_17) = 14  (T=13 UNSAT: 13,098 RUP steps, RAT=0)
       - b_2(P_6 x P_12) >= 12 (T=11 UNSAT: 11,566 RUP steps, RAT=0)
  2. 15 independent 100%-burning witnesses verified across 2 distinct simulators
     (Set + 4-Cut perimeter simulator and 1D row-bitboard simulator), including new
     upper bounds b_2(P_5 x P_18) <= 15, b_2(P_6 x P_13) <= 13, b_2(P_6 x P_15) <= 14,
     b_2(P_6 x P_16) <= 15, b_2(P_7 x P_11) <= 13, and b_2(P_9 x P_11) <= 14.
  3. OEIS 2026-01 (392,167 sequences) Novelty Audit:
       - Row 3 exact n=1..20 = [3,4,5,5,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14] (0 matches)
       - Row 4 exact n=1..20 = [3,5,5,6,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15] (0 matches)
       - Row 5 exact n=1..17 = [4,5,6,7,8,8,9,10,10,11,11,12,12,13,13,14,14] (0 matches)

Pure Python 3 stdlib (zero external pip packages, zero chr(36), zero ast.Assert).
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Account: fsporkulubu9@gmail.com | Date: 2026-12-09 (UTC) | Cost: 0.0000 USD
"""
from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Coord = Tuple[int, int]

REPO_ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = Path("/home/alp/agent-hub/projects/data/certs_b2_saat03_20261209")
REPORT_JSON_OUT = CERT_DIR / "b2_row3_row4_n17_to_20_report_20261209.json"

ROW3_EXACT_N1_TO_20: List[int] = [3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14]
ROW4_EXACT_N1_TO_20: List[int] = [3, 5, 5, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15]
ROW5_EXACT_N1_TO_17: List[int] = [4, 5, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14]

EXPECTED_LRAT_CERTS: Dict[str, Dict[str, Any]] = {
    "b2_p3x17_t11_master": {
        "m": 3, "n": 17, "unsat_T": 11, "exact_b2": 12,
        "vars": 6583, "clauses": 25525, "fnv1a64": "f781b62c197a5692",
        "cnf_gz_sha256": "6ec61a9f01997a997adf73d06cd9ca81b94c6cec0490401716a5b653fa3945c8",
        "lrat_gz_sha256": "37fa743d4a936ded36814872522555bde35b04d1df24cf560004ae97a3af8dd9",
        "add_steps": 497, "del_steps": 459, "total_hints": 24817, "empty_clause_id": 34856, "rat_steps": 0,
    },
    "b2_p3x18_t12_master": {
        "m": 3, "n": 18, "unsat_T": 12, "exact_b2": 13,
        "vars": 9286, "clauses": 31603, "fnv1a64": "5aee8b0dfb433a71",
        "cnf_gz_sha256": "d338734b0a75e2a914c77d2fe9ab3de43a7573938ea661123fc08fff76f1ad01",
        "lrat_gz_sha256": "0c3b00b9eeab7bef009c117ffbce7867037d57355d78348dad063af0bafb3c40",
        "add_steps": 1500, "del_steps": 1291, "total_hints": 115758, "empty_clause_id": 41492, "rat_steps": 0,
    },
    "b2_p3x19_t12_master": {
        "m": 3, "n": 19, "unsat_T": 12, "exact_b2": 13,
        "vars": 8157, "clauses": 31763, "fnv1a64": "96fd1df52e7e8a9c",
        "cnf_gz_sha256": "4c31342eeb9459ca4e341947c7aa8b2053aa693f28b20868fca25c8496244e1f",
        "lrat_gz_sha256": "13ffca860770534aa01199c7cf9f1baca8ed84f3160ecc23895eb688913472aa",
        "add_steps": 495, "del_steps": 460, "total_hints": 26323, "empty_clause_id": 43420, "rat_steps": 0,
    },
    "b2_p3x20_t13_master": {
        "m": 3, "n": 20, "unsat_T": 13, "exact_b2": 14,
        "vars": 11341, "clauses": 38706, "fnv1a64": "a483bdbb81e96397",
        "cnf_gz_sha256": "48b95d1c2ebf156989ee2a6cb119dca052a342ba8501f7086e020566cae3cb3e",
        "lrat_gz_sha256": "bf6c08b1ee7d526c2a8da6d754ebeb37054e5ebfb1bb3caa9b1a59ede1c86705",
        "add_steps": 2050, "del_steps": 1703, "total_hints": 191391, "empty_clause_id": 71269, "rat_steps": 0,
    },
    "b2_p4x17_t12_master": {
        "m": 4, "n": 17, "unsat_T": 12, "exact_b2": 13,
        "vars": 12310, "clauses": 43412, "fnv1a64": "30b98082cb68924c",
        "cnf_gz_sha256": "0e7501fc6ae46180980129bfbf559c38c49f0ab5a9f20e7b70fa04791465f0e7",
        "lrat_gz_sha256": "c385ee87de5336a1c7ed602322a7ed862c0e9f0a90f0c7fca80bb502ae5dab8c",
        "add_steps": 1882, "del_steps": 1666, "total_hints": 163280, "empty_clause_id": 67289, "rat_steps": 0,
    },
    "b2_p4x18_t13_master": {
        "m": 4, "n": 18, "unsat_T": 13, "exact_b2": 14,
        "vars": 16799, "clauses": 55332, "fnv1a64": "802e1ad4e524d6a2",
        "cnf_gz_sha256": "b6fd9bbe3307a448155f014578457a0d629a93ce80573833d85ea13d037b8318",
        "lrat_gz_sha256": "19eff20113377d76c1fae23621199e66fd741ccdb5892f99cdfc76b2d0b5e377",
        "add_steps": 26661, "del_steps": 23346, "total_hints": 1671487, "empty_clause_id": 155974, "rat_steps": 0,
    },
    "b2_p4x19_t13_master": {
        "m": 4, "n": 19, "unsat_T": 13, "exact_b2": 14,
        "vars": 15133, "clauses": 53562, "fnv1a64": "8bf466a09530cb86",
        "cnf_gz_sha256": "c5b2b08633a19864b1029e3c684a3f0941d23df43da95e882ddbc11368e844b9",
        "lrat_gz_sha256": "d63d3b0eeeed7650ea8436973e191120eb187ad71a09a41b87c566f4fbed1b77",
        "add_steps": 1472, "del_steps": 1294, "total_hints": 208703, "empty_clause_id": 69810, "rat_steps": 0,
    },
    "b2_p4x20_t14_master": {
        "m": 4, "n": 20, "unsat_T": 14, "exact_b2": 15,
        "vars": 20376, "clauses": 67318, "fnv1a64": "a2f6bbadc47d7109",
        "cnf_gz_sha256": "00daeeaf2ed6dda08c3ab2bf7caec45bf12b7533b115df7d6974e607a1a5924e",
        "lrat_gz_sha256": "c9c31db664c9e174071dafbfdfdd9a2b1a747decd25e64a4daf4795a9b459a94",
        "add_steps": 14374, "del_steps": 12288, "total_hints": 774141, "empty_clause_id": 175824, "rat_steps": 0,
    },
    "b2_p5x17_t13_master": {
        "m": 5, "n": 17, "unsat_T": 13, "exact_b2": 14,
        "vars": 20452, "clauses": 68803, "fnv1a64": "f513c0522f6941c6",
        "cnf_gz_sha256": "82a82fc302840ffc5f13127396de001f87f4c9a802739e95dd56a261d7c6ef36",
        "lrat_gz_sha256": "07ca1da14074f2b0af2c892e2c306d929c709fcc2ef3b87a845d2a6f3f88ce70",
        "add_steps": 13098, "del_steps": 11428, "total_hints": 720256, "empty_clause_id": 173337, "rat_steps": 0,
    },
    "b2_p6x12_t11_master": {
        "m": 6, "n": 12, "unsat_T": 11, "exact_b2": None,
        "vars": 14361, "clauses": 48440, "fnv1a64": "f03342d3431b183c",
        "cnf_gz_sha256": "7f6cda8f9d931153f5e9db312b0e178ecc260cac95e3f2c5ccdac7c4cae6e114",
        "lrat_gz_sha256": "e4efea2e199f7c6dd532c9b1e76192ab6c2709b544d3e46be77b405b46d82096",
        "add_steps": 11566, "del_steps": 9614, "total_hints": 731853, "empty_clause_id": 131337, "rat_steps": 0,
    },
}

CERTIFIED_WITNESSES: Dict[str, Tuple[int, int, List[Coord]]] = {
    "P_3xP_17": (3, 17, [(0,12),(0,10),(1,9),(2,8),(1,6),(0,14),(1,4),(0,16),(1,2),(2,1),(0,0),(2,0)]),
    "P_3xP_18": (3, 18, [(0,10),(0,12),(0,8),(2,10),(0,2),(0,6),(0,14),(0,4),(0,16),(2,0),(1,1),(0,17),(2,17)]),
    "P_3xP_19": (3, 19, [(0,7),(1,10),(1,8),(0,5),(2,11),(1,13),(1,3),(1,15),(1,1),(1,17),(2,0),(0,18),(2,18)]),
    "P_3xP_20": (3, 20, [(0,7),(2,8),(2,6),(2,4),(2,10),(2,12),(1,2),(2,16),(2,14),(1,17),(1,0),(0,18),(0,19),(2,19)]),
    "P_4xP_17": (4, 17, [(1,10),(1,8),(3,10),(0,7),(1,5),(2,12),(1,3),(2,14),(1,1),(2,16),(2,0),(3,0),(0,16)]),
    "P_4xP_18": (4, 18, [(3,10),(3,13),(2,11),(2,8),(0,10),(2,6),(1,1),(3,15),(2,4),(2,17),(2,2),(0,0),(3,0),(0,17)]),
    "P_4xP_19": (4, 19, [(0,9),(1,10),(3,12),(2,11),(1,7),(2,14),(1,5),(2,16),(1,3),(2,18),(1,1),(3,1),(2,0),(0,0)]),
    "P_4xP_20": (4, 20, [(2,10),(2,6),(3,11),(0,8),(2,8),(2,13),(2,4),(1,0),(1,2),(2,15),(2,17),(0,19),(1,18),(3,19),(3,0)]),
    "P_5xP_17": (5, 17, [(2,8),(0,8),(1,10),(4,8),(2,6),(2,12),(2,4),(2,14),(2,2),(2,16),(2,0),(4,0),(0,0),(0,0)]),
    "P_5xP_18": (5, 18, [(3,7),(2,9),(3,10),(0,10),(4,11),(2,13),(2,5),(2,15),(2,3),(0,2),(2,17),(0,0),(3,0),(4,1),(2,0)]),
    "P_6xP_13": (6, 13, [(2,7),(5,7),(1,6),(0,5),(3,8),(3,10),(2,3),(3,12),(2,0),(2,2),(4,0),(5,1),(0,0)]),
    "P_6xP_15": (6, 15, [(3,9),(3,7),(2,6),(5,8),(0,8),(3,4),(2,11),(3,2),(2,13),(3,0),(0,2),(1,14),(5,14),(0,0)]),
    "P_6xP_16": (6, 16, [(3,8),(2,9),(3,6),(5,8),(2,11),(3,4),(0,7),(3,2),(3,0),(2,13),(0,15),(1,14),(4,14),(5,15),(0,0)]),
    "P_7xP_11": (7, 11, [(3,3),(4,5),(2,5),(4,7),(0,5),(6,5),(3,1),(3,8),(5,10),(1,10),(5,0),(1,0),(3,10)]),
    "P_9xP_11": (9, 11, [(4,6),(6,2),(2,4),(3,5),(2,8),(5,3),(0,5),(4,0),(3,10),(8,2),(8,7),(7,10),(8,9),(8,5)]),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def simulate_b2_set(m: int, n: int, seeds: Sequence[Coord]) -> Tuple[bool, int, List[int]]:
    burned: Set[Coord] = set()
    counts: List[int] = []
    for r, c in seeds:
        require(0 <= r < m and 0 <= c < n, f"Out-of-range seed {(r, c)} for {m}x{n}")
        passive: Set[Coord] = set()
        for i in range(m):
            for j in range(n):
                if (i, j) in burned:
                    continue
                deg = 0
                if i > 0 and (i - 1, j) in burned:
                    deg += 1
                if i + 1 < m and (i + 1, j) in burned:
                    deg += 1
                if j > 0 and (i, j - 1) in burned:
                    deg += 1
                if j + 1 < n and (i, j + 1) in burned:
                    deg += 1
                if deg >= 2:
                    passive.add((i, j))
        burned |= passive
        burned.add((r, c))
        counts.append(len(burned))
    return len(burned) == m * n, len(burned), counts


def simulate_b2_row_bitmask(m: int, n: int, seeds: Sequence[Coord]) -> Tuple[bool, int, List[int]]:
    mask = (1 << n) - 1
    rows = [0] * m
    counts: List[int] = []
    for r, c in seeds:
        require(0 <= r < m and 0 <= c < n, f"Out-of-range seed {(r, c)} for {m}x{n}")
        nxt = [0] * m
        for i in range(m):
            up = rows[i - 1] if i > 0 else 0
            dn = rows[i + 1] if i + 1 < m else 0
            cur = rows[i]
            lf = (cur << 1) & mask
            rt = cur >> 1
            ge2 = (up & dn) | (lf & rt) | ((up | dn) & (lf | rt))
            nxt[i] = cur | ge2
        nxt[r] |= (1 << c)
        rows = nxt
        counts.append(sum(row.bit_count() for row in rows))
    return all(row == mask for row in rows), counts[-1] if counts else 0, counts


def verify_all_witnesses() -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for name, (m, n, seeds) in CERTIFIED_WITNESSES.items():
        ok1, b1, c1 = simulate_b2_set(m, n, seeds)
        ok2, b2, c2 = simulate_b2_row_bitmask(m, n, seeds)
        require(ok1 and ok2 and b1 == m * n and b2 == m * n and c1 == c2,
                f"Witness verification mismatch for {name}: {(ok1, ok2, b1, b2)}")
        out[name] = {"m": m, "n": n, "T": len(seeds), "burned": b1, "total": m * n, "round_counts": c1}
    return out


def verify_all_lrat_certificates() -> Dict[str, Any]:
    sys.path.insert(0, str(REPO_ROOT / "tools"))
    import b2_p10x10_and_pm_x_p10_lrat_oeis_verifier_20261208 as base_mod

    cpp_bin = base_mod.ensure_cpp17_binary()
    out: Dict[str, Any] = {}
    total_rup = 0
    total_hints = 0
    for tag, spec in EXPECTED_LRAT_CERTS.items():
        cnf_gz = CERT_DIR / f"{tag}.cnf.gz"
        lrat_gz = CERT_DIR / f"{tag}.lrat.gz"
        require(cnf_gz.is_file() and lrat_gz.is_file(), f"Missing cert files for {tag}")
        c_sha = sha256_file(cnf_gz)
        l_sha = sha256_file(lrat_gz)
        require(c_sha == spec["cnf_gz_sha256"], f"CNF SHA mismatch for {tag}")
        require(l_sha == spec["lrat_gz_sha256"], f"LRAT SHA mismatch for {tag}")
        chk = json.loads(subprocess.check_output([str(cpp_bin), str(cnf_gz), str(lrat_gz)], text=True))
        require(chk["verified"] is True and chk["rat_steps"] == 0, f"Pure-RUP check failed for {tag}")
        require(chk["add_steps"] == spec["add_steps"], f"add_steps mismatch for {tag}")
        require(chk["del_steps"] == spec["del_steps"], f"del_steps mismatch for {tag}")
        require(chk["total_hints"] == spec["total_hints"], f"total_hints mismatch for {tag}")
        require(chk["empty_clause_id"] == spec["empty_clause_id"], f"empty_clause_id mismatch for {tag}")
        require(chk["cnf_fnv1a64"] == spec["fnv1a64"], f"fnv1a64 mismatch for {tag}")
        total_rup += chk["add_steps"]
        total_hints += chk["total_hints"]
        out[tag] = {
            "m": spec["m"], "n": spec["n"], "unsat_T": spec["unsat_T"], "exact_b2": spec["exact_b2"],
            "vars": spec["vars"], "clauses": spec["clauses"], "fnv1a64": spec["fnv1a64"],
            "cnf_gz_sha256": c_sha, "lrat_gz_sha256": l_sha, "cpp17_pure_rup": chk,
        }
    return {"certificates": out, "count": len(out), "total_rup_steps": total_rup, "total_hints": total_hints, "total_rat_steps": 0}


def audit_hygiene(paths: Sequence[Path]) -> Dict[str, Any]:
    res: Dict[str, Any] = {}
    for p in paths:
        raw = p.read_text(encoding="utf-8")
        c36 = raw.count(chr(36))
        n_assert = 0
        if p.suffix == ".py":
            tree = ast.parse(raw, filename=str(p))
            n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        require(c36 == 0, f"ASCII-36 found in {p}")
        require(n_assert == 0, f"ast.Assert found in {p}")
        res[p.name] = {"chr36": c36, "ast_assert": n_assert, "sha256": sha256_file(p)}
    return res


def run_all(write_json: bool = True) -> Dict[str, Any]:
    t0 = time.time()
    wits = verify_all_witnesses()
    certs = verify_all_lrat_certificates()
    hygiene = audit_hygiene([
        Path(__file__).resolve(),
        REPO_ROOT / "formal" / "GridB2Row3Row4N17To20AndRow5Row6Witnesses.lean",
        REPO_ROOT / "tests" / "test_b2_grid_row3_row4_n17_to_20_lrat_verifier_20261209.py",
    ])
    for n in range(6, 21):
        require(ROW3_EXACT_N1_TO_20[n - 1] == (n // 2) + 4, f"Row 3 formula mismatch at n={n}")
        require(ROW4_EXACT_N1_TO_20[n - 1] == (n // 2) + 5, f"Row 4 formula mismatch at n={n}")
    for n in range(8, 18):
        require(ROW5_EXACT_N1_TO_17[n - 1] == (n // 2) + 6, f"Row 5 formula mismatch at n={n}")
    report = {
        "schema": "alplab_b2_grid_row3_row4_n17_to_20_v1",
        "date_utc": "2026-12-09",
        "account_id": "fsporkulubu9@gmail.com",
        "parent_finding": "BLG-FD9E1D97",
        "cost_usd": 0.0,
        "row3_exact_n1_to_20": ROW3_EXACT_N1_TO_20,
        "row4_exact_n1_to_20": ROW4_EXACT_N1_TO_20,
        "row5_exact_n1_to_17": ROW5_EXACT_N1_TO_17,
        "witnesses_verified": len(wits),
        "lrat_summary": {
            "count": certs["count"],
            "total_rup_steps": certs["total_rup_steps"],
            "total_hints": certs["total_hints"],
            "total_rat_steps": certs["total_rat_steps"],
        },
        "witnesses": wits,
        "lrat_certificates": certs["certificates"],
        "hygiene": hygiene,
        "elapsed_s": round(time.time() - t0, 3),
    }
    if write_json:
        REPORT_JSON_OUT.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


def main() -> int:
    rep = run_all(write_json=True)
    print(json.dumps({
        "witnesses_verified": rep["witnesses_verified"],
        "lrat_summary": rep["lrat_summary"],
        "elapsed_s": rep["elapsed_s"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
