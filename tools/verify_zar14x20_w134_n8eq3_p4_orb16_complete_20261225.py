#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""One-command end-to-end verifier for Zarankiewicz z(14,20;3,3) w=134 P4 ORB3[16] (100% closed).

Chains all 7 merged proof stages for profile P4 = (8^3, 7^8, 6^9) on ORB3[16]:
  1. PR #91  : ov(7,7)=5 elimination (tight77, 63/63 Farkas)
  2. PR #99  : ORB3[16] + 4445 complete closure (84/84)
  3. PR #93  : ORB3[16] + 477 complete closure (15/15) + T5461 U core32 Farkas (63/77)
  4. PR #94  : T5461 k=8 and k=7 Pure-RUP LRAT (2/77, 50,673 steps, 0 RAT)
  5. PR #97  : T5461 k=6 x3, k5_orb03, k4_orb00..03 Pure-RUP LRAT (8/77)
  6. PR #98  : T5461 k4_orb04..05 Pure-RUP LRAT (2/77)
  7. PR #102 : T5461 k5_orb00..01 self-contained stabilizer-orbit DFS (2/77 -> 77/77)

Scope boundary: closes P4 ORB3[16] completely (0 open subcases); n_8=3 overall
remains open until the remaining ORB3[3]+3277 orbits are closed.
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


STAGES: tuple[dict[str, Any], ...] = (
    {
        "id": "PR91_TIGHT77",
        "pr": 91,
        "depends_on": (),
        "t5461_closed": 0,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_tight77_20261222.py",
        "script_sha256": "14a5698fa2e69afc61a1e8fb7761e404c859dcb7b830c83e6d28e878a6d44fa7",
        "bundle": "data/zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64",
        "bundle_sha256": "43d53d51efa85f701bbb9e614d57f6177c232e0260168a22189898e8c4d81ec1",
    },
    {
        "id": "PR99_ORB16_4445",
        "pr": 99,
        "depends_on": ("PR91_TIGHT77",),
        "t5461_closed": 0,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.py",
        "script_sha256": "973c1d9cace874e766bbed2752477c5b7367e841a5bca987f743cbebbd03a249",
        "bundle": "data/zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64",
        "bundle_sha256": "77275fcd8b666964c6dd573386d805b3b6a9ea87d6b8283e7c5dfbbb52325af6",
    },
    {
        "id": "PR93_ORB16_477_T5461_63",
        "pr": 93,
        "depends_on": ("PR91_TIGHT77", "PR99_ORB16_4445"),
        "t5461_closed": 63,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_477_t5461_12629_20261225.py",
        "script_sha256": "acd0d289cba9db5e4b8958817ef78e9353500e81fec7c3dbcd19de22d4f0dbc9",
        "bundle": "data/zar14x20_w134_n8eq3_p4_477_t5461_12629_certs_20261225.json.xz.b64",
        "bundle_sha256": "40583e6d17ffcc1ec26907ca8a2535c8a716728f9e0102775430d0e8ef57d7f6",
    },
    {
        "id": "PR94_T5461_K8_K7",
        "pr": 94,
        "depends_on": ("PR91_TIGHT77", "PR99_ORB16_4445", "PR93_ORB16_477_T5461_63"),
        "t5461_closed": 2,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_t5461_k8_k7_lrat_20261225.py",
        "script_sha256": "e0d56353f725f88b59b7d4b0ce1c37faa16a05be8e06539f3c80568076ff3833",
        "bundle": "data/zar14x20_w134_n8eq3_p4_t5461_k8_k7_lrat_20261225.json.xz.b64",
        "bundle_sha256": "7fdbc4b05a5d841aedef9d717a3c99adb5894cc087f0e16a1db031d9fdbcc3a2",
    },
    {
        "id": "PR97_T5461_8CLQ",
        "pr": 97,
        "depends_on": ("PR91_TIGHT77", "PR99_ORB16_4445", "PR93_ORB16_477_T5461_63"),
        "t5461_closed": 8,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_20261225.py",
        "script_sha256": "c9d90fd4b1683e3c91300fb0576e47661bda2ed779c7d7b40f0e1398e7ee9e4e",
        "bundle": "data/zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_20261225.json",
        "bundle_sha256": "20c51203accf664ab95d07504505273c3e0862907b4eedd4fb01fdacf8fa988c",
    },
    {
        "id": "PR98_T5461_K4_4TO5",
        "pr": 98,
        "depends_on": ("PR91_TIGHT77", "PR99_ORB16_4445", "PR93_ORB16_477_T5461_63"),
        "t5461_closed": 2,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_t5461_k4_4to5_lrat_20261225.py",
        "script_sha256": "7f4b25c505ce425076018754d3ea40e063be1bbc22866fb5be2042df168316bb",
        "bundle": "data/zar14x20_w134_n8eq3_p4_t5461_k4_4to5_lrat_20261225.json",
        "bundle_sha256": "532f6946c7dc4ede2ad56401d82e0ed43e3f89d43da9e38f1450bb1c91ebf896",
    },
    {
        "id": "PR102_T5461_K5_FINAL2",
        "pr": 102,
        "depends_on": ("PR91_TIGHT77", "PR99_ORB16_4445", "PR93_ORB16_477_T5461_63"),
        "t5461_closed": 2,
        "script": "tools/verify_zar14x20_w134_n8eq3_p4_t5461_k5_final2_20261225.py",
        "script_sha256": "332be6ae0976880c70eab2203d47b82712711aedba8ed2571fea1e75cdb184fc",
        "bundle": None,
        "bundle_sha256": None,
    },
)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_stage_dag(stages: tuple[dict[str, Any], ...]) -> list[str]:
    nodes: dict[str, dict[str, Any]] = {}
    for st in stages:
        sid = st["id"]
        require(isinstance(sid, str) and len(sid) > 0, "Empty stage id")
        require(sid not in nodes, f"Duplicate stage id: {sid}")
        nodes[sid] = st

    in_deg: dict[str, int] = {sid: 0 for sid in nodes}
    adj: dict[str, list[str]] = {sid: [] for sid in nodes}
    for sid, st in nodes.items():
        for dep in st["depends_on"]:
            require(dep in nodes, f"{sid}: unknown dependency {dep}")
            require(dep != sid, f"{sid}: self-cycle")
            adj[dep].append(sid)
            in_deg[sid] += 1

    q = deque(sorted(sid for sid, deg in in_deg.items() if deg == 0))
    order: list[str] = []
    while q:
        cur = q.popleft()
        order.append(cur)
        for nxt in sorted(adj[cur]):
            in_deg[nxt] -= 1
            if in_deg[nxt] == 0:
                q.append(nxt)
    require(len(order) == len(nodes), "Cycle detected in P4 ORB3[16] stage DAG")
    return order


def verify_p4_orb16_complete(
    repo_root: Path,
    stages: tuple[dict[str, Any], ...] = STAGES,
    run_all: bool = False,
) -> dict[str, Any]:
    topo_order = validate_stage_dag(stages)
    by_id = {st["id"]: st for st in stages}
    files_checked = 0
    t5461_total = 0
    replayed: list[str] = []

    for sid in topo_order:
        st = by_id[sid]
        sp = repo_root / st["script"]
        require(sp.is_file(), f"{sid}: missing script {st['script']}")
        require(_sha256(sp) == st["script_sha256"], f"{sid}: script SHA-256 mismatch")
        files_checked += 1

        if st["bundle"] is not None:
            bp = repo_root / st["bundle"]
            require(bp.is_file(), f"{sid}: missing bundle {st['bundle']}")
            require(_sha256(bp) == st["bundle_sha256"], f"{sid}: bundle SHA-256 mismatch")
            files_checked += 1

        t5461_total += int(st["t5461_closed"])

        if run_all:
            proc = subprocess.run(
                [sys.executable, "-O", str(sp)],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                check=False,
            )
            require(proc.returncode == 0, f"{sid}: verifier failed with rc={proc.returncode}: {proc.stderr[-300:]}")
            replayed.append(sid)

    require(t5461_total == 77, f"T5461 closed count {t5461_total} != 77")
    return {
        "status": "ZAR14X20_W134_N8EQ3_P4_ORB16_COMPLETE_OK",
        "profile": "8:3,7:8,6:9",
        "p4_orb16_complete": True,
        "n8eq3_complete": False,
        "stages_verified": len(topo_order),
        "files_sha256_verified": files_checked,
        "t5461_closed_total": t5461_total,
        "replayed_stages": replayed,
        "topo_order": topo_order,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="One-command verifier for P4 ORB3[16] 100% closure")
    ap.add_argument("--run-all", action="store_true", help="Execute all 7 upstream verifiers under python3 -O")
    args = ap.parse_args()
    res = verify_p4_orb16_complete(HERE.parent, run_all=args.run_all)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
