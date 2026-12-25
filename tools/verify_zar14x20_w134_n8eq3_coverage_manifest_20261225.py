#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert)
machine-readable coverage manifest verifier and --require-complete gate
for Zarankiewicz z(14,20;3,3) w=134 n_8=3.

Enforces:
- Every REPO_CLOSED entry has an existing certificate file with matching SHA-256,
  an existing independent verifier script with matching SHA-256 and VERIFIED_PYTHON_O
  status, a 40-hex commit SHA, a positive PR number, and a well-formed audit receipt.
- Every OPEN entry has an explicit open_reason and open_detail and no forged closure fields.
- Exact canonical bijection with all 77 T5461 cliques and all 13 ORB3[3]+3277 orbits.
- Separate --require-complete gate that fails if ANY n_8=3 sub-case is open or lacks
  an independent COI=0 PASS audit receipt.

Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import argparse
import base64
from collections import deque
from functools import lru_cache
import functools
import hashlib
import json
import lzma
from pathlib import Path
import re
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_zar14x20_w134_n8eq3_p3_closure_20261221 as v3  # noqa: E402

HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
ALLOWED_OPEN_REASONS = frozenset({
    "SAT",
    "timeout",
    "not_yet_searched",
    "pair_edge_open_6cliques",
    "search_in_progress",
    "verify_and_ci_pending",
    "drat_trim_verified_replay_pending",
    "local_drat_trim_verified_unpackaged",
})


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


@functools.lru_cache(maxsize=1)
@lru_cache(maxsize=1)
def _canonical_t5461_cliques_kge4() -> frozenset[tuple[int, tuple[int, ...]]]:
    orbs_t54, _ = v3.enum_t5461_clqs([16320, 15420, 13107], "orb16")
    return frozenset((k, tuple(c)) for k, clqs in orbs_t54.items() if k >= 4 for c in clqs)



PROFILE_PAIR_RE = re.compile(r"^(\d+):(\d+)$")
SCOPE_PROF_RE = re.compile(r"\((8:\d+(?:,\d+:\d+)+)\)")


def _parse_and_validate_profile(prof_str: Any, eid: str) -> dict[int, int]:
    require(isinstance(prof_str, str) and len(prof_str) > 0, f"{eid}: missing profile string")
    parts = prof_str.split(",")
    counts: dict[int, int] = {}
    for part in parts:
        m = PROFILE_PAIR_RE.match(part.strip())
        require(m is not None, f"{eid}: malformed profile token {part!r} in {prof_str!r}")
        w, c = int(m.group(1)), int(m.group(2))
        require(0 <= w <= 14 and c > 0, f"{eid}: out-of-range weight/count ({w}:{c}) in {prof_str!r}")
        require(w not in counts, f"{eid}: duplicate weight {w} in profile {prof_str!r}")
        counts[w] = c
    total_cols = sum(counts.values())
    total_weight = sum(w * c for w, c in counts.items())
    require(total_cols == 20, f"{eid}: profile {prof_str!r} has {total_cols} cols, expected 20")
    require(total_weight == 134, f"{eid}: profile {prof_str!r} has weight {total_weight}, expected 134")
    require(counts.get(8, 0) == 3, f"{eid}: profile {prof_str!r} has n_8={counts.get(8, 0)}, expected 3")
    return counts


def _read_cert_bundle_profile(cpath: Path) -> str | None:
    if cpath.name.endswith(".json.xz.b64"):
        obj = json.loads(lzma.decompress(base64.b64decode(cpath.read_text(encoding="ascii"))).decode("utf-8"))
    elif cpath.name.endswith(".json"):
        obj = json.loads(cpath.read_text(encoding="utf-8"))
    else:
        return None
    if isinstance(obj, dict) and isinstance(obj.get("profile"), str):
        return obj["profile"]
    return None

def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _validate_entry(entry: dict[str, Any], repo_root: Path, require_complete: bool) -> tuple[bool, bool]:
    eid = entry.get("id")
    require(isinstance(eid, str) and len(eid) > 0, "Entry missing non-empty id")
    status = entry.get("status")
    require(status in {"REPO_CLOSED", "OPEN"}, f"{eid}: invalid status {status!r}")
    receipt = entry.get("carbon_receipt")
    require(isinstance(receipt, dict), f"{eid}: missing carbon_receipt object")
    rstatus = receipt.get("status")

    if status == "REPO_CLOSED":
        cert = entry.get("certificate")
        require(isinstance(cert, dict), f"{eid}: REPO_CLOSED missing certificate")
        cfile = cert.get("file")
        csha = cert.get("sha256")
        require(isinstance(cfile, str) and len(cfile) > 0, f"{eid}: missing certificate.file")
        require(isinstance(csha, str) and HEX64_RE.match(csha) is not None, f"{eid}: invalid certificate.sha256")
        cpath = repo_root / cfile
        require(cpath.is_file(), f"{eid}: certificate file does not exist: {cfile}")
        require(_sha256_file(cpath) == csha, f"{eid}: certificate SHA-256 mismatch for {cfile}")

        iv = entry.get("independent_verify")
        require(isinstance(iv, dict), f"{eid}: REPO_CLOSED missing independent_verify")
        vscript = iv.get("script")
        vsha = iv.get("sha256")
        require(isinstance(vscript, str) and len(vscript) > 0, f"{eid}: missing independent_verify.script")
        require(isinstance(vsha, str) and HEX64_RE.match(vsha) is not None, f"{eid}: invalid independent_verify.sha256")
        vpath = repo_root / vscript
        require(vpath.is_file(), f"{eid}: verifier script does not exist: {vscript}")
        require(_sha256_file(vpath) == vsha, f"{eid}: verifier SHA-256 mismatch for {vscript}")
        require(iv.get("status") == "VERIFIED_PYTHON_O", f"{eid}: independent_verify.status must be VERIFIED_PYTHON_O")

        commit = entry.get("commit")
        require(isinstance(commit, str) and HEX40_RE.match(commit) is not None, f"{eid}: invalid commit SHA")
        pr = entry.get("pr")
        require(isinstance(pr, int) and not isinstance(pr, bool) and pr > 0, f"{eid}: invalid PR number")

        require(rstatus in {"PASS", "PENDING", "REVISE"}, f"{eid}: invalid carbon_receipt.status {rstatus!r}")
        if rstatus == "PASS":
            require(isinstance(receipt.get("audit_model"), str) and len(receipt["audit_model"]) > 0, f"{eid}: PASS missing audit_model")
            require(receipt.get("coi") == 0, f"{eid}: PASS requires coi == 0")
            vcom = receipt.get("verified_commit")
            require(isinstance(vcom, str) and HEX40_RE.match(vcom) is not None, f"{eid}: PASS missing valid verified_commit")
            require(isinstance(receipt.get("receipt_ref"), str) and len(receipt["receipt_ref"]) > 0, f"{eid}: PASS missing receipt_ref")
        if require_complete:
            require(rstatus == "PASS" and receipt.get("coi") == 0, f"{eid}: --require-complete failed (carbon_receipt={rstatus})")
        return True, (rstatus == "PASS")

    # OPEN entry
    if require_complete:
        raise VerificationError(f"{eid}: --require-complete failed (status=OPEN, reason={entry.get('open_reason')})")
    reason = entry.get("open_reason")
    detail = entry.get("open_detail")
    require(reason in ALLOWED_OPEN_REASONS, f"{eid}: invalid open_reason {reason!r}")
    require(isinstance(detail, str) and len(detail) > 0, f"{eid}: OPEN entry missing open_detail")
    require(entry.get("certificate") is None and entry.get("independent_verify") is None, f"{eid}: OPEN entry must not claim certificate/verify")
    require(entry.get("commit") is None and entry.get("pr") is None, f"{eid}: OPEN entry must not claim commit/pr")
    require(rstatus == "NOT_SUBMITTED", f"{eid}: OPEN entry carbon_receipt.status must be NOT_SUBMITTED")
    return False, False



def _validate_proof_dag(all_entries: list[dict[str, Any]]) -> dict[str, Any]:
    """Verify explicit depends_on provenance graph is a valid closed-monotonic DAG via Kahn's algorithm."""
    nodes: dict[str, dict[str, Any]] = {}
    for ent in all_entries:
        eid = ent.get("id")
        require(isinstance(eid, str) and len(eid) > 0, "Proof DAG entry missing non-empty id")
        require(eid not in nodes, f"Duplicate entry id across manifest sections: {eid}")
        nodes[eid] = ent

    in_degree: dict[str, int] = {eid: 0 for eid in nodes}
    dependents: dict[str, list[str]] = {eid: [] for eid in nodes}
    edge_count = 0

    for eid, ent in nodes.items():
        deps = ent.get("depends_on")
        require(isinstance(deps, list), f"{eid}: missing or non-list depends_on")
        seen_deps: set[str] = set()
        for dep in deps:
            require(isinstance(dep, str) and len(dep) > 0, f"{eid}: invalid dependency token {dep!r}")
            require(dep != eid, f"{eid}: self-dependency cycle in depends_on")
            require(dep in nodes, f"{eid}: unknown upstream dependency {dep!r}")
            require(dep not in seen_deps, f"{eid}: duplicate dependency {dep!r}")
            seen_deps.add(dep)
            if ent.get("status") == "REPO_CLOSED":
                require(
                    nodes[dep].get("status") == "REPO_CLOSED",
                    f"{eid}: REPO_CLOSED entry cannot depend on OPEN entry {dep!r}",
                )
            dependents[dep].append(eid)
            in_degree[eid] += 1
            edge_count += 1

    q = deque(sorted(eid for eid, deg in in_degree.items() if deg == 0))
    visited = 0
    while q:
        cur = q.popleft()
        visited += 1
        for nxt in dependents[cur]:
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                q.append(nxt)

    if visited != len(nodes):
        cyc = sorted(eid for eid, deg in in_degree.items() if deg > 0)
        raise VerificationError(f"Proof DAG contains a cycle involving entries: {cyc}")

    return {"nodes": len(nodes), "edges": edge_count, "acyclic": True}

def verify_manifest(manifest_path: Path, require_complete: bool = False) -> dict[str, Any]:
    repo_root = manifest_path.resolve().parent.parent
    d = json.loads(manifest_path.read_text(encoding="utf-8"))
    require(d.get("schema_version") == "zar14x20_w134_n8eq3_coverage_manifest_v1", "Bad schema_version")

    # 1. Validate profiles_and_frontiers
    frontiers = d.get("profiles_and_frontiers")
    require(isinstance(frontiers, list) and len(frontiers) >= 4, "Missing profiles_and_frontiers")
    f_closed = 0
    f_carbon = 0
    for ent in frontiers:
        eid = str(ent.get("id", "<unknown>"))
        prof_str = ent.get("profile")
        _parse_and_validate_profile(prof_str, eid)
        scope_str = str(ent.get("scope", ""))
        sm = SCOPE_PROF_RE.search(scope_str)
        if sm is not None:
            require(sm.group(1) == prof_str, f"{eid}: scope profile {sm.group(1)!r} != profile {prof_str!r}")
        c, p = _validate_entry(ent, repo_root, require_complete)
        cert = ent.get("certificate")
        if isinstance(cert, dict) and isinstance(cert.get("file"), str):
            bprof = _read_cert_bundle_profile(repo_root / cert["file"])
            if bprof is not None:
                _parse_and_validate_profile(bprof, f"{eid}:bundle")
                require(bprof == prof_str, f"{eid}: manifest profile {prof_str!r} != bundle profile {bprof!r}")
        f_closed += int(c)
        f_carbon += int(p)

    # 2. Validate exact bijection with all 77 canonical T5461 k>=4 cliques (core32 max clique = 4)
    expected_t54 = set(_canonical_t5461_cliques_kge4())
    require(len(expected_t54) == 77, "Canonical T5461 clique count != 77")
    t54_entries = d.get("p4_orb16_t5461_cliques")
    require(isinstance(t54_entries, list) and len(t54_entries) == 77, "Manifest T5461 clique count != 77")
    seen_t54: set[tuple[int, tuple[int, ...]]] = set()
    t54_closed = 0
    t54_carbon = 0
    for ent in t54_entries:
        key = (int(ent["k"]), tuple(int(x) for x in ent["clq"]))
        require(key in expected_t54, f"Unknown T5461 clique {key}")
        require(key not in seen_t54, f"Duplicate T5461 clique {key}")
        seen_t54.add(key)
        c, p = _validate_entry(ent, repo_root, require_complete)
        t54_closed += int(c)
        t54_carbon += int(p)
    require(seen_t54 == expected_t54, "T5461 clique bijection mismatch")

    # 3. Validate exact bijection with all 13 canonical ORB3[3]+3277 orbits from PR #92
    pr92_path = repo_root / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
    require(pr92_path.is_file(), "Missing upstream PR #92 bundle")
    pr92 = json.loads(lzma.decompress(base64.b64decode(pr92_path.read_text(encoding="ascii"))).decode("utf-8"))
    expected_3277: dict[int, int] = {}
    for s in pr92["p4_orb3_3277_peel"]["peel_steps"]:
        expected_3277[int(s["r5"])] = int(s["orbit_size"])
    for item in pr92["p4_orb3_3277_peel"]["remaining_open_orbs"]:
        rep = int(item[0]) if isinstance(item, list) else int(item["r5"])
        sz = int(item[1]) if isinstance(item, list) else int(item["orbit_size"])
        expected_3277[rep] = sz
    require(len(expected_3277) == 13, "Canonical 3277 orbit count != 13")
    o3277_entries = d.get("p4_orb3_3277_orbits")
    require(isinstance(o3277_entries, list) and len(o3277_entries) == 13, "Manifest 3277 orbit count != 13")
    seen_3277: set[int] = set()
    o3277_closed = 0
    o3277_carbon = 0
    for ent in o3277_entries:
        rep = int(ent["r5"])
        sz = int(ent["orbit_size"])
        require(rep in expected_3277 and expected_3277[rep] == sz, f"Invalid 3277 orbit ({rep}, {sz})")
        require(rep not in seen_3277, f"Duplicate 3277 orbit {rep}")
        seen_3277.add(rep)
        c, p = _validate_entry(ent, repo_root, require_complete)
        o3277_closed += int(c)
        o3277_carbon += int(p)
    require(seen_3277 == set(expected_3277.keys()), "3277 orbit bijection mismatch")

    # 3b. Validate proof-DAG acyclicity (Kahn topological sort) and closed-monotonicity
    dag_info = _validate_proof_dag(frontiers + t54_entries + o3277_entries)

    # 4. Validate summary consistency
    summ = d.get("summary")
    require(isinstance(summ, dict), "Missing summary")
    require(summ.get("t5461_repo_closed") == t54_closed, "summary.t5461_repo_closed mismatch")
    require(summ.get("t5461_open") == 77 - t54_closed, "summary.t5461_open mismatch")
    require(summ.get("t5461_total") == 77, "summary.t5461_total != 77")
    require(summ.get("orb3_3277_repo_closed") == o3277_closed, "summary.orb3_3277_repo_closed mismatch")
    require(summ.get("orb3_3277_open") == 13 - o3277_closed, "summary.orb3_3277_open mismatch")
    require(summ.get("orb3_3277_total") == 13, "summary.orb3_3277_total != 13")
    all_complete = (
        f_closed == len(frontiers)
        and f_carbon == len(frontiers)
        and t54_closed == 77
        and t54_carbon == 77
        and o3277_closed == 13
        and o3277_carbon == 13
    )
    require(summ.get("n8eq3_complete") is all_complete, "summary.n8eq3_complete mismatch")
    if require_complete:
        require(all_complete, "--require-complete failed: n_8=3 is not complete")

    return {
        "status": "ZAR14X20_W134_N8EQ3_COVERAGE_MANIFEST_OK",
        "require_complete": require_complete,
        "n8eq3_complete": all_complete,
        "t5461": {"repo_closed": t54_closed, "carbon_pass": t54_carbon, "open": 77 - t54_closed, "total": 77},
        "orb3_3277": {"repo_closed": o3277_closed, "carbon_pass": o3277_carbon, "open": 13 - o3277_closed, "total": 13},
        "frontiers": {"repo_closed": f_closed, "carbon_pass": f_carbon, "total": len(frontiers)},
        "proof_dag": dag_info,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify n_8=3 coverage manifest")
    ap.add_argument("manifest", nargs="?", default=str(HERE.parent / "data" / "zar14x20_w134_n8eq3_coverage_manifest_20261225.json"))
    ap.add_argument("--require-complete", action="store_true", help="Fail if any n_8=3 sub-case is open or lacks COI=0 PASS receipt")
    args = ap.parse_args()
    res = verify_manifest(Path(args.manifest), require_complete=args.require_complete)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
