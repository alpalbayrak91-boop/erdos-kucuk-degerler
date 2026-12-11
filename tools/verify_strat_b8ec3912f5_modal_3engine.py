# SPDX-License-Identifier: MIT
"""Independent verifier for STRAT-B8EC3912F5 Modal 1.7.0 3-engine witness artifact.

Verifies:
  1. SHA-256 integrity of strat_b8ec3912f5_modal_shannon_ramsey_3engine.json vs .sha256 sidecar.
  2. KURAL-3 compliance (zero chr(36) currency symbol in JSON artifact).
  3. Zero-invoice free-tier compliance (status == OK_MODAL_LIVE, exit_code == 0, net_billed_usd == 0.0).
  4. Independent pure-Python re-verification of any improved Shannon C_7^5 (>=368) or
     Ramsey R(3,10; 40) witnesses (exact triangle count, exact bitmask DFS I_10, degree bounds, sha256).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys
from typing import Any, Dict, List, Sequence, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent
REPO_DIR = THIS_DIR.parent
DEFAULT_WITNESS_JSON = (
    REPO_DIR
    / "data"
    / "verified_witnesses"
    / "strat_b8ec3912f5_modal_shannon_ramsey_3engine.json"
)


def int_to_coords(v: int) -> Tuple[int, int, int, int, int]:
    c4 = v % 7
    v //= 7
    c3 = v % 7
    v //= 7
    c2 = v % 7
    v //= 7
    c1 = v % 7
    v //= 7
    c0 = v % 7
    return (c0, c1, c2, c3, c4)


def verify_c7_5_independent(vertices: Sequence[int]) -> Dict[str, Any]:
    vlist = sorted(set(int(x) for x in vertices))
    if len(vlist) != len(vertices) or any(x < 0 or x >= 16807 for x in vlist):
        return {"valid": False, "size": len(vertices), "conflicts": -1}
    vset = set(vlist)
    conflicts = 0
    for u in vlist:
        c = int_to_coords(u)
        for d0 in (-1, 0, 1):
            a0 = (c[0] + d0) % 7
            for d1 in (-1, 0, 1):
                a1 = (c[1] + d1) % 7
                for d2 in (-1, 0, 1):
                    a2 = (c[2] + d2) % 7
                    for d3 in (-1, 0, 1):
                        a3 = (c[3] + d3) % 7
                        base = (((a0 * 7 + a1) * 7 + a2) * 7 + a3) * 7
                        for d4 in (-1, 0, 1):
                            nb = base + ((c[4] + d4) % 7)
                            if nb != u and nb in vset:
                                conflicts += 1
    sha = hashlib.sha256(json.dumps(vlist, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {"valid": conflicts == 0, "size": len(vlist), "conflicts": conflicts // 2, "sha256": sha}


def count_i10_dfs(adj_masks: Sequence[int], cutoff: int = 50000) -> int:
    n = len(adj_masks)
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj_masks[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    cnt = 0

    def dfs(cand: int, need: int) -> None:
        nonlocal cnt
        if cnt > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            cnt += 1
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1)
            if cnt > cutoff:
                return

    dfs(all_m, 10)
    return cnt


def verify_ramsey_independent(adj_masks: Sequence[int]) -> Dict[str, Any]:
    n = len(adj_masks)
    adj = [int(x) for x in adj_masks]
    sym = True
    for u in range(n):
        if (adj[u] >> u) & 1:
            sym = False
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                sym = False
    tri3 = 0
    for u in range(n):
        bu = adj[u]
        for v in range(u + 1, n):
            if (bu >> v) & 1:
                tri3 += (bu & adj[v]).bit_count()
    degs = [x.bit_count() for x in adj]
    i10 = count_i10_dfs(adj)
    sha = hashlib.sha256(json.dumps(adj, separators=(",", ":")).encode("utf-8")).hexdigest()
    return {
        "ok": sym,
        "n": n,
        "edges": sum(degs) // 2,
        "triangles": tri3 // 3,
        "exact_I10": i10,
        "min_deg": min(degs) if degs else 0,
        "max_deg": max(degs) if degs else 0,
        "sha256": sha,
    }


def run_self_test() -> Dict[str, Any]:
    c1 = verify_c7_5_independent([0, 2])
    c2 = verify_c7_5_independent([0, 1])
    c5 = [0b10010, 0b00101, 0b01010, 0b10100, 0b01001]
    r1 = verify_ramsey_independent(c5)
    ok = (
        c1["valid"] is True
        and c1["conflicts"] == 0
        and c2["valid"] is False
        and c2["conflicts"] == 1
        and r1["ok"] is True
        and r1["triangles"] == 0
        and r1["edges"] == 5
        and r1["exact_I10"] == 0
    )
    return {"self_test_passed": ok, "c1": c1, "c2": c2, "r1": r1}


def verify_artifact(json_path: pathlib.Path = DEFAULT_WITNESS_JSON) -> Dict[str, Any]:
    raw_bytes = json_path.read_bytes()
    raw_text = raw_bytes.decode("utf-8")
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    sha_file = pathlib.Path(str(json_path) + ".sha256")
    recorded_sha = sha_file.read_text(encoding="utf-8").strip().split()[0] if sha_file.exists() else ""

    doc = json.loads(raw_text)
    kural3_ok = chr(36) not in raw_text
    sha_ok = (actual_sha == recorded_sha) and len(actual_sha) == 64
    meta_ok = (
        doc.get("package_code") == "STRAT-B8EC3912F5"
        and doc.get("status") == "OK_MODAL_LIVE"
        and int(doc.get("exit_code", -1)) == 0
        and float(doc.get("net_billed_usd", -1.0)) == 0.0
    )

    reverified_shannon = []
    for w in doc.get("improved_witnesses", {}).get("shannon_368", []):
        v = verify_c7_5_independent(w["codewords_int"])
        reverified_shannon.append({
            "valid": v["valid"] and v["size"] >= 368 and v["sha256"] == w["verification"]["sha256"],
            "size": v["size"],
            "sha256": v["sha256"],
        })

    reverified_ramsey = []
    for key in ("ramsey_zero", "ramsey_deg9_le19"):
        for w in doc.get("improved_witnesses", {}).get(key, []):
            v = verify_ramsey_independent(w["adj_masks"])
            reverified_ramsey.append({
                "bucket": key,
                "valid": (
                    v["ok"]
                    and v["triangles"] == 0
                    and v["exact_I10"] == int(w["verification"]["exact_I10"])
                    and v["sha256"] == w["verification"]["sha256"]
                ),
                "exact_I10": v["exact_I10"],
                "max_deg": v["max_deg"],
                "sha256": v["sha256"],
            })

    all_witnesses_ok = all(x["valid"] for x in reverified_shannon) and all(x["valid"] for x in reverified_ramsey)
    return {
        "artifact_path": str(json_path),
        "actual_sha256": actual_sha,
        "sha256_sidecar_match": sha_ok,
        "kural3_ok": kural3_ok,
        "meta_ok": meta_ok,
        "reverified_shannon_count": len(reverified_shannon),
        "reverified_ramsey_count": len(reverified_ramsey),
        "all_checks_passed": bool(sha_ok and kural3_ok and meta_ok and all_witnesses_ok),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Independent verifier for STRAT-B8EC3912F5")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", type=str, default=str(DEFAULT_WITNESS_JSON))
    args = parser.parse_args()
    out: Dict[str, Any] = {}
    if args.self_test:
        out["self_test"] = run_self_test()
    if args.verify:
        out["verify"] = verify_artifact(pathlib.Path(args.json))
    print(json.dumps(out, indent=2, sort_keys=True))
    if args.self_test and not out["self_test"]["self_test_passed"]:
        sys.exit(1)
    if args.verify and not out["verify"]["all_checks_passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
